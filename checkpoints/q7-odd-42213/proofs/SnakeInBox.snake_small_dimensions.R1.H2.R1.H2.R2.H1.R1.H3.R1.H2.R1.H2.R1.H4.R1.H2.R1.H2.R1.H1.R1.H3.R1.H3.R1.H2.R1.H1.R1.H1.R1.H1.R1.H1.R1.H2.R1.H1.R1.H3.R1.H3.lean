import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2612746 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 121510599237829) (lf 3473689)) (node (lf 94567664820356) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3359063)) (node (lf 828750302635278472) (lf 106115557105825) (lf 68727060930637) (lf 1474612)) (node (lf 56628003282983) (lf 7315497029) (lf 8389615707) (lf 56628003282983))) (node (node (lf 882795696314450053) (lf 91882494649641645491191824) (lf 999917878962077846) (lf 3309867)) (node (lf 7674638256168252850316) (lf 8389140541) (lf 17114603743) (lf 3514795)) (node (lf 499725) (lf 13758963909) (lf 62129856897103) (lf 499725)) (node (lf 1035927981531652230) (lf 7449731143) (lf 1153060608667254972) (lf 1035927981531652230))) (node (node (lf 22541666164743) (lf 3691421747) (lf 14832853147) (lf 3391803)) (node (lf 696325) (lf 1564735) (lf 8302034753247350751392) (lf 3342703)) (node (lf 4362346513) (lf 127007486189767) (lf 1080995317645164718) (lf 4362346513)) (node (lf 1433773) (lf 53331750412361) (lf 141304224686305) (lf 1433773))) (node (node (lf 92918464454789) (lf 1396146124410372118) (lf 68725718556749) (lf 3490121)) (node (lf 10268893319) (lf 12819325111) (lf 13208337187768711561254) (lf 3391869)) (node (lf 123708011454609) (lf 128107132035271) (lf 9445818464106941382832) (lf 123708011454609)) (node (lf 15906218125) (lf 132505178595473) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 35737416622121) (lf 14765695172) (lf 3178789)) (node (lf 11745239183) (lf 104466222637210) (lf 69825498701903) (lf 3490135)) (node (lf 972878685320454280) (lf 7121298999747529801888) (lf 1639371844329504812) (lf 123159530176596)) (node (lf 56628540203047) (lf 14832771277) (lf 2072701) (lf 56628540203047))) (node (node (lf 2617434119) (lf 106114751783057) (lf 123709622509769) (lf 3309873)) (node (lf 188435) (lf 8389107757) (lf 17114587343) (lf 3309923)) (node (lf 10805797015) (lf 117111747289221) (lf 69826438291535) (lf 10805797015)) (node (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 1720444884832075838) (lf 10920940892388331929636))) (node (node (lf 22541666164741) (lf 1387141674136125476) (lf 53332555817045) (lf 3440961)) (node (lf 30238247673875) (lf 69823350956087) (lf 9445746396616225063072) (lf 3457393)) (node (lf 53328528744465) (lf 127007486173319) (lf 62129454063665) (lf 53328528744465)) (node (lf 1417261) (lf 62127843418185) (lf 1157564759124345056) (lf 1417261))) (node (node (lf 92919001391241) (lf 106115288719541) (lf 123709890978005) (lf 3244363)) (node (lf 118207768879239) (lf 9371810785588751548590) (lf 62129454243913) (lf 3506557)) (node (lf 1315075283132653572) (lf 8560226109437932765320) (lf 1007667) (lf 1315075283132653572)) (node (lf 4228259887) (lf 123709085556881) (lf 3514795) (lf 4228259887)))) (node (node (node (lf 565253) (lf 62125695672361) (lf 52232641470487) (lf 3375401)) (node (lf 13892968591) (lf 68723839311931) (lf 12913288357932669026382) (lf 3490139)) (node (lf 14698373275) (lf 9445602264933327044768) (lf 16175177901) (lf 1835104)) (node (lf 100617059377319) (lf 13758931085) (lf 14020088513050138345532) (lf 100617059377319))) (node (node (lf 10134560903) (lf 97318390276241) (lf 123709622493337) (lf 3473717)) (node (lf 434195) (lf 106115557138605) (lf 1585320401457348640) (lf 3424615)) (node (lf 999887088542466190) (lf 1630279) (lf 13503584176538181550126) (lf 999887088542466190)) (node (lf 92919941079177) (lf 14027448463) (lf 141304358887615) (lf 92919941079177))) (node (node (lf 40134926016521) (lf 12617973941) (lf 6241869909) (lf 3547567)) (node (lf 47832447000599) (lf 11732696719620923932718) (lf 15839592612) (lf 3359091)) (node (lf 12953329817) (lf 1646665) (lf 13577312605488242360368) (lf 12953329817)) (node (lf 7315234853) (lf 62127843385361) (lf 3187075) (lf 7315234853))) (node (node (lf 6198790635083801870468) (lf 101717107875993) (lf 139103322218709) (lf 3490125)) (node (lf 14429642887) (lf 1441187619047702560) (lf 16175145191) (lf 3408255)) (node (lf 95119098552453) (lf 1695949) (lf 1666398938913718322) (lf 95119098552453)) (node (lf 7449600047) (lf 132506252353681) (lf 3457297) (lf 7449600047)))) (node (node (node (lf 13221568645) (lf 62126769446953) (lf 1540278906820018198) (lf 3522857)) (node (lf 114908697059465) (lf 4362575925) (lf 123710025162959) (lf 3408225)) (node (lf 270349) (lf 42336097181701) (lf 16980484269) (lf 2080894)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 140754468831452) (lf 127004935774343))) (node (node (lf 1122313) (lf 132503030833297) (lf 1008925627905540248) (lf 3424567)) (node (lf 434201) (lf 864795044787683500) (lf 123710025212121) (lf 3178861)) (node (lf 1318945) (lf 56629748359175) (lf 140203907735759) (lf 1318945)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 141304359002305) (lf 8560118009301034107016))) (node (node (lf 92918464454791) (lf 34638307680279) (lf 6510321749) (lf 3375433)) (node (lf 10256777027746147745798) (lf 106115691372719) (lf 1892455) (lf 3449251)) (node (lf 15101075617) (lf 12101532530700077023300) (lf 9445818464107210014928) (lf 15101075617)) (node (lf 12684992677) (lf 132505178595529) (lf 3260675) (lf 12684992677))) (node (node (lf 1155085) (lf 106115288604825) (lf 1135030266232520916) (lf 3391829)) (node (lf 101715094462601) (lf 141300197744829) (lf 16175145129) (lf 116557896908816)) (node (lf 12148121765) (lf 1679437) (lf 1892567) (lf 12148121765)) (node (lf 11879702671) (lf 6107619411) (lf 3293463) (lf 11879702671))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 120960776315076) (lf 3490073)) (node (lf 112161729937549) (lf 12819341499) (lf 69825498701915) (lf 3408215)) (node (lf 972865490711134344) (lf 141300197728433) (lf 68727060930605) (lf 1490998)) (node (lf 30239321546759) (lf 7315628109) (lf 8389615675) (lf 30239321546759))) (node (node (lf 1105927) (lf 106114751783081) (lf 123709622509781) (lf 3326251)) (node (lf 7674638256168252850312) (lf 4094074925) (lf 14967070935) (lf 3539297)) (node (lf 761869) (lf 14295834821) (lf 62129856897071) (lf 761869)) (node (lf 1384489) (lf 5302181903) (lf 2089087) (lf 1384489))) (node (node (lf 40133852209159) (lf 3959873587) (lf 14967070875) (lf 3309887)) (node (lf 696373) (lf 35738356244535) (lf 9445746397716005191840) (lf 3375473)) (node (lf 6509830161) (lf 113812943986823) (lf 1144046262788145326) (lf 6509830161)) (node (lf 1532077) (lf 62127843434569) (lf 141304224686273) (lf 1532077))) (node (node (lf 110510650499205) (lf 1396149973036613654) (lf 6241820749) (lf 3539273)) (node (lf 12282175639) (lf 17114325179) (lf 13208364209916567142438) (lf 3416479)) (node (lf 1351717) (lf 119310502109321) (lf 9445818463007429755056) (lf 1351717)) (node (lf 8707709976289488437388) (lf 123709085556937) (lf 3416479) (lf 8707709976289488437388)))) (node (node (node (lf 73733) (lf 62125695688745) (lf 120960776315076) (lf 3227941)) (node (lf 13892722831) (lf 1548349) (lf 69825364451415) (lf 3539287)) (node (lf 1269787) (lf 9445602264933595545776) (lf 1639378441399271468) (lf 131955623329876)) (node (lf 56628540137479) (lf 14027432077) (lf 1711436586065690716) (lf 56628540137479))) (node (node (lf 4764917767) (lf 132504104607919) (lf 123709622509721) (lf 3375413)) (node (lf 221203) (lf 106115557187765) (lf 9371954918371161194702) (lf 3342691)) (node (lf 10403111055) (lf 13758931077) (lf 69826438291503) (lf 10403111055)) (node (lf 10920940888539839889416) (lf 14027448519) (lf 1720444884831944766) (lf 10920940888539839889416))) (node (node (lf 40134925950981) (lf 103916265447589) (lf 68725987057755) (lf 3473729)) (node (lf 47830433718291) (lf 69823350956079) (lf 23757373539) (lf 3482023)) (node (lf 53330676293657) (lf 963883583378350214) (lf 13577312605488510992464) (lf 53330676293657)) (node (lf 3288703013) (lf 62128917192781) (lf 1157564759124345024) (lf 3288703013))) (node (node (lf 110511187435657) (lf 101717107974313) (lf 139103322218715) (lf 3293515)) (node (lf 12282159251) (lf 1581121) (lf 62129454243881) (lf 3539325)) (node (lf 1315079681179164676) (lf 8560262142083443769480) (lf 811091) (lf 1315079681179164676)) (node (lf 7449485359) (lf 132505178579089) (lf 3547567) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 35737416605713) (lf 52232641372183) (lf 3424553)) (node (lf 927837190414786694) (lf 4094124085) (lf 123710025195735) (lf 3211615)) (node (lf 119859250946194) (lf 9445602263833815416992) (lf 139104396091597) (lf 1884262)) (node (lf 96218610196615) (lf 15906611405) (lf 1711436585126035516) (lf 96218610196615))) (node (node (lf 11208302727) (lf 132503030833321) (lf 119311307448473) (lf 3522869)) (node (lf 696339) (lf 139101174472885) (lf 12986944728738600452128) (lf 3457383)) (node (lf 999903581619568790) (lf 47834058006599) (lf 140203907735783) (lf 999903581619568790)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 1153061708313116862) (lf 8560118009301034123428))) (node (node (lf 40134926082057) (lf 12349513892) (lf 8389369947) (lf 3178821)) (node (lf 47832446984211) (lf 106115691405495) (lf 129757942939812) (lf 3391859)) (node (lf 15100813465) (lf 44535120453701) (lf 13577312604388730732592) (lf 15100813465)) (node (lf 7315365933) (lf 62128917192721) (lf 3195139) (lf 7315365933))) (node (node (lf 7379382255801213173892) (lf 106115288703145) (lf 139103322218701) (lf 3359055)) (node (lf 1253401) (lf 1441187619047604256) (lf 15638257865) (lf 3441023)) (node (lf 11611218085) (lf 1794253) (lf 2089191) (lf 11611218085)) (node (lf 7449468943) (lf 8855446076609906966728) (lf 3522833) (lf 7449468943)))) (node (node (node (lf 11074117765) (lf 62125695639569) (lf 1540282755446259734) (lf 3162411)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 15101321431) (lf 3440993)) (node (lf 499745) (lf 46734143692805) (lf 1135039063399170220) (lf 499745)) (node (lf 127005338427527) (lf 1695823) (lf 140754468831420) (lf 127005338427527))) (node (node (lf 13745036271623) (lf 132504104607913) (lf 6376104027) (lf 3473719)) (node (lf 696345) (lf 1135012671898730676) (lf 141302345490649) (lf 3309933)) (node (lf 2214797329) (lf 56630687948871) (lf 140203907735727) (lf 2214797329)) (node (lf 385069) (lf 16040714383) (lf 141304358904033) (lf 385069))) (node (node (lf 110510650499207) (lf 34638307581975) (lf 68725987057741) (lf 3408201)) (node (lf 10268893331) (lf 12953575599) (lf 61029808136231) (lf 3187075)) (node (lf 106113677861009) (lf 12101532526851584983048) (lf 9445818464107210014896) (lf 106113677861009)) (node (lf 15906218149) (lf 114912858284177) (lf 3293443) (lf 15906218149))) (node (node (lf 95117487743109) (lf 864792845495992488) (lf 1135030266232520908) (lf 3424597)) (node (lf 119307280507017) (lf 106115691389105) (lf 15638012073) (lf 1179664)) (node (lf 12148056197) (lf 5436448837) (lf 1892535) (lf 12148056197)) (node (lf 16040468655) (lf 5839151123) (lf 3375385) (lf 16040468655))))) (node (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 14765719765) (lf 3522841)) (node (lf 112161729912964) (lf 12685107355) (lf 53332690001999) (lf 3424599)) (node (lf 972878685320454294) (lf 141300197728417) (lf 62129722466349) (lf 1572928)) (node (lf 56628540153895) (lf 100344827939109294114897932) (lf 8523833435) (lf 56628540153895))) (node (node (lf 1543577607) (lf 97318524493969) (lf 119311441764553) (lf 3391789)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 17114587355) (lf 3195235)) (node (lf 761917) (lf 13490495621) (lf 69826572574799) (lf 761917)) (node (lf 26940786647049) (lf 7449862223) (lf 69827243663455) (lf 26940786647049))) (node (node (lf 40134925950983) (lf 3691405331) (lf 122060556427418) (lf 3375425)) (node (lf 5704687621) (lf 69823350956091) (lf 9445746397716005126304) (lf 3408241)) (node (lf 6510092321) (lf 118210990497927) (lf 1974385) (lf 6510092321)) (node (lf 1532079) (lf 62128917192783) (lf 141304224555201) (lf 1532079))) (node (node (lf 92919001325701) (lf 11437260579116744491030) (lf 8389369941) (lf 3162443)) (node (lf 14429659287) (lf 12819292335) (lf 1071984270166769830) (lf 3441021)) (node (lf 29140078370853) (lf 119311039013001) (lf 1007715) (lf 29140078370853)) (node (lf 1433647) (lf 132505178579145) (lf 3449251) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 62126769446959) (lf 1761367) (lf 3309861)) (node (lf 11745222791) (lf 35738222026805) (lf 69825364418639) (lf 3391835)) (node (lf 12550627475) (lf 9445602264933595545760) (lf 16980517101) (lf 1736788)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 1711436586065690684) (lf 10847144907794660253702))) (node (node (lf 4765048839) (lf 132503030849681) (lf 119311441666201) (lf 3391797)) (node (lf 10335994003) (lf 139101174472891) (lf 1843297) (lf 3359079)) (node (lf 14966513807) (lf 14295801989) (lf 13503521126143398363182) (lf 14966513807)) (node (lf 10920940892388331929608) (lf 14966989007) (lf 1720444884026638398) (lf 10920940892388331929608))) (node (node (lf 22541666230281) (lf 103366442524836) (lf 6510321755) (lf 3506497)) (node (lf 30238247673863) (lf 69823216705591) (lf 15637979301) (lf 3506545)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 13577312605488510992432) (lf 53330676293649)) (node (lf 4094042157) (lf 62128917192777) (lf 1157563658807279808) (lf 4094042157))) (node (node (lf 110512261177481) (lf 101717107974297) (lf 139103053766869) (lf 3342667)) (node (lf 14429642899) (lf 11806208975238779502624) (lf 57731273269289) (lf 3359103)) (node (lf 1315079681447600132) (lf 8560262142083443753096) (lf 811059) (lf 1315079681447600132)) (node (lf 4228243495) (lf 132506252353737) (lf 3383707) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 62126769446957) (lf 1540282755446358086) (lf 3457321)) (node (lf 82209907429036952849072136) (lf 8389107771) (lf 140202833862875) (lf 3318163)) (node (lf 270363) (lf 1613893) (lf 139104396091565) (lf 1966192)) (node (lf 127005338443943) (lf 14832738445) (lf 141304224653501) (lf 127005338443943))) (node (node (lf 13355786375) (lf 106114751766673) (lf 123709622395033) (lf 3359031)) (node (lf 5704687635) (lf 139101174472877) (lf 1585320401457250336) (lf 3506535)) (node (lf 999903581619568782) (lf 56630687899719) (lf 132507192058063) (lf 999903581619568782)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 141304359002353) (lf 8560081976655523119240))) (node (node (lf 79790579942186610048679940) (lf 12617949348) (lf 53332555767885) (lf 3227973)) (node (lf 47832446984199) (lf 12953575611) (lf 15570862244) (lf 3506547)) (node (lf 12953329809) (lf 57729796874309) (lf 141303419347121) (lf 12953329809)) (node (lf 90673421238059478307602444) (lf 101553901350691461298487312) (lf 3227907) (lf 90673421238059478307602444))) (node (node (lf 7379454313395251101828) (lf 106115288703129) (lf 139103053717709) (lf 3178833)) (node (lf 1677910025) (lf 1441187618913386528) (lf 15638257833) (lf 3506559)) (node (lf 12148088997) (lf 1794255) (lf 2089175) (lf 12148088997)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 3211543) (lf 11879702695)))) (node (node (node (lf 13221601413) (lf 62126769446929) (lf 14967054551) (lf 3195179)) (node (lf 7674566190327676371080) (lf 4362575917) (lf 140202833862863) (lf 3473761)) (node (lf 761889) (lf 1459208065542299652) (lf 1957999) (lf 761889)) (node (lf 819750800968704134) (lf 5436465223) (lf 140754468700348) (lf 819750800968704134))) (node (node (lf 22541129293831) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3506487)) (node (lf 5704687641) (lf 1135012671898730668) (lf 141302345441489) (lf 3211631)) (node (lf 4362346521) (lf 56630687883271) (lf 140203773452495) (lf 4362346521)) (node (lf 483373) (lf 8781650092566125265038) (lf 141304358904001) (lf 483373))) (node (node (lf 110511187370119) (lf 1396149973036711974) (lf 6510321741) (lf 3424585)) (node (lf 100615582834835) (lf 140200686117039) (lf 13208364209916567371846) (lf 3219847)) (node (lf 123705863905425) (lf 12101532530700077023240) (lf 8892402629997261095088) (lf 123705863905425)) (node (lf 12684992653) (lf 132506252353743) (lf 3318163) (lf 12684992653))) (node (node (lf 112709673787525) (lf 864792845495894168) (lf 1135030266232471756) (lf 3490133)) (node (lf 119309428007063) (lf 141300197744825) (lf 1080992019110232232) (lf 1245208)) (node (lf 1368103) (lf 6241787981) (lf 1761463) (lf 1368103)) (node (lf 11745419407) (lf 1744981) (lf 3408153) (lf 11745419407))))) (node (node (node (node (lf 9798992004) (lf 1450033) (lf 14497259716) (lf 3391773)) (node (lf 9731956871) (lf 12819325083) (lf 69825498701911) (lf 3473751)) (node (lf 7969822190145161576584) (lf 141300197695665) (lf 1639378441600868396) (lf 1638472)) (node (lf 56627600613383) (lf 14027432133) (lf 8523833403) (lf 56627600613383))) (node (node (lf 4764803079) (lf 132503030849705) (lf 119311441764505) (lf 3211569)) (node (lf 1204243) (lf 8389107765) (lf 14967038159) (lf 3228003)) (node (lf 10478164998020239933452) (lf 14295867589) (lf 69826572574767) (lf 10478164998020239933452)) (node (lf 10920688686960707141640) (lf 7449731087) (lf 1720444884832075870) (lf 10920688686960707141640))) (node (node (lf 22541129293829) (lf 1482805) (lf 1810525) (lf 3408193)) (node (lf 1237015) (lf 35738356211759) (lf 9445746397715736690848) (lf 3441009)) (node (lf 35736342700049) (lf 118211393151111) (lf 62129722499121) (lf 35736342700049)) (node (lf 12483674284) (lf 53331750395977) (lf 141303419248833) (lf 12483674284))) (node (node (lf 110511187370117) (lf 855785096552431766) (lf 8389369933) (lf 3195211)) (node (lf 100615582834823) (lf 17114325167) (lf 1908841) (lf 3473789)) (node (lf 29139809902597) (lf 128107668906121) (lf 1007699) (lf 29139809902597)) (node (lf 3288719399) (lf 132506252353741) (lf 3482023) (lf 3288719399)))) (node (node (node (lf 303109) (lf 35737416605737) (lf 52232641470535) (lf 3309863)) (node (lf 13892706439) (lf 4362575931) (lf 12913153249393756520526) (lf 3440987)) (node (lf 14698111123) (lf 9445602264933595480224) (lf 16175177933) (lf 1753174)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 1711436586065559612) (lf 10847144912193109417990))) (node (node (lf 9597689991) (lf 106114751766697) (lf 123709622493385) (lf 3424565)) (node (lf 204819) (lf 139100906021045) (lf 1585320401457348688) (lf 3408231)) (node (lf 855771900466610318) (lf 954875284611965060) (lf 13503584177088541343790) (lf 855771900466610318)) (node (lf 10920940892388331913224) (lf 16040730831) (lf 14093884496544365527102) (lf 10920940892388331913224))) (node (node (lf 40133852274697) (lf 103366442524836) (lf 68725718605909) (lf 3522881)) (node (lf 47830433718279) (lf 69823216672815) (lf 15839592644) (lf 3539313)) (node (lf 10805780625) (lf 1035945575462789254) (lf 13577312605488510795824) (lf 10805780625)) (node (lf 7315267629) (lf 53331750363153) (lf 3162371) (lf 7315267629))) (node (node (lf 110512261243017) (lf 106115288719513) (lf 123709890928845) (lf 3391821)) (node (lf 12282159239) (lf 1441187619047702576) (lf 62129453998121) (lf 3383707)) (node (lf 99517413531813) (lf 181425459019852) (lf 679987) (lf 99517413531813)) (node (lf 7449468967) (lf 132505178546321) (lf 3211529) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 35737416572945) (lf 1540282755446358038) (lf 3506473)) (node (lf 82209907429036952849055752) (lf 35738221977645) (lf 15101321435) (lf 3375457)) (node (lf 499739) (lf 46734412161093) (lf 16980484301) (lf 2064508)) (node (lf 100616656707719) (lf 15906480269) (lf 139104127525053) (lf 100616656707719))) (node (node (lf 13355835527) (lf 132504104607917) (lf 1008925627905638600) (lf 3408183)) (node (lf 204805) (lf 139100905971885) (lf 1585320401323032608) (lf 3539303)) (node (lf 999903581619536014) (lf 47833655336967) (lf 132507192058031) (lf 999903581619536014)) (node (lf 8560118005452542083208) (lf 13893165199) (lf 141304359002337) (lf 8560118005452542083208))) (node (node (lf 84122371432583) (lf 1499191) (lf 68725987057749) (lf 3293509)) (node (lf 10256632912558071889926) (lf 140200686117051) (lf 15839297700) (lf 3252619)) (node (lf 15100813457) (lf 57729796874249) (lf 141303419314385) (lf 15100813457)) (node (lf 15906250925) (lf 123709085573321) (lf 3252619) (lf 15906250925))) (node (node (lf 7379454317793297612932) (lf 101716973658265) (lf 1008927827197329612) (lf 3375445)) (node (lf 1261025489527685128) (lf 106115691421881) (lf 16175145161) (lf 3539327)) (node (lf 11342749829) (lf 14631420108) (lf 2089143) (lf 11342749829)) (node (lf 12819243183) (lf 5839167571) (lf 3277079) (lf 12819243183)))) (node (node (node (lf 13221798021) (lf 91882494582086001678942224) (lf 14967038151) (lf 3244331)) (node (lf 7674638247921714299016) (lf 68723839311917) (lf 15101321423) (lf 3490145)) (node (lf 6241624097) (lf 1459212463857246212) (lf 69826572574823) (lf 6241624097)) (node (lf 1035923583082487942) (lf 7449747535) (lf 139104060407996) (lf 1035923583082487942))) (node (node (lf 40133315338247) (lf 132504104607889) (lf 14967087323) (lf 3522871)) (node (lf 434181) (lf 1135012671898681516) (lf 9445746397716005191888) (lf 3285391)) (node (lf 6509830169) (lf 118211393167559) (lf 131407143362735) (lf 6509830169)) (node (lf 163831125229612) (lf 1712209) (lf 141304358772929) (lf 163831125229612))) (node (node (lf 84122371432581) (lf 1396149973036711958) (lf 8389402717) (lf 3457353)) (node (lf 118207768879251) (lf 17114341567) (lf 13208364209916567371814) (lf 3375485)) (node (lf 123708011454617) (lf 12101532530700077006856) (lf 9445818464107209818288) (lf 123708011454617)) (node (lf 15906349229) (lf 123709085573265) (lf 3326211) (lf 15906349229))) (node (node (lf 112711552868493) (lf 4228358203) (lf 1826911) (lf 3539285)) (node (lf 119309428007049) (lf 106115557171377) (lf 1941613) (lf 1376296)) (node (lf 30239724216359) (lf 7315529805) (lf 8523849851) (lf 30239724216359)) (node (lf 12819226767) (lf 1531274456545771588) (lf 3424537) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6a38dc3350829 0x1c7e2ff871d8db2 0x105a390c57f0b55 0xb740e3472387ee) (w 0x159c2d542d785ae 0x17b4340841a85bb 0x942392c0f70bf6 0x1bbc340472784ea)) (q (w 0x13842b682608e53 0x179c2f486b30c7a 0x61420d86870d12 0x18d22f3c33509da) (w 0x1cb62fd872b8dde 0x1a64397c6e30dc1 0x1cce258858b0e63 0x6fc167817f04b9))) (q (q (w 0x175c304861f02d2 0x42e785d50ba2 0x1cde28f85a88e6b 0x97a39cc50d0b31) (w 0x18f439dc5ab0ad2 0x1a242f285e90de6 0x15bc20b473d8d0a 0x1d0637786ec8e7f)) (q (w 0x38400347438dbe 0x1cbc362474581b6 0x1d1e2a5858b0d8b 0x71a3a4c153020d) (w 0x1c323a5c2d505b6 0x1bf43a6c7070866 0x1c4421a87068e9f 0x181a3a9c6fd0ea3)))) (q (q (q (w 0x1c123aac6990dc6 0x191a3abc71102b2 0x181e30387598dc6 0x1bfa3adc6dd0ccd) (w 0x1d76382827984f2 0x1bb43afc6ef0d2d 0x15c23b1c4b50ec3 0x1bfa368c5ed0da2)) (q (w 0x1b64317476584ee 0x1c642dc87048c5f 0x1b2c34347678e2e 0x1b8c33c47698d66) (w 0x1db628684ce8ed7 0x10543afc75f0d01 0x1dc6350869e8edf 0x1dd625a87738c9a))) (q (q (w 0x19ea3bbc7590c59 0x159c2d3467b8db2 0x1c023bdc4150ef3 0xd14210477d8eca) (w 0x1e0616485aa8eff 0x16723c1c6ef0c89 0x17d406b47858b6e 0x1e2639586448f0f)) (q (w 0x71a2fac5f501b1 0x18d412e478b845e 0x1ab437786c28f1b 0x17762ee85f88f1f) (w 0x12d22fcc175049d 0x1a5433547918d2e 0x1e4e0df836f0c42 0xe8e1d183a70ef5))))) (q (q (q (q (w 0x16721d3c345000d 0xb7c188477b8566 0x1784311479582a2 0xb7420a4623837e) (w 0x12d43b982f28f2f 0x18b6371862c8f33 0x1e6e383842d0e1d 0xbd2376c7830dd9)) (q (w 0x1a8433e47838eee 0x1e7624d84208cfb 0x16aa356c6ef0d59 0x11cc25f479f8b0a) (w 0x188631081be8f43 0x131a3c2c4710f09 0x130a3d1c1530942 0xb7420b47a58882))) (q (q (w 0x1ea63c482f08f4f 0x163a317c62f0dc9 0xc8c20347ab88be 0x1ebe03581028f5b) (w 0x101a259c1430965 0x1cac36f47b1865a 0x15fc164858f04ba 0x1ed619384028f67)) (q (w 0xbc23dbc2c904b9 0x1ea412e47b98c8a 0x1d6437047bb8592 0x19223dec2f10eb3) (w 0x12aa3dfc6130db2 0x4bc1d987c18886 0xc8c26a43b3826e 0x1ed623a87b48f87)))) (q (q (q (w 0x14b41b7875b0d79 0x1bcc34487968f8b 0x18e431e85e50bd2 0x1796164848704ba) (w 0x1a122f4c16309a1 0x1e5e37986858db2 0x15bc3c087c7882a 0x179624385e50ad2)) (q (w 0x1a6c3e4c6d90cb9 0x12d43e6c35d0f97 0x1bcc36c86388f9f 0x1f462d5825d0c73) (w 0xc7a3e9c6d70ba9 0xdbc33285d10ca6 0x13540ed851a8fab 0x76c0dc47d7899e))) (q (q (w 0x71a0edc51b03ae 0x1b6430947d9856e 0x1f623eec6c70fb7 0x1f4c33447d9855e) (w 0x163a3e9c36f0002 0x163a3efc5e30dc2 0x1f8e25b87e18e62 0x1f962f6863504c1)) (q (w 0x16323f3c2410491 0x121c20a47e98dc2 0x1fb627f84ce8fd7 0x1fbe33c86e30cb5) (w 0x133a2f6c5ed0f19 0x90412e478d8a2e 0x1fce3b085aa8fe3 0x4dc098828705d1)))))) (q (q (q (q (q (w 0x177e2f085de85d3 0x18f42f0c6a10d11 0x1744329831c8c7b 0x1fc23fac36f0cca) (w 0x15fc2c747f78592 0x1fee39884b68ff3 0x12c43fec77305e1 0x1dbe3b784b08fff)) (q (w 0x163a400c3f70829 0x1ddc17847bd8f7a 0x200e1e684b68eef 0x12c2402c7e10961) (w 0x1d642c648078ebe 0x202e14d82f51013 0x1632406c63d04c1 0x178c3f4480f8a06))) (q (q (w 0x204635086608fd3 0x6b41ae88138c2e 0x18162f58604902b 0x12da40bc3d30969) (w 0x19ec3724819877e 0x175c2ea80009037 0x175e02680f68bab 0x1422360c6230d81)) (q (w 0xdbc33285d10d72 0x184e38e8612903b 0x18fa30cc5eb0c31 0x13bc1ae463f8bd6) (w 0x207e029871d879a 0x12da319c5eb0c65 0x187c0df48218f96 0x208e2b6825c8c3f)))) (q (q (q (w 0xdba412c05306b5 0xaac0e346698cd2 0x20a63ac8592904f 0x1b841ff85670b1d) (w 0x1b222f1c5e30cf2 0x1b2634e86798d96 0x20ae25b86e18aa6 0x193c2a985eb0d9d)) (q (w 0x7660ec82508bd7 0x180432fc6cb0cbd 0x20be2b48780905b 0xbca418c5190b3d) (w 0x146426848338c92 0x20de2b485aa906b 0x1cb6131872d01ed 0x173e2e885cf0001))) (q (q (w 0x18042e8c6cb0c29 0x20e622c84b08c2b 0x106241dc13f0961 0x33407b480d901a) (w 0x17fe36c85fe907b 0x201c3f5483f8c92 0x1a5c2584841890e 0x211619684d49087)) (q (w 0x3da423c56f0831 0x212617a883f907e 0x212e2bf82c90f79 0x1ea614d87a90fe1) (w 0x213620d875f0969 0x1022416c82d01ed 0xcb4205484f865a 0x214e191840290a3))))) (q (q (q (q (w 0x213242ac773096d 0x17c04e4857879a 0x18d4377861090b3 0x1dde3bb82488c6b) (w 0x12ba360c6c10a59 0x1d7c257485b878e 0xdbc3ad869290bb 0x1a8432682f48eb7)) (q (w 0xbd234fc4b70d3e 0x18f420c485f842e 0x1a04400426584ca 0xac4413463d8dde) (w 0x209e0bd82528d03 0x21860e081c50579 0x70e15d81c3057d 0xaee179878904c5))) (q (q (w 0x6b215fc81b07fd 0x4f417a481b8fba 0x14c0d648638542 0x16ba433c4ef10cb) (w 0x13722d7c4dd0aca 0x1a02434c4190ad6 0x21ae188830d0452 0x28a0ebc1d70b35)) (q (w 0x147c2d3486d8112 0x21c63f7835e90df 0x16fc2c7857f0e31 0x21d635086b490e7) (w 0x138c43bc7690831 0x198643a866090f3 0x21d6294852b0f25 0x1b1a43dc56b09c1)))) (q (q (q (w 0x1b0c2a8487d8db2 0x42400b825290ff 0x1a8435a84e09103 0x1372344c6890ada) (w 0x1a2413248838aca 0xf8c26442658832 0x11fc26343e388e6 0xc4c11b874a8d13)) (q (w 0x1b2c3594885861a 0x221e1ee84c68d67 0x131a444c49b098d 0x101a445c3dd0932) (w 0x21f432e488d899a 0x1d2c0fa83108cbb 0x1d2a43ec2b10d02 0x223e1868313046a))) (q (q (w 0x1d2c11480890409 0x223c158868110fa 0xb6411b81c690fb 0x2246186831305a6) (w 0x71a449c87b0831 0x13fc26b42d385a6 0x225e286859a912b 0x212181c30310d9)) (q (w 0x177c000486d872e 0x2266028835e8bbf 0xd7244dc33509c5 0xf4428f85510cba) (w 0x7660ec82528cbb 0x22760be82c104cd 0x193a44fc51f0a99 0x7f409b464f8ca2))))))) (q (q (q (q (q (q (w 0x21e2450c2e504ce 0xc4243cc51f066a 0x1ac2451c1590e96 0x11c420246b18db2) (w 0xad415681c68db3 0x229e00c8406914b 0x15fc2d448a98212 0xac411b83129157)) (q (w 0x22be2138406915b 0x223a0ebc2b703ad 0x12341d1488f82aa 0x21e627488788747) (w 0x197243ec15510f9 0x176c000465d89d2 0x174e2e980008bb7 0x6fa000c5d90001))) (q (q (w 0x18740df45d98c36 0x75631281d4837f 0xdba140c6410501 0x199c1b7461b8cca) (w 0x1896335836e8c3b 0xe121b7c66d06dd 0x19c41c246418cde 0xea633983a8870b)) (q (w 0x10f2332c68d0879 0x1a3c21e46678d22 0x19ae35384ca887b 0x132a336c6ab0995) (w 0x1aa4265466f8d4a 0x19c636985708997 0xea22b8c6d50ae1 0x1b8c0ea43a98dde)))) (q (q (q (w 0xa06371828083ab 0x1992320c6e30c81 0x1b8c33846658dc6 0x17c636585f08ce3) (w 0xe12301c6a10c05 0x1a8433343858d42 0x17ce32885f28ccf 0x186a2ecc6db0bb1)) (q (w 0x1b742e9461b8db6 0x6fe36e81be8ba7 0x19ba30ec6dd0c39 0x1b5c30546518dba) (w 0x195636b86548c17 0x2335c6d70cd5 0x1a5432b40018d7e 0x176e34a85da8caf))) (q (q (w 0xdb2312c6950c49 0x19be27b83ed064a 0x37607380dd000d 0x39e37b863f04bd) (w 0xdda339c17504a5 0x1752346c495093a 0x106c1fd868f866e 0xf7425f4691882e)) (q (w 0x1a8639e87228d2b 0x6bc352c7dd0aa5 0x1a9e10d804d07a6 0xc42354c7830491) (w 0x52c40146ab85b2 0x1b2e1e6835e8d7f 0x71a369c82106bd 0x175211ac2350452))))) (q (q (q (q (w 0x120c3cf46d58192 0xf141e5836e8daf 0x1b7610c82f48db7 0x1bea371c0ed0159) (w 0x42fb46ef846a 0x189435d850a8003 0x1b5c3b084b08a17 0x97a224c4490906)) (q (w 0x15f438145f7848a 0x1d8624184b08daf 0x97a3c1c269049d 0x11343b0479f8ade) (w 0xe461c880848ec3 0xdda3eec18509c1 0x166c2ce839308da 0x129c25183769043))) (q (q (w 0x22ce05785da9163 0x12da45ac18304c1 0x33436a48b78796 0x1dfe078877e8dab) (w 0x1a5c31f87410e75 0x129c210473b8d46 0x22ee2c1858e9173 0x3c400348bd852a)) (q (w 0x7ac2d440ed81da 0x186c33a48bf83d2 0x19d613482508c37 0x164a460c56d09c1) (w 0xa4445d48c3839a 0x231615986749177 0x1752463c3c10cd1 0x16aa464c669015e)))) (q (q (q (w 0x233616288cb8b0e 0xd72299c5330b65 0xe7c2d348cf80a6 0x1a468c489096a) (w 0x10441e401f803e 0x234e00781aa907b 0x1082461c1cf1185 0x16a246ac33108fe)) (q (w 0x14542cd48d78b0e 0x22c1f080a091b3 0x23762da859c91b7 0x237e104820f0c41) (w 0x6b2470c7cb06bd 0x239617988e38f7e 0x12da473c64f05e1 0x5f40d547cd8f9a))) (q (q (w 0x2336466879291d3 0x1082475c7410b59 0x97a476c0ed1162 0x20be3958741105e) (w 0x23be300865f06bd 0x6aa478c7410b55 0x55418748f3830a 0xb3c31048f5847e)) (q (w 0xf641f2837691ef 0x23e61ba847a87b3 0x1ada47dc57f1009 0xa843de48fd8c7e) (w 0x202417847bd88be 0x122424186249013 0x1224241866891ff 0xbb63df82ec9203)))))) (q (q (q (q (q (w 0x12c2475c8eb0d2d 0x185407b47738ee6 0x1a02481c1ad0c2b 0x223c43e886b0402) (w 0x117c258420182aa 0x8dc11581c690fb 0x1c7e38f84b4846f 0xdda447c8e1095d)) (q (w 0x1cac12f433f867e 0x20a417a48e18c8a 0x20ba482c29f0a06 0x17fc419482f8592) (w 0x20bc32282f29067 0x184c0d6482f8592 0x241e0c288e48c27 0x1662484c57f0b4d))) (q (q (w 0x282485c51308ea 0x21c04d490d8112 0x244602180f6921f 0x142418e86570d75) (w 0x28c00a80a0863b 0x244e1c383768caf 0x11e248ac3cd095d 0x12d223cc47d06e6)) (q (w 0x54042447d879e 0x20e200ac0a10146 0x31c1334839828a 0x127c1eb84c6922f) (w 0x147c2bf87469233 0x4c40ff80928e8f 0xdd424b80938266 0x246e033810883ff)))) (q (q (q (w 0xab445282370d55 0xcd432e46ab9122 0x224614281128cbb 0x105a01ac0350699) (w 0x1d7c20b491d8ace 0x14642cd475f8962 0x15fc3ef86f0923f 0x117c15387211243)) (q (w 0x249628c85a09247 0x422355c5c30d55 0xf4c2a9492780be 0x225618a88949253) (w 0x53c495c0e1020d 0x147c2d6492d80ae 0x154436484b6925f 0x24c616b830c8d93))) (q (q (w 0x24ce08280310211 0x24d640285670ebd 0x164a49bc5bd0f29 0x1e3c27147fb8ff6) (w 0x21ee43d871a8f1f 0x24e6288817909a1 0x12bc2b2835509c1 0x178c35986970b1e)) (q (w 0x1a0c34387290e5e 0xcd422b83f70e36 0x24ee19a841a86ab 0x12c249ec17d04cd) (w 0x33c2ef47f38fe6 0xe8c1d4493f8196 0x1d0439485250666 0xea63b484dc8747))))) (q (q (q (q (w 0x214a4a0c76909c1 0x13c32e4853885e 0x1ca435688688cbb 0x250e32c835c90d3) (w 0x1d7a43cc3f710f1 0x112c240894587f2 0x230e46182f4928f 0x34420c4949853e)) (q (w 0x253609f84b69297 0x253e24382c90e79 0x119415082bf0ff1 0x20e62438838857f) (w 0x4da4a8c53b0b65 0x1faa4a9c5b30406 0x10c420249558e52 0x25660ab84c092af))) (q (q (w 0x127629c849d0b65 0x4da4adc5bb0f45 0x4124aec4c70762 0x12842d9495f82a2) (w 0x14e425485b292c3 0x146415a859a8a73 0x25960a787ae92c7 0x259e202838d080d)) (q (w 0xbca4b4c8e105e1 0x15fc3c0496b842e 0x25b614282bc8f03 0x10824b7c46f0815) (w 0x1342078c0f1068e 0x13c07b43478a1a 0x1adc31f87b692e3 0x17960c285e48d6f)))) (q (q (q (w 0x10124b9c4870f01 0x126c3bf49758882 0x3a41a2879c8eff 0x110c3d24345886a) (w 0x19be033866e8f4b 0x11124bbc1e10a35 0x125422249798926 0xeb41d785b2892b)) (q (w 0xec404c809292f7 0xbe0988103005e 0x131a049c3870805 0xa7c407409982be) (w 0x203e164825e870f 0x77c28d497d8482 0x26063b185ac92ff 0x260e2b183af0ab5))) (q (q (w 0x40a4c2c14505e1 0x109c202498780ba 0x262e02e81069313 0x263628685b50b31) (w 0x4124c7c5b70b31 0x434144499182a6 0x265613586729327 0x150a4cbc73f04c1)) (q (w 0x88c3c5454383f6 0x13942bc834a8f17 0xe0c21d836e9333 0xb3416787928707) (w 0x267622b85e29337 0x44a4bcc46b12f1 0xa0c0e34287850e 0xa0e2ce859903be)))))))) (q (q (q (q (q (q (q (w 0x163400785df0705 0x4c21c1c2490b1e 0xa9c3d5499f850e 0xa942c747ab8afe) (w 0x41403584369343 0x22d40b449a38202 0x187c2ed860b01aa 0xeec2a0460b8c42)) (q (w 0xa8440245418406 0x21dc27049a588be 0x269e1e687cc90ef 0x26a61f8815d0145) (w 0x26223bcc779082d 0x5e441a49ab88e2 0x26be21287ac935b 0x21ba40bc143102d))) (q (q (w 0x12da4d8c57f090e 0xeac4cc49b3879e 0xaac2fc499989ca 0xc8c20449b584e6) (w 0x26e62e08738936f 0x225a22ac455116d 0x43405648b78b6a 0x26f61d684c89377)) (q (w 0x23441ce85670fd5 0x234601c81aa873b 0x5760ae83f1098d 0x25da36cc4230db1) (w 0x10a43bf4977872e 0x258e2dc89628eff 0x24a219c4330f59 0x10d433740938712)))) (q (q (q (w 0x9de13b86728cdf 0x1ef24dfc46d0e71 0xdc447c47bd828a 0x241610a890491f3) (w 0xe8e1e1848d0745 0x1b637f806d0df5 0x19aa459c0b71165 0x7c413f861f10ea)) (q (w 0x162c39085a703a6 0x1cbc33886650dea 0x2ac39186830bc2 0x2ae1fb824501a6) (w 0x1c840e9827f11ed 0x178439786f50b16 0x74c30f46658d06 0xb3c36886df0b16))) (q (q (w 0x199a335c25904fe 0x16ac37a836f022e 0xccc19a866d0cd6 0x176c2ef8665082a) (w 0x10f2333c0d50baa 0x14242928625022e 0x9fc16785d90d72 0x162c39085a703a6)) (q (w 0x1a14332872f0dea 0x199c39186830bc2 0xc5c18d83f70156 0x177c33686d08157) (w 0xcdc19a80d304b2 0x1d0420a84170e42 0x2ac2c741178e52 0xfdc18d81170dbe))))) (q (q (q (q (w 0x15c4311866c8157 0x96413f82cf03a6 0x1c842c5858f066a 0x1d043748415082e) (w 0xffc33b867d0e52 0xffa055c3f70156 0xe3c2d0411790e2 0x1cac394899684b3)) (q (w 0xfec065841884ff 0x137a332c3350ae3 0xcd426e46679046 0x32e06584168cd7) (w 0x124630e86930921 0x982336c3350831 0x14c2338c0d3048a 0x72c0b641ef83de))) (q (q (w 0x208e304816c8d27 0x422438c0df0209 0x19ca47bc43102be 0x50c37d49c184ea) (w 0x26f64de84c29387 0xbba4e2c76310dd 0xa406c48e191c2 0xdda4e3c25f04ba)) (q (w 0x16621efc3e907be 0xdf425843e98a32 0x109c38749c9896a 0x183c0c649cb8dfa) (w 0x239c37b418d8bb6 0x5a42ed860c91cf 0x273e1e68550939b 0x274628983e50ab1)))) (q (q (q (w 0xbc417a82c311bd 0x21f60a2887c93a7 0x273212cc38d04b1 0x246a4e6c249001e) (w 0x174c3c349d584ea 0x275e135824e8f0f 0x19a23d7c42d0f5d 0x209a4ecc4850902)) (q (w 0x78404149db84da 0x277e18b87d293bb 0x2ae2bf84870155 0x1cda4f0c1850fe1) (w 0x140c3c949e38afe 0x279e2b6866a93cb 0x106a4f4c33506b1 0x34c20b49eb81a2))) (q (q (w 0x52c068882e93db 0x253c20d482f890e 0x1e7c4a549ef890e 0x27c607281008f3f) (w 0xa3614682970c45 0x1ca43a082dd0e35 0x17d216ec645052f 0xcd443d45f58ba6)) (q (w 0xcf406a889290f7 0x27ce0a582f29127 0x1ab4460c8c104b9 0x39421049f58c7e) (w 0x27e602981ae93ef 0x21ea48bc2c1122d 0x16b243dc7290d5a 0xb244a7873f01ce)))))) (q (q (q (q (q (w 0x27324fdc48701a2 0x9044f0825f0152 0xa6c3fb83870316 0x1bdc319863f0afe) (w 0xb244f186f10e5e 0x1cfc26d87d08de3 0x27ec243894f13de 0x1e4226dc0d10592)) (q (w 0x121c2574791879a 0x1dcc17a47f7879a 0x1cf439f80e68ee7 0xb24068878101cf) (w 0x1f1e3e3886e8e7b 0x1bcc2b586b10cd5 0xcd428f886f0f8e 0x27ee164890693df))) (q (q (w 0x27aa4fec0370699 0x90c12e49eb890e 0x122429485a693ff 0x280e2ec86b89403) (w 0x235a1eac61b07a9 0x14c1af461b858a 0x187c0c185d486bf 0x281e10c82ee940b)) (q (w 0x21ba504c5270c3d 0x117c41d4a0b8afe 0x283616082f09077 0x283e16582c50c41) (w 0x137a441c8830e6d 0x147c4378a118aca 0x28560c2887a9427 0x28a50bc37f0b25)))) (q (q (q (w 0x3542ea4a1980d6 0x224e0c588929437 0x7b60f681f109bd 0x154a000c001138d) (w 0x5344b544df83a6 0x271e06285d492d7 0x6ba50ec11b05dd 0xb40d54a1f809a)) (q (w 0x288616485a8805b 0x1a4e0d586930359 0x1882511c33306dd 0xccc3e94a258486) (w 0x10d44b24a278636 0xacc2e2831292cb 0x284c44e892e9453 0x114423187d2913b))) (q (q (w 0x2c46944518182 0x2c00781ae88c7 0x28ae306869291a7 0xdba516c31706dd) (w 0x16b42d583a10b0a 0x28be0e781ae8b5b 0x232a015c02b0f0d 0x59439a48cb859a)) (q (w 0x132c36847358482 0x844105861e8997 0x160c14a85909463 0x16462cb84d6852b) (w 0x164a516ca2d07fd 0x15a42c54a338702 0x93613a824c946b 0x289e18b8337144d))))) (q (q (q (q (w 0x6aa013c0270059 0x9c20c8029004a 0x9e0698418804b 0x132a016c18509c5) (w 0x1142265c5a50a3e 0x13c426744518166 0x17de06985f68b4b 0x1b4251bc2190aa5)) (q (w 0x50c25b46d18486 0x6a40e8816c9473 0x1b462c186d083a3 0x28ee0b182070351) (w 0x6a249ec93d0355 0xb1c3104a3d8302 0x29064cd8490947f 0xc4418982b105ad))) (q (q (w 0x8bc34089308627 0x2542117c3130446 0x9443ec831385ce 0x254617381c69263) (w 0x384047899f026d 0x163c2b48248811f 0x106619b8418933f 0xb8c2d98541026d)) (q (w 0x254a521c1c70ae6 0x247c521495385ce 0x16dc0a989530fb2 0x291628e85b2923f) (w 0x1062521c9531485 0x5d44eb441981aa 0x254e4a987d893af 0x5a201dc03b01ed)))) (q (q (q (w 0xb840e341698c12 0x7ec3ec42e185ca 0xf944e8859b0ac6 0x128449842e58a26) (w 0xb1c3f845138b6e 0x15420f7c53103de 0xa240e345318a46 0x11442ef8a2c9263)) (q (w 0x13ec3c581b888a3 0x11424dac175136a 0xb4a228c0c10166 0x10d44c342d385b2) (w 0x274618d89de930f 0x19ae33585650e6d 0x1a4efc0e31321 0x1bf2075c0ef01d6))) (q (q (w 0x1da433640ef8176 0x134c4bb80208ed3 0x26564ca8700945b 0x1c62523c0110d95) (w 0x150409a4a498aee 0x1acc37a8a128a83 0x1c02525c6870bc2 0x5344d9426b84d6)) (q (w 0x25064a0894a9367 0x246e0a9891b0e89 0x7fa4a5c49f06ed 0x12941bb41ff821e) (w 0x293e2458450949b 0x29461d183331285 0x4da2fcc7d90bf1 0x7d42fc4a5383ee))))))) (q (q (q (q (q (q (w 0x2aa0dbc1b70372 0xe3c28d40ab88ae 0x6da0fac4d509a2 0x62c13241b782ea) (w 0x14044f24265867a 0x154c1cf854c8bf3 0x27962728712873f 0x13c10e883301ed)) (q (w 0x295610682f29067 0x20ca477c8ef01ed 0x1bd42d74833828e 0x105434385e10d66) (w 0x16be19d848d0a52 0x97a2f0c4a91499 0x1a1c31f86b313ce 0x20024f3c66d0d16))) (q (q (w 0x123419987810f2e 0x200628e84e48f2f 0x1a526c5730e25 0x113c3c940db81b6) (w 0x15ec389444f88c2 0x295e153871688c3 0x1c6a501ca030a11 0xea242ec3cd10ba)) (q (w 0x27bc19a871b0aca 0x5241e984b68753 0x296e1ee837694b3 0x1d0e3fc874312e5) (w 0x13222a0c5730a81 0x15dc3814a5d87ce 0xddc3d2854094bf 0x130c263838912f6)))) (q (q (q (w 0xb7c25085b302b2 0xcf419d87d28a83 0x2006198880092f7 0x1c0a530c08b0145) (w 0x11cc1bb4a638af6 0xebc1bb4a6588d6 0x24642358376875f 0x1c1c3a983e30986)) (q (w 0x62c19e880c94cf 0x1c1c3a983e294d3 0x125c1bb43e38e22 0x87449449199232) (w 0x28fe1618a3e9253 0x1c4437e815314cd 0x299c1f1891894cf 0x1bf40a987070ea6))) (q (q (w 0xa1422243e38e22 0x166628b85989233 0xea2533c4871491 0x59c39a43a98a3e) (w 0x29a606a8a688e6b 0x29ae0c183371019 0xba21a5c0370695 0x29b629f83b90776)) (q (w 0x1d0420b80c71139 0x1c7244ec7290d5a 0x75c3a54a6f80a2 0x175a0ebca29061a) (w 0x1b843fb45d78292 0x28a606187008dc3 0x1e4a538c6fd04ea 0xacc1284a738a4e))))) (q (q (q (q (w 0x29c653880c30e02 0xd8e08283630201 0x135253ac5730e31 0x1d2a53bc32502f6) (w 0x1bdc5094a79856a 0x29ee12887009427 0x29c453ec0f301dd 0x257624f895c94e3)) (q (w 0x1e3253fc4e90e25 0x29c4382478d8642 0x2a0617181c694e3 0x4024aac33112a9) (w 0x1bb441b48d191a2 0x1bb616487bb05e2 0x21d2400c17d1001 0x169e2d585a7058a))) (q (q (w 0x1792171c2e312a1 0x13c426845e5866a 0x41e0718106906f 0x28da43ac04101ed) (w 0x149443f495189fe 0x1b2a43fc3c30746 0x1b2e00588d31026 0x922409c77505e9)) (q (w 0x15c00348d382ca 0x29ae06a8a6a9507 0x27721c8c01d0721 0x9cc4da49dd872e) (w 0x8be139822e936b 0x23a0ffc00503fd 0x14f4536408f800a 0x15062df85408a7b)))) (q (q (q (w 0x27ba132c0d504c9 0x13a41d445bf89d2 0xf0e1e18a508753 0x23a48fc4a1123d) (w 0x12c3e9408f86ea 0x125c4a549ef8792 0x294609e86fc9297 0x29b621a826d13bd)) (q (w 0x9642ac85370fb1 0x133c0bd832f07ce 0x14342e084f1106e 0x19fc4fa867684b3) (w 0x138647e84e0865f 0x13bc1ac89ef06b5 0x27d6088828893df 0x6a2542c4eb1499))) (q (q (w 0x1f942fd4a8789d6 0x13442cb84c28fcb 0x209c0bd80fd04aa 0x247c2b9874509fa) (w 0x247e2db835102a6 0x2032355c26f0d55 0x250606889410ada 0x1a8c415861903a1)) (q (w 0x287417941d18c1a 0x2104015875e943b 0x304059814508b2 0x29c424383f704ae) (w 0x237c50e402b81e6 0x1a8c3ff864f051e 0x20e40a284590bb6 0x2a406a84870182)))))) (q (q (q (q (q (w 0xac38182c90d42 0x1c642438a7101de 0xda2015c6ff0e22 0x2872054c0f70072) (w 0x1a8c14e864f147e 0x176c4ec84b10ee6 0x16ca41cc1450baa 0x7dc1ec843f887e)) (q (w 0x13b42ad85590e0e 0x10fa1ecc53b09ce 0xb942ad847703ee 0x14ec39c850d09ee) (w 0x7de2da88970fb2 0x18442c88a3b0abd 0x178443d838d0712 0x1c1c17385b308fe))) (q (q (w 0x1c4c0c283d903ee 0x1c0c3ec853b0ae6 0x15dc28688970e72 0x7420fbc3fd0b6a) (w 0x20e42ed84550796 0x51405980c10432 0x15b443b41d188b2 0x74406a8a69067a)) (q (w 0x15cc389818509d6 0x7dc38a85770e06 0x29c451482470dfe 0xae388802b07ee) (w 0x1a820e8c9d113dd 0xba20fbc3f7149e 0x252c44342e594a6 0x252a1c6c47314ca)))) (q (q (q (w 0xe3426484c307ce 0x3f44a9438d82a6 0x54c25085130b36 0x26e425c88a081fb) (w 0x276c06e82510fb2 0x23021ecc15304da 0x1a2c343863f0d66 0x10fc527871a887f)) (q (w 0x6142d78265065e 0x1c641ec87030592 0x1c4c276833501fa 0x28a42868259071a) (w 0xd4437f83f707fa 0xac25683e314e2 0x247a07ec0ef01e6 0xea212cc02b0942))) (q (q (w 0x1f6438988a108fe 0x9b407182510af6 0xe362c2845084a3 0x16ac245841303a1) (w 0x1f2420c81f7071a 0x192439487410ed6 0xb2450e86450c8e 0x2cc0e8c2510e06)) (q (w 0x28a412c871910fe 0x3f438a821909de 0xfdc0a983e314e2 0x3cc37f802b095a) (w 0x19e431d40fd81de 0x1394048819c83ef 0xf5c29e8341077a 0x261c00381ff06ee))))) (q (q (q (q (w 0x1e343a2894b12ca 0x29b40a984f314ee 0x61450887368123 0x244389851f09d6) (w 0x287432286ad0e82 0x86453687030592 0x742048c6ff0e0a 0x24438384ef10fe)) (q (w 0x16dc38c83f702a6 0x1bfc2e287050432 0xac07e85c10e2a 0xae05980ef1452) (w 0xac0d1876501dd 0x28a401586731452 0x246063897c8057 0xc3a059c5df0db5))) (q (q (w 0xe7425a40fd8456 0x7460458136833b 0xeb405141ff893e 0xdda128c08b026e) (w 0x26e212cc46d08ea 0xa74310430f88e2 0x161421e438d851e 0x18821cec48b07f2)) (q (w 0x1de21ebc2930546 0x27ac13f83d99002 0x121c06887290e82 0x10f6193837687c7) (w 0x114602183370e49 0x115604b85f30d45 0x1142236c0cf10e9 0x2e43804451819e)))) (q (q (q (w 0x11de0b2860a88eb 0x1e9a25cc4871085 0xb244be894f0c72 0x13bc1af4513890e) (w 0x11de12084768a77 0x27229ec71f01ed 0x105a00cc01d0032 0x276245801d87f2)) (q (w 0x154c2a885051411 0x14163348a310792 0x231a2afc3fb13d9 0x16464e484b50ec2) (w 0x1b2a23ac4750df9 0x1fc22d7c4ef0022 0x1e4a305c2cf02fe 0x864409463988ba))) (q (q (w 0x11c44ab4673879a 0x1a86452859c8d0f 0x22d2365c68708e9 0x1044265471f81aa) (w 0x161c46b825f0b56 0x1d0439a85db059a 0x1c42208c2410e3e 0xf9c1bb44cb8d96)) (q (w 0x11c426489bd137e 0x54c2d5c5c10862 0x1aae0a886aa8d97 0x132e01584cb0e19) (w 0x12a42f082590b31 0x4bc3e081368b33 0x175a39bc08904a2 0x13c383476581a2))))))))) (q (q (q (q (q (q (q (q (w 0x20b41ae404f8df6 0x9842b584e08f1b 0x25042b784e1901a 0x1fc625483128f83) (w 0x25c2400c2df0a71 0x3443e0480d8276 0x1f02409c1850f83 0x2912416c185066a)) (q (w 0x1e7a41cc8690582 0x139439587290662 0x1cb407b817d0bf6 0x13b4416479f81a2) (w 0x210611588a4905b 0x210e29c87f11501 0x21d61e383c106dd 0x5243bc3c70c39))) (q (q (w 0x274a0e0c1c1045a 0x117425b4887871a 0xbca460c3c7116b 0x221c16388c78412) (w 0x247e0458014910f 0x52463c2cb118d 0x71a4a0c0a103ba 0x159c44e422d845a)) (q (w 0x159c1d4489d90de 0x85451f43a98b7e 0x22d22dfc2f505e2 0x15c08048b58796) (w 0x1d04394819c92a7 0x70604481c0833b 0x25c614e820f05e9 0xc5427f816309ad)))) (q (q (q (w 0x14444c8553035e 0x173c32948998436 0xcc420980a892fb 0x12c422686da930f) (w 0xb1c52a46db896a 0x274e31285bf071a 0x16fa4f5c0d31435 0x3418f49ed871a)) (q (w 0x27624f7c35d06b2 0x9a32ac9ef0caa 0x1542f785d307f6 0x224c1ac835d001a) (w 0x13ec0db400d866a 0x15ac20784dc804f 0x6de3a0889c80ab 0x2092207c4fb0f85))) (q (q (w 0x22cc1c644dd866a 0x33c19e841a8ba7 0x32e1fd80ca8bdf 0x209609e88b313d9) (w 0x1ab4434825b09c5 0x1ab43a0866a9127 0x86c50f466b8a3e 0x5ec19684d6913b)) (q (w 0x27be2e1870493db 0x1c92504c65906b5 0x286e0678041067a 0x15bc02a88fd04bd) (w 0x136c4a7891c80ab 0x298a26dc48701a2 0x1b6a48ec7190592 0x10f4201494f8bbe))))) (q (q (q (q (w 0x117c1538804943b 0x28160bf8a04943f 0x114c3344a3184ba 0x11dc1244a3b8baa) (w 0x2916120863f0c66 0x293e24b84690981 0x14224e7c4ef139d 0x53425a4a538702)) (q (w 0x228c155823694ab 0x1a456c8ad110a 0xd863bf836114ee 0xdcc1ba89bf07e9) (w 0xae23bfc46b10a6 0x10842ce83e906c2 0x25e4094810f0222 0x11ac25f84c302b2))) (q (q (w 0xae63bf870c8253 0x1c3c09489b907e9 0xdcc1ba82b90056 0x11ac2618157097e) (w 0x145415a85a08253 0xae62be870e856b 0x1c3a1b0c6870e19 0xeac1bb44bf8056)) (q (w 0x171426389f70a2b 0x10ac239846b02be 0x168424c83768b43 0x130a235c46b08e6) (w 0x10ac0af846b0936 0x124c094446b8b8a 0x11ce27489e88253 0x1f02005c00b01ed)))) (q (q (q (w 0x238219ec18b067a 0xab44c945a1947e 0xa9615288d2855b 0x2112143c7a5050d) (w 0xf4444c477f82f6 0x214e24383a88f4b 0x402469c8f10c89 0xbb40d748e180ea)) (q (w 0x17e2176c21700a2 0x22f42c788f18b02 0x160c478497988be 0x264e14d82ee91e3) (w 0x1e3e275878f139d 0x1c6a42bc33510ad 0x6324f4c3f90916 0x143441b418d801e))) (q (q (w 0x123e3ad848e93ef 0x23adc50d09ad 0x299612080b5018a 0x1f0a4e3c0b5138d) (w 0x50c23e4a6989ee 0xd361d5834c88fb 0x147c4f1891710d1 0xb3446b43ab8e82)) (q (w 0x245e1c484c291af 0xbd2536c4690985 0x1e720a3c21d028e 0x284a3cec42b01ca) (w 0x284e31d863f0d66 0x23a538c457095d 0x1c5253bc49f02a6 0x1fbc2394a8189de)))))) (q (q (q (q (q (w 0x1b723f7c3f707fe 0xa8409e85930eb2 0x217e0a6885e9513 0x267e316872f133d) (w 0x6ba545c5650b1d 0x116c25b46158c2a 0x14c29e4a8d878e 0x2941d8809a8a7b)) (q (w 0x2a3e4cf86988763 0x1dda543c219150d 0x215442f47778536 0xcd42704855879e) (w 0x8644c9485f830a 0x12141e0884c9327 0xed41dc84209523 0x23ce02988f2876b))) (q (q (w 0x102252ec46f14b9 0x140c2c94a9388d2 0xec10f42a98552 0x6fc2ed8627019e) (w 0xbd417881e90c42 0x6fe1bd831e8077 0x87e150814105e9 0x25fa313c4a30879)) (q (w 0xe942d44a958566 0xa43a08a3b0f02 0x119c322800f0162 0x212c178877712d2) (w 0xb242bf82410f76 0xe5c2694a3b8542 0x23ea1c8c0850722 0xc9c4b74397890e)))) (q (q (q (w 0xa84490878091f7 0x248628e89608f03 0x265a414c829043d 0x6142758a4b1426) (w 0x18fc358866692df 0x197610e865c8ccf 0x13b440f866109c5 0x19863f084ae89c7)) (q (w 0x60c3f246b188ae 0x1f862b7883d019a 0x1bca313c4a70c4d 0x199e2d486f70cce) (w 0x154a073c0e70e41 0x225a2a9c4ef0422 0x1692379c22b114a 0x220a37bc43d0a1e))) (q (q (w 0x1f9628f86ad0e82 0x1bca259c3d30965 0x2244a046f38b86 0x266a40fc22902aa) (w 0x27441ff48838906 0x1b8e08686e2932f 0xd6a509c5c714b9 0x14ca0dfc35d037e)) (q (w 0x16d448545338b7a 0x25ae164896a9217 0x101250fc57f143d 0x121c0ce4a979396) (w 0x26960a289a4833b 0x141e2ec86b90a0d 0x5e426881df04a9 0x2a66422800683bf))))) (q (q (q (q (w 0x2a6654c817b000d 0x2a6e0bd832b09ad 0x20fe029883f0db9 0x2a760bc82b704a9) (w 0xb4c34081790f05 0x2a7e21e84ce8f07 0x2a0637f8a810e0d 0x1c32514ca290e19)) (q (w 0x85c10f44bf897e 0xdb61f2836c9543 0x164c0f4837f0f25 0x252445d82f505e2) (w 0xacc2e281d683d3 0xdcc25541d782b2 0x11b42ea43e586e2 0x3844a944ab816e))) (q (q (w 0x10662b7841881c3 0x22ee28684f709a1 0x242639081f11211 0x2526234846f06ed) (w 0xa8417787590ff1 0x16f440042ef8592 0x7fe0ab81fe9003 0xab24a9c5b511b1)) (q (w 0xb643c142ad85aa 0xb662e1889685ab 0x1372350c5c30d41 0x13a433544dd89da) (w 0x1e0e2e388ac8cd7 0x23ca456c3331521 0x13b442f48f389da 0x20a6150882890bf)))) (q (q (q (w 0x141242ac14d10a9 0x13bc44c450589de 0x2a461ee83bc9133 0x2a8e0a580d10ebd) (w 0x4f416488e71441 0x126c48b888891cf 0x29b624b8a6c922f 0xe262618389098d)) (q (w 0x156164805513cd 0x98a552c51f0ccd 0x6fa31ac8670c6a 0x13ac44f41bf92fa) (w 0x1814351819c90cf 0xdec3fa489f8bf6 0x344243896e8feb 0x139401b820492df))) (q (q (w 0x28201bc4f10336 0x276436d40a1872a 0x255a0cdc5d50bbe 0x10b44c5420588d2) (w 0xfb44ad439581d2 0x87e10e821e87db 0x25a239ec4870e79 0x97a148c2910486)) (q (w 0x211e3958729108e 0xbba116c2390459 0x119442542ef88ca 0x19343b8819c92fb) (w 0x117c34f419d8c8a 0x1f7234fc1450542 0x217c2b6856f0ed2 0x115c1fb83fe8ed3))))))) (q (q (q (q (q (q (w 0x1a642b387de9317 0x2aa61648984954f 0x27ca3b5c76b132d 0x1f3a4cbc20d058e) (w 0x1dba555c3c10666 0x25321fcc48107f2 0xf0425a494d88be 0xa840f484b6955b)) (q (w 0xdfc2c541e988be 0x13f21bfc45b095e 0x2abe26784d702ee 0x154a2ecc2c70bb1) (w 0x5140f445538a06 0x21b60f0886c83d3 0x15320d0c0330341 0x4da558c58d039a))) (q (q (w 0x27f2559c08705fa 0xc0c34049fd876e 0xfcc1d6808e8607 0x15c051809b0716) (w 0x1a04380408f810e 0xace15987008147 0xa021c5c4f11271 0xa062c38243059a)) (q (w 0x1e821d6c4190e3d 0x1a413d44198b82 0x2072340c103020a 0x1afa106c793041a) (w 0x24aa38fc14b0ffa 0x268202ec0db00ba 0x1fca317c2a50c5e 0x1d7e243875f0ace)))) (q (q (q (w 0x1a18ec3810639 0x1c021cac871072a 0xc4133426984d2 0x1bcc2b140318066) (w 0x1e862e184f10a1a 0x106a3f9ca8f0961 0x1a9444e47fd900e 0x32c25546a58436)) (q (w 0x201e0a18a1e8197 0x1a0a44ec45f1511 0x120400e46838fbe 0x1f7e27f8836803b) (w 0x20de09e82a1107d 0x180c397864d1185 0xa42301c29f0bfa 0x36c08242918586))) (q (q (w 0x35419b841a81b7 0x112c2c08660907f 0xa60148a648cc3 0x972461c7411441) (w 0xa6120825f0052 0x22e2495c155026d 0x249c06d48b981ca 0x4d206dc14f125a)) (q (w 0x1d7a09ac08905ce 0xf8c25c42e78592 0x149629289808973 0x191c2fe89111049) (w 0x11344a2475f827a 0x193c50649118902 0x23ae47584b0924f 0xa8451d811d0ff1))))) (q (q (q (q (w 0x202e2bf880a925b 0x266a3a4c91b0e91 0x614543491b8a02 0x176616185d8928b) (w 0x12ba116c22d0cad 0x257a4cdc3c5090a 0x12a40e8495f81ca 0xc44420830c9343)) (q (w 0xf9e1f384189083 0x2ab220cc44b07f1 0x14043fd4a0d890a 0x112c4024a218796) (w 0x170c15a444b8b02 0x9d613a8700856b 0x1c020b7c16f0e01 0x94c380424f849e))) (q (q (w 0xaae155870084a7 0x1c02158c2b10e01 0x9cc380425584aa 0x9b6136870084e7) (w 0x1c02157c2af0e01 0x5e4380417582ea 0x5ee0bd870082f3 0x70a13dc24704f5)) (q (w 0x92c38041c3848e 0xade15b87008497 0x1c020ecc1d90e01 0x220438047d98fb2) (w 0x209e41387009103 0x1c02435c86b0e01 0x19d438048c5918a 0x80610087008ceb)))) (q (q (q (w 0x1c023bdc77b0e01 0x2704380427784ee 0x27564ea87009383 0x1c024edc9db0e01) (w 0x275c38049b5936a 0x8be117870093af 0x1c024d6c9ad0e01 0x91c26547278e4e)) (q (w 0x9e01387008997 0x1c024f6c9ed0e01 0x1e0c380477f8efe 0x11d612384748f07) (w 0x1c02126c24d0e01 0x91c5144a65952a 0xb5616a87009453 0x1c020ebc1d70e01))) (q (q (w 0x2a643804a879536 0x77e0ef87009513 0x1c0249cc9390e01 0xc0c3804a8f953a) (w 0x91e12386808607 0x2921c5c38b0e01 0xb3439a468187d6 0x28762118a1c8e03)) (q (w 0x1f7240fc81f0145 0x236c4704a958d5a 0xaf41bb822b02a2 0xa1408781c7010a) (w 0x2160038745015a 0x2752115c45b1441 0xa842c748db82be 0x10c4cb882491c3)))))) (q (q (q (q (q (w 0x1a8c327860501ee 0x10e06881450d7e 0x1f741c089290019 0x13a419a84730ad6) (w 0x274c2b987130cda 0x1ab43948715079a 0x1c440a288ad1222 0x1f24351864f0d2e)) (q (w 0x12dc34e86790d36 0x1c6438a8043079a 0x1c44223814505ce 0x1ca42ff80ca801b) (w 0x2332021c6450c92 0x1d0435187611392 0x25c42fd8605113e 0x263438a40cb918e))) (q (q (w 0x1534275846085cf 0x167c31184ff03e2 0x27cc145828f0e06 0x1b7436d83c513a6) (w 0x111c22682e70432 0x25c425884b51392 0x1a8c38c887d0e2e 0x180430280cb0cf2)) (q (w 0x10e05780430956 0x297a065c5671349 0x1eb20f8c0cb1546 0x10ec24742e78852) (w 0xf6420d438188ce 0xf663a0872904fe 0x1ab412e856d0fb9 0x2774543808284bb)))) (q (q (q (w 0x934010815b0562 0x5ec4ea8067064a 0x93615982d88107 0x28ba16cc02b0e2d) (w 0x13dc267442982ca 0x239a247c3210a1e 0x15ae16489690ad2 0x19b627d817509a5)) (q (w 0x170c4208a791109 0x15a435b8a108b87 0x199c3598a108d6f 0xb24333463b8c76) (w 0x17640b44667830a 0x61431d89e082d3 0x1ace0ac87828c77 0x18e2298c20b0a61))) (q (q (w 0xf4c51c4639889a 0x1e0e21984748db7 0x1446288817909a5 0x123c144811108f5) (w 0x10bc18981c70146 0xc8c27b85110f5a 0xb8c38c447b8b7a 0x1d2c382448f8e7a)) (q (w 0x121c399448f891e 0x292422f813f0afe 0x13dc19184cf09fe 0x1c441fe83510e9e) (w 0x1eb4212870f085e 0x123e247874e8e67 0x1eb4217845f0e21 0x261c2b885da9083))))) (q (q (q (q (w 0x1ca4443883d0016 0x1bac36f864f0c0a 0xa8426784ff0b26 0x1cf438c884103e2) (w 0x1bfc3a780d10296 0x1ccc3818a6902ea 0x1094387832309ee 0xff43d6842f0e22)) (q (w 0x11ec4db41f186a2 0x162423f84870e32 0x14443998703091e 0x1094387832309ee) (w 0xff43d6842f0e22 0x1814054447b86a2 0x12c43fe86a30662 0x123e0c28a4c8153))) (q (q (w 0x13dc09f845f0151 0x2792054c70f01a2 0x2a2288c17d030a 0x1d3c0f8870508f6) (w 0x109419187330e06 0xff43d6842f0e22 0x52440c40a986a2 0x1bec2eb86050d46)) (q (w 0x5d437f80a907de 0x1ccc38180d114d2 0x10bc38884250e1e 0x1eb41fe83510e9e) (w 0x1eb4217871108be 0x2a43b687168153 0x1d3a054c4f70646 0x2a41fe83510172)))) (q (q (q (w 0x10bc3d640a98f5a 0x1de20f8c7110293 0x7c2212c7290e82 0x11ee21986fd027e) (w 0x1c0c14580d11091 0x5d44ca821d04aa 0x2a438a86ff00da 0xe423d84330dfa)) (q (w 0x25c0918a5880db 0x19342f887710ae3 0x175e1e982190c96 0x494090845514b1) (w 0x8642eb814707a6 0x51e45a819a824b 0x2dc30b80cf0ee2 0x1c4c27581af0c2a))) (q (q (w 0x95413e81630af6 0x8640d186fd14f6 0x51a067c0a70e0a 0x17fc3b880b708da) (w 0xa2c36e86490c9a 0x16c00380a7019e 0x1b409286fb00c6 0x1bf401c847b0e0a)) (q (w 0x1e0c05487150866 0x8a404480a080b7 0x1b60aa80a3103e 0x60c0128549034d) (w 0x19d40b187030fc2 0x111c25b806d04aa 0x101c03889b706ca 0x1c5401c83230006)))))))) (q (q (q (q (q (q (q (w 0x68c02d87830152 0x17442fd87290046 0x10cc37e846d0c02 0x86c2b8402588f6) (w 0x1c03186fb07a6 0x11b430085f1004a 0x11ec45a819b0046 0x2bc05487150072)) (q (w 0x9621986fd016e 0x1c5c38989b10e31 0x1c0c462857b0aee 0x18143a080f701a2) (w 0x1c5401286a30d2e 0x1bf401c847b0152 0x9602d87830866 0x1bfc27d817509a9))) (q (q (w 0x961918783004a 0x9402dc9af0e1d 0xb541348266804b 0x9601281f080c7) (w 0x1a5c2f780b7129d 0x121c0db8a4b015e 0x10bc203406d89d6 0x5f438c806d0e22)) (q (w 0x1bfc19180630aee 0x15f4387857b0e26 0x1bf423d8025136a 0x3ac05487150866) (w 0x2bc0cd406d904e 0x1c634b80b7116a 0x7b416888b30c85 0x98c130856d0486)))) (q (q (q (w 0x13ac038872b0d5a 0x13ac19e896f030a 0x26dc1c98a6480e3 0x13cc26780a914f6) (w 0x1c438940a18646 0x2a438a80d10142 0x1c0c175847b0dfa 0x26d437f843300da)) (q (w 0x1b60f8805b004a 0x1dca050c89d0e2d 0x49653d828b14ce 0x19c425b83cb12f5) (w 0x1934240872b0ee2 0x86436e87730c8a 0xa2c53d4147830a 0x6144818049028e))) (q (q (w 0x34410c84eb1026 0x20bc53a8712828f 0x11ec0928703028e 0x1c1410c89b7088e) (w 0x1c44054871500da 0x16c21986fd0292 0x9c1c981da80db 0x1b437f84fb0cda)) (q (w 0x940548323136e 0x1b60ba840e804f 0x153c0f9860f031d 0x13ac4598765034e) (w 0x18642f98679012a 0x13410d86a50c0a 0x12dc37d86a30d3a 0xd0c1b483bf07b6))))) (q (q (q (q (w 0x9a438140238046 0x13430280cf0eca 0xf6c25b86fb0d46 0x111c013847b077e) (w 0x10cc37e806d0dfe 0x2a438a81490e22 0x10402480b2809b 0x9a410380cf1056)) (q (w 0x204c37d8703013e 0xfe438984eb0d4e 0xda41988341076e 0x8c54480a7009a) (w 0x26bc12c870f10da 0x5ec0bc824b0a36 0x1c5419187c302c6 0x11ec21986fd0152))) (q (q (w 0x1c442238027004a 0x13fc03686ff0292 0x8e19184cf0726 0x9f406882eb00e1) (w 0x9637e86ff0e06 0x1c42020c0af0955 0x28f430f404994ce 0x1a8c147829d0c32)) (q (w 0x12425880430ee6 0x9413487050432 0x1c540b189af0e1e 0x11ec21986fd0152) (w 0x5243888447004e 0x1c4c273806d0dfe 0x952024c02309e6 0x1c5427f80a10b2e)))) (q (q (q (w 0xc8c134870509ae 0x12403686ff004e 0x52438884330dfa 0x2a438a80250152) (w 0x1c44013847b0866 0x13cc389806d0292 0x8e4db805b0046 0x15d438740258f06)) (q (w 0x12622f8716804f 0x1d0439484870ef1 0x16e2dd849c809b 0x2602036c3cf14a9) (w 0x11944704071879a 0x27e1e68a70812b 0xd62014c0bd0051 0xe9430d40a1878e))) (q (q (w 0x2842059c81d1406 0x1dea05ec8bf03ce 0x1c3a067c4710b8a 0x12fa092c7071276) (w 0x15e4389414788d6 0x55624983768293 0x11d4343814708e9 0x51c13a81d6828f)) (q (w 0x1c340a380ce831f 0x412067c18f01de 0x63e44081478e8a 0x34428f80550751) (w 0x23e0a7808e80ab 0x66e2068687097d 0x6442c801b0eb5 0x964006808b07c2)))))) (q (q (q (q (q (w 0x53c0cd840d097e 0x103442784be801b 0x1c0c3a280c7001a 0x56c50c400d81c6) (w 0x6e05582d88033 0x36072800d0e1d 0x2ae1ba837307e9 0x1bfa059c0b30b4d)) (q (w 0x3342e7415b93ae 0x5d437f40c98192 0x66e0a781d082eb 0x257a0dbc1b90dfd) (w 0x1c3c13a87110856 0x7460a889f08373 0x1f720ebc06f1369 0x10b41ca41db91fa))) (q (q (w 0x22420e813683cf 0x1c438810100ea 0x1d2c13a81e70146 0x128c08941ed8562) (w 0x140468137025e 0xac4072874b03da 0x2360a880a30556 0x1bec0a183cf0fc5)) (q (w 0x9d422f81d100be 0x1e6c04141138afe 0x1c5c04681130e0e 0x1c3c393828b0566) (w 0x20e38c89c10372 0x23606f80e9000d 0x20e38785750105 0x1fa2074c98b05b1)))) (q (q (q (w 0xbc44b486470ad2 0x262c1a987068227 0x1ca433d80190fd6 0x1ac436f86e5077e) (w 0x15fc24383f70b1e 0xf943a281368033 0x20c206881f045a 0x172405180890556)) (q (w 0xacc0a8827510d6 0x155c3bf80848373 0x10cc07081b907d6 0x172413b80190e1a) (w 0x1bec377886b0112 0x20c0a88719095a 0xaac145874b04ea 0xacc38b845f0146))) (q (q (w 0x117c14583968033 0xacc38b80830286 0x6615880190e32 0x57c46d805d0209) (w 0x80202ec43504ea 0x24cc03a408584ea 0x9d447b8431114e 0x19e444c40e182be)) (q (w 0x1b9437386190f92 0x15fc2c781b98dd6 0x7ec1e889610e32 0x1acc3a588a30e2a) (w 0x119438386fb0146 0x1c3437f82b10516 0x1c5c13a808501c2 0x21602e87270566))))) (q (q (q (q (w 0x1c5443983d10371 0x1c3423287070df6 0xacc38b828b01c2 0x2142e386ff0e4e) (w 0x3ec181405d80ba 0x22425e84bb026e 0xbe40af827501b6 0x21402e87270146)) (q (w 0x544117405d9382 0x38613a8794810b 0x424129801700e9 0x38418082351266) (w 0x10dc39382ab04ea 0xff4041840d00ba 0xe843b74017810a 0x20ac36487e311e2))) (q (q (w 0xf4c0a185b308fe 0x1e5437d820703f6 0x2a14388845f0402 0xb5c0f281d70dfe) (w 0xa2c13a87150146 0xacc38b83f70562 0x8dc07040858106 0xaac00b808501f7)) (q (w 0x3ea00bc05d0e4e 0x25e2042c7270556 0x3ee22f85931336 0x1b2453783a112f1) (w 0x164c2198a810e0e 0x1a6434d872f0f92 0x117c1e981430966 0xa2c38886fb0e2a)))) (q (q (q (w 0x79402e82b30e2e 0x8d404286ff040e 0x16cc23f82ab0f16 0xb5c05180e103f6) (w 0xe620dcc7270562 0x1403a832106ca 0x1d14080812f1122 0x164c27f817b0102)) (q (w 0x117c25986990e5e 0x11e437c818f0e16 0x12a41bb81b90e12 0x94c2d9847f094a) (w 0x1e2c11a81fb03f2 0xb5c04280e10602 0xa2c13a80170146 0xacc38b82ab0562))) (q (q (w 0x1c42002c05d0e4e 0x1402e80178032 0x9438640058e4e 0xd8c3f687fa8033) (w 0x1bec21b83d30286 0x7d2040c9a3020a 0x1c5c040874502f6 0x1d12040c40d0e2a)) (q (w 0xd9c21b4085904e 0x2040428101020a 0xa2c13a80170b7a 0x14182805d0562) (w 0x1c5c22f8083081a 0x3ea040c7270566 0x196c32f872f0d3a 0x15cc38983350e3a))))))) (q (q (q (q (q (q (w 0x1c1c3a281010072 0xa2c0f28025104e 0x1c5c13a80830dfe 0x28c4e083050566) (w 0x5c2de87150102 0x1c44002872700ba 0x12fc38b400580ba 0x1763748592802f)) (q (w 0x188a040c1851029 0xbc417a82c5041e 0x1c52041c8c7051a 0x1d1a038c71900e2) (w 0x1bea042c50108b6 0x40402b80a38282 0x15e071826d0272 0x386071826d0201))) (q (q (w 0x43453d81d90579 0xbac00384bf015a 0x63e02f842b0862 0x7640b182e11279) (w 0x63c37d41b984a6 0x15c07089df0282 0x1c44136813901c6 0x3c202bca51028a)) (q (w 0x10d41f640e1894e 0x63e1b886f681e3 0x14c201bc537006d 0x13b450a41d189d6) (w 0x7b62428aaa83af 0x2f20f8c79705b1 0xd5416c40bd83d6 0x7d60b3847683e7)))) (q (q (q (w 0x16820fcc1cf0419 0x8c437f41fb8482 0x83611986fe8403 0x1bfa0b8c1710dfd) (w 0x88c37f416f82de 0x8a611d86fe8447 0x1bfa116c4f90dfd 0x13ec37f422f89ea)) (q (w 0x8ce13986fe8463 0x1bfa11ac23d0dfd 0x89437f4227844e 0x1a603486fe844b) (w 0x1bfa037c06f0dfd 0x18437f406580ca 0x16602c86fe80c3 0x1bfa11dc2710dfd))) (q (q (w 0x64437f423d84d6 0x64e0c986fe8323 0x1bfa0cac1950dfd 0x5cc37f41998332) (w 0x5de0bb86fe82e7 0x1bfa0d8c1b10dfd 0x6cc37f4197832e 0x6d60da86fe8367)) (q (w 0x9f20cfc1a3033d 0x68c27e426b8346 0x1d60d1807484e3 0x9ea03bc1a300ed) (w 0x52c02141a38346 0x9ce0ba84d48087 0x9ca13ac26d14f5 0xa843a14273845a))))) (q (q (q (q (w 0xa041ce850484ef 0x46c08a80af0baa 0x184052427b816e 0x1a02030c07b0402) (w 0x89c0e3427d846a 0xf344a8420d841a 0x89e38887150b3e 0x1c620aac49902a9)) (q (w 0xc9c26942818aea 0x11bc204428d8a1e 0x4c0df42ab864e 0x199443281af030e) (w 0x14c19a86850fb6 0x24320dfc7c909ba 0x47413d42b1844a 0x19603288f684f7))) (q (q (w 0x13a40298219120d 0x18944f581fa857b 0x164c2c085010cd2 0x1f72168c29b0b1e) (w 0x18cc35686eb1516 0xcb445742d58c56 0x8bc0bb884485af 0x229c0cd807485f3)) (q (w 0xc0e4fe81368603 0x76c4f043058842 0xc8427b836c83b7 0x24bc46a87e48643) (w 0xa844be43418e82 0xd4e0ba82528687 0xd4a1aac3410c89 0xdf424843638efa)))) (q (q (q (w 0x15441e4850a86cb 0xd9e28f84ed10ce 0x27fa1b4c0690201 0xdb610788df147e) (w 0x22aa02cc059121d 0x6da165c2cb0a56 0x64c01981c702de 0x5be16f85328067)) (q (w 0x1a1b8c4990d29 0x1ca1a2c66f068a 0x10c404c41938326 0xf7423483768133) (w 0x57c04c8a5d0986 0x222c1bb40998862 0x5641b9c91714da 0x108c1b941598846))) (q (q (w 0x14640b984d086e7 0x7360e684de82e7 0x226a007c00f02d1 0x2484449416982fa) (w 0x10d43a443758582 0xe3c4bf824e86fb 0x8bc0ba84d109aa 0xe3c532824e8727)) (q (w 0x8bc0ba84d109aa 0xe3c4bf43958466 0xe5e28b898e871f 0x32407a86090d25) (w 0xd9420b40c988c6 0x160451b839f0b26 0xa7c1c385030ace 0x15c17940f58432)))))) (q (q (q (q (q (w 0x1764411429f9326 0x164c008831c86cb 0xc7622b872f133a 0x6d21c3c2410549) (w 0x259a0dac175045a 0x5442e14399884e 0xa94501427984f2 0x149c10589ce854b)) (q (w 0xf2e2448524873f 0xa21e9c98114e6 0xa616482f10f12 0x12241e085291301) (w 0x7ae0f586c087b7 0x1c3420680b91395 0x1c1a05cc70d080a 0x2e21f2ca7f004a))) (q (q (w 0x134205cc44708b2 0x19e411343eb845e 0x19cc25a828b0d3a 0x1c541e684ef095a) (w 0x1cac0488340844f 0x234c17840918592 0x4a41b883768683 0x1c321b8c5c107ce)) (q (w 0x1c441f3c0c30db2 0x126c38843ed8172 0xfc437d43f98172 0x28ec09c81410982) (w 0x111c1fc857d0e06 0x2e438884750856 0x28ea1fcc3ed0e2e 0x15f426187030272)))) (q (q (q (w 0x1c5c1fc85cb0936 0xbac22385a307da 0x2e438884750856 0x27bc39c43ed8502) (w 0xf043b18a0087f3 0x108c22384048783 0x33c38b84650e1a 0x28721f6c3ed0e0a)) (q (w 0x1c42207c4930932 0x1a05cc3ed0172 0x962156c1c7055a 0xfe4116850d1306) (w 0xfb617589ef0452 0x5621fcca8d1039 0x103c1b841598b8e 0x257a1b8c42308e2))) (q (q (w 0x3cc206870d1396 0x30c23a875d0e0a 0x61440d89ce881f 0x100a20ec4ef0a3e) (w 0x22e421082590c4e 0x107c181442f81ca 0x147c31d82c1085e 0x3940a885790e26)) (q (w 0x272c383871509de 0x103423a80f30e1a 0x7dc1cf441f8dae 0x30c20f41f78c16) (w 0xe7e382840f0502 0x278c50088830e05 0x1c4c2be808510de 0x15e42bf8707079a))))) (q (q (q (q (w 0x1c5c3d586df0e82 0x19e42a984ef0e22 0xf3438b87ab0dce 0x103c14087110e0e) (w 0x167a042c715073e 0x30c00c439f8882 0x28a2042c0850033 0x272c514440f8866)) (q (w 0x107e23a80f3081a 0xa6404886451551 0x29fc389841f0dae 0x1c5438887070502) (w 0xa02048c579010a 0x1034012870d0052 0x24436b8299028a 0xc0a014c711010a))) (q (q (w 0xb0423f879d01ca 0x1b7c3a089e31416 0x15d438c857f0b1e 0x1c5c0af80b90e26) (w 0xa9c2bc847508d6 0x1c54382846b0e2e 0x30c1b0408588ea 0xa438a86f10e2e)) (q (w 0xa4042828108ea 0x2162bc86d70e26 0xa404282e71451 0x4dc17b88968053) (w 0x3cc4e5842113fa 0x5442e180e5081a 0x1ed401488b108ea 0x272c382802913de)))) (q (q (q (w 0x103423a80f30e1a 0x23b447c8034810b 0x1ec44b38a970206 0x272c04280e502a2) (w 0x11d4079840d0e1a 0xd62bc80c30e0a 0x28a2042c2590569 0x57c01485c706e6)) (q (w 0xd63828475006a 0x90405880bf0001 0x19140c5872b0003 0x1c641648aa90f76) (w 0x11d4079840d0aea 0xd40a282410532 0x62c31f80008123 0xb243fc87b30dd6))) (q (q (w 0x1c5c14082410532 0x3cc05c840d07ce 0x1c4c0488711006a 0x62bc86d708ea) (w 0x28a400080a90051 0x1f2433c87a48003 0x1a8c34d869d0c32 0xd646b86208053)) (q (w 0x74410581811035 0x60405e81ac8123 0x267c00782f08173 0x3e35186990c9e) (w 0x2f614d8905096e 0x1e7444489170a29 0xd5417940e582a6 0x62e14c8aa88303)))))))))) (q (q (q (q (q (q (w 0x6860d981a1036d 0x7460ed85650fa1 0x147c35681690755 0x2ec3864169866a) (w 0xcec24687c683b7 0xc0e4a5895885cf 0x344167817f0c69 0x17ac17a420b8416)) (q (w 0x158c04983ae8677 0x12fa1aac9bf0ab6 0x9fa1b0c0010152 0x149c12483fb031a) (w 0x109439f84170e06 0x1a5c31987290af6 0x213425a83370d46 0x1c6442984870e26))) (q (q (w 0x1c1c1e680010e1e 0x88c452830c831b 0x16e43ca815105be 0x11d43ae818d0757) (w 0x298a0c6c7170e0a 0x1e9c12483fb0e02 0x1ca43a0873f082e 0x1a8c34b863f0c66)) (q (w 0x1c4c42684b5066e 0x1c3c38c8853090e 0x92638383cd0002 0x9041d7c85f1499) (w 0x1c3c38385770e06 0x63412483e78002 0x6540cc82ac831b 0x8bc17c84e5106a)))) (q (q (q (w 0x1d140d881008333 0x8bc17c819909ca 0x63438a419982a2 0x40403489c2831b) (w 0x12fc23a82f90e8a 0xd2a0d8c1390002 0x1c4a124c3b3076e 0xeac38c88530362)) (q (w 0x438784750e2e 0x6343ae87070e2a 0x1fda0d8c4750e0a 0x291a156c697023a) (w 0x19e428286910096 0x1c043f386310cbe 0x97c04e855f1196 0xab439587290e82))) (q (q (w 0x9042778333066e 0x1ca41564333890e 0xccc38742ad8836 0x1c1c24382ad0002) (w 0x29d438a80010e1e 0x1c1c120885f0e26 0x6c40c680010e1e 0x6c64298460831b)) (q (w 0x1c0c2bb82ad8e32 0x1c54000870f031a 0x544084418d8e0e 0x12fc012818c8667) (w 0x1c120c6c0010e2e 0xd2e00084bf07da 0xd5429b84010d41 0x14342d284f10ab6))))) (q (q (q (q (w 0xede38983b38de6 0x438784bf0bce 0x1aac38143ed8e0e 0x1c3c243847507da) (w 0x13821b0c3610002 0xf9a1f6c241030a 0xd2c1b087190152 0x1c5c25f818d13de)) (q (w 0x2452054c7050002 0x121c22f87ab0e62 0x1c1c000870f031b 0x25dc55743618e2a) (w 0x16240bb832d0042 0x5dc3a2810082ef 0x148c07d417788ea 0x197c39788690d3a))) (q (q (w 0xe41ae865b0cb2 0x43878335079a 0xf940bb80fb8e0e 0x5442b987150e26) (w 0x11d43ae83610e32 0x4221aec7050152 0x11d43898a7f01f6 0x12b400084370e0e)) (q (w 0xd7423a81510ae6 0x1d741b087190e2a 0x6438280a908ea 0xe8442d87c481f7) (w 0x49420d809d1212 0x1ca43a0804d0ee2 0x117c3d586df0dd2 0x1c3c38c84870e0e)))) (q (q (q (w 0x11d449b81098002 0xcca1aec2290a8a 0x1a0c39143338e9a 0x121c2bf833308ae) (w 0xd4403789370e32 0x1d7407d822906ba 0x1c1423a80010e1e 0x63438c40fb8152)) (q (w 0x1c1c000870f0667 0xfb4381435d8e2a 0x1c4c2bb833506c3 0x1c5427780010e1e) (w 0xd74383857307cb 0xf9e00c80a901f6 0x11fc243816f0e31 0x16341bf82a482df))) (q (q (w 0xa9636f862b0d2e 0x1f14360845b0c5d 0x13400e841b0742 0xb3c16682a50e52) (w 0x29d4120857f01ce 0x217c389816f0a8a 0x11d413787030482 0x76000870f0e0e)) (q (w 0xcd4276857706c1 0x121c0b787190e26 0x24d2073c0010e1e 0x8fc37d845f0286) (w 0x11d42a28109126e 0x4387801d01ce 0x3ec1f380190e0e 0x1c5a00ec7050152)))))) (q (q (q (q (w 0x88c45240a98756 0x2a7a073c30d0622 0x14fc09b812f0886 0x3ee45285950406) (w 0x150c1dd83b9026d 0x66407380fb0612 0x8bc0b9874b0492 0x1c4c073c151097e)) (q (w 0x2a438a871910a6 0x12b406387170e1e 0x9e4383800108ea 0x1d7400e87050e2e) (w 0xccc38a40fb88ea 0x1fba084c0010e1e 0x270c3e6412f93a2 0x1c340bb803900d2))) (q (q (w 0x11d40a8845f025e 0xcd438a8a7f079a 0x121424087070e26 0x2172097c0010e1e) (w 0x50e1e684af154e 0x117c3838713025e 0x15cc000870f0e2a 0x1d7407d87070212)) (q (w 0x354069870508ea 0x4be000870f003a 0xf3c0bbc3690df5 0x163c3748771095e) (w 0x24dc38c84870afe 0x1c3c383812f0452 0x3ec22f81510002 0x7406384750eba)))) (w 0x12f8e0a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761333),(2,12953264180),(5,1261025489527685125),(6,9334741635062880084033),(7,58654720843010483837619204211471613984),(10,62871669684270893737582734),(11,14363033724),(12,1646645),(13,4685909891720541708343),(14,436884352253992982),(15,108312969494662),(17,14295834676),(18,1745097),(19,2089046),(20,13023910279976340234257),(21,16979255381),(22,108202919607636518030991401),(23,67103352923392055109165206),(24,855785096552194183),(25,574460400068223072287630721064),(26,122115601665567490249703468),(27,8892371079507343696007),(29,29233155003406809704853298819714185436689856610308),(32,14647975850252555255833),(33,119989466688488443333648409),(36,16912228445),(38,15237582622516415488022),(39,109960826658825),(42,2576145825548512370896274943565849),(43,100609676443681),(44,6493974569610130808872),(45,1148550411231813822),(46,1927609367239819324),(48,7674624745369370665000),(49,869295344537747508),(50,68009936535594184767217704),(52,84122371432488),(54,12986944728737325260817),(55,110511187370024),(56,628946079564870654461139730464),(58,7379346223155702169641),(59,7379382251952721133609),(64,2109625638609076444636702149255176),(65,123624471543795897587802144),(66,9335137985919043772589),(70,118207768879236),(71,72543814219039465127682183),(72,34155991790795351010910216),(73,118761551700173),(74,1711436586065502273),(76,77380144799411771429888153),(78,1540300897656692758),(79,106390084321065885277790281),(80,99135754568058423864770628),(81,9664208929),(84,9408708773485292257320),(85,1080984321119551632),(89,519972560624358360872851484139547284324396),(92,7748766923128263027132948168384520),(94,20771479586612699019866617167158247456),(100,732891937357631160930036555799),(101,563003286044172353),(103,16980385985),(109,118759605084305),(110,100615582834820),(112,118761685901447),(114,9445746395516713492633),(115,2832539045850238793527803389477877677043138600),(116,1531277205459083332),(117,12282159236),(118,14429642884),(119,1245269),(120,1148550411231764633),(122,34714767689252689766353994133019362570152945459222),(125,60450866210146090958102568),(126,77380144655278989490118816),(131,7969822202790015082632),(132,9372026922081008033845),(137,309517653216830649460676886550),(139,257519336601526065335468851208),(146,12618536826695666352150),(148,9445872500154771898583),(151,60449869937345123580289064),(154,9408839372927153684625),(161,2535581006038756245751482861297724),(163,972878685320454276),(164,1761382),(170,123710025162956),(172,1085491219684565185),(173,103366374359080),(174,77380144799411771630887057),(180,68625127698887796231433973237384142921),(183,8892371081151308882007),(184,95118829854760),(185,139103791587368),(186,11073388584),(187,6789122479188200456208),(188,11611185204),(189,11074052148),(192,294039691064753463520160791604810519805984),(197,11806488217657465561141),(198,38388006967742993730707509),(199,1085494518420775117),(200,100617059360808),(201,495228912380657396922425835560),(202,127005338427432),(203,100616522227752),(204,5132038959005897745808583107485736),(205,8191286718313780134033),(206,11843381705806361255968),(207,1035923583015108649),(208,574473698252265859756737200168),(209,864792845494951977),(216,6752080350259289186377),(217,8560118009300832780328),(218,8892123368331013423144),(219,8560118009300698333224),(220,732916120596831323782214131720),(223,8539151965798574574467002615013401),(224,8892267504412428337297),(225,138551351550005),(230,13577312602188096708653),(232,172880724449102886407739242473640274763814),(234,126034501461787381667758092),(235,124825391327875845084078121),(236,12349448244),(237,1736729),(239,15570673716),(243,7933005276386017091716),(244,940940827135494306750597283905),(245,33854018585804027250221100),(246,31435650370187261385113608),(247,7424129475846127265390361259204661),(248,38386604889082705694171191),(249,255044968012293737145826770982),(250,6287762396230307252567783200038930),(251,314470925711887846411140980777),(252,32946549349754469469339697),(253,1000275199001013015807512641558),(255,1013423728363749521),(256,97318390079528),(258,123709756711065),(261,314470925342952964936547246105),(262,132503634845736),(271,1441220607819128849),(274,97318524297256),(275,5132043907437228770324011926495264),(276,132504104607784),(277,4612194978516762591264),(278,16175145000),(279,15638257704),(280,15638011944),(281,106115287646248),(282,132503030603816),(283,132504104681649),(285,101717107744808),(286,101717106917416),(291,534848132125961283850170671157),(293,103916265316404),(294,139104395730996),(295,103366442385460),(296,62568921720526574835605640),(297,12349374516),(298,12617809972),(300,139103053717710),(302,8377402720568368475406257415856166),(306,31435871731117794429165575),(308,106115288719412),(309,864792845495762985),(310,101717107744820),(312,1080992019110232105),(313,132504304910376),(314,103366375186484),(315,38388006895682650913644599),(317,38369068186226843131953951169853415440411036688390),(318,72845344517507293060857896),(319,15237433991081509568534),(320,1761406),(321,1153060607593275566),(323,77379554463051970090590354),(326,1085495067840979108),(328,4611978784842451255318),(330,1711436585126035515),(331,124826276812127629019258942),(335,792336938111085706143752126505),(340,1711436585461579821),(341,15101239501),(342,9371770210305178263625),(343,139100906020916),(344,7674633752568625463336),(345,139101174472756),(346,1139543211641413805),(347,139100905906228),(348,1499222),(349,19647332212727234408218646),(350,2292167322926026110192649513467929),(351,4686035991410395086913),(357,14093884498193162969135),(360,4237311747681490503694134105015292247201382404),(361,106115691372716),(362,6267574083974059259697620790468649),(363,118211795427461),(364,8322211925),(366,97020982960991158001016894),(368,12819292332),(369,17114325164),(370,628940642424331268322118254734),(371,38387896287281850008354895),(372,628940642424331266672850813070),(374,2109551357672841624852033526038545),(375,4686035991409254129712),(380,127007888285736),(384,302206635302345361491416434537294422130729),(385,8302025743848535851153),(386,569519521424225362099119063190),(391,139104395993301),(393,1153061708514443439),(398,1032479775828377674836450181164),(400,1085486271211053192),(407,103064763508823717417771046),(413,279807093712908628154850344992),(414,3837386685925652897799),(415,981902929958609095),(416,38387896201692564689485856),(417,4686035991409254129696),(418,8892344071655152361618),(419,139104396050596),(421,1139543201171284008),(422,1035942826683719814),(425,12348457000),(426,633901773564598946641561166000),(430,9372026963314573320245),(431,99135754491495030840434713),(433,10268082216),(434,19647369106217581253271556),(435,500916748117353100192416018919106418147369),(436,6789122479188201316392),(438,122112945055167462204842022),(439,224306412503116),(440,1139543211977138389),(441,9445818456958974992544),(442,68626588210672242716571518999592427575),(446,1013420429426237576),(448,4612118416224659619918),(449,517280375533267470266346813816649917022214),(450,129661279064764051601522700),(451,11363757329598632009769),(452,9445746397715736666272),(453,132506654711860),(454,222105711386670),(455,1135039063399112893),(456,1044929682556952708),(457,9298240004066124398632),(458,1080990917114363944),(459,1148557008301686989),(460,118211795853465),(462,15495837029652341907482),(463,1139540462795194523),(465,15237582624165011775561),(467,968384434159108228),(468,4685981958111276752969),(470,103374594950229797806350343),(471,77072231062694448073089046),(472,7637744768020833730696),(473,9445872508951670202561),(474,1076479072627450006),(475,9445872508950462079078),(480,314473646016451016044577366048),(481,38387564205347329960124424),(485,38387564173818284277743648),(489,172882219708903692861479512153239513825312),(490,33853465129440271045066768),(491,222105442885678),(492,1022608598670229526448183894038),(493,38387195238936259928244256),(495,123709689569425),(497,1022608598670229528097451335705),(498,77077876473456040499027990),(500,140754468700333),(501,129757875568680),(508,58488567393068270474153901433129631776),(519,13490135093),(520,562197980314372827540376470963910386794500),(524,4612122917624860950560),(526,2576145825246059492003441606467592),(532,89464532510094128935411720),(537,14295834777),(542,119861063303365),(543,103669226418631032005124134),(548,4685909893919564873760),(549,4612122919274396745760),(551,37782363340203724858834988),(552,3468379739159299039239),(560,1499238),(561,1333122667058085893),(569,99136086636478846428848196),(570,1245237),(574,1585320401457192977),(583,140191423864871),(586,1148541614803345562),(604,4706090994732311239536539808825369),(607,16980295892),(613,139094664077365),(621,38387195238940657437827097),(622,99135717629532080812924953),(625,2292184663154700393794776561139737),(643,4575296993365510701100),(645,4575283472122610548780),(648,8781695123054638997543),(649,38386973832963681350492182),(650,119860794851527),(668,1153061708514320574),(669,99136086532888357612363801),(670,240188780329932554224498057238),(672,1148549861476073665),(681,111225787599515054718165033),(687,1540282755446136851),(693,314470017836872967925283364886),(712,119696643221686665119080480),(716,1153061709319758037),(725,9335137992516583030937),(726,123324527485173324740878398),(727,4169401049957609578501),(735,122113314206227216806109216),(737,1139543209829400736),(743,213856219611140),(744,3481897),(745,292767513970941958),(746,218254266122244),(749,222652312633348),(750,3318039),(751,224851335888900),(752,17114587340),(753,15385147558010427047996),(754,314467903397401870129397424169),(756,15839592485),(758,1860020734655873062),(760,3481873),(762,3172948079714691497988),(763,1396163717401862163),(764,37783101318059662709833774),(769,10367633169960086642720),(770,3547417),(771,2629917),(777,13023869716791220813832),(778,257506036793989633953746829320),(780,3547433),(782,216060075294796),(783,217707194990636),(784,222105241501740),(785,224854020571180),(786,222657145061452),(790,3416373),(793,3547445),(794,2292093043198753985496359578574870),(796,3579087227949844643884),(798,1860038328989687878),(799,3547447),(800,126034501605920164077404172),(807,3547457),(808,26374619235),(810,54500457437969413382471615938684330054),(811,7674638256168252850309),(814,314470925933311835586848563217),(815,3481929),(816,4612122919274396909628),(819,314473646274736963220765335593),(820,217709342736460),(821,124826276857168573095288894),(823,1085491218744549509),(825,279803768797938281253037219872),(828,3481969),(830,3514709),(834,3449175),(835,139103322153113),(836,9445746394416664543327),(838,140202833862860),(839,14647106647829904506884),(847,563003285104500784),(848,1139543211641413806),(852,19647258416744840498020384),(853,1139543209829392537),(854,3383655),(857,1085491218207932468),(859,314473948506191866878059012134),(863,106389641527147772022104089),(864,33854018585804027250196524),(866,3121521),(869,1139543211977121945),(872,15237573608719084118071),(873,257520848017045989605989679112),(874,1787959290313760772),(875,1761334),(876,139103322169557),(877,1585329197751697425),(878,11806425149670160670752),(880,21103786612797236257140692157595197488),(881,14429937811),(886,38386863053417298511839264),(909,12618036868861838114889),(910,99136086609449551411879944),(911,279803768724151304958333386777),(912,1720444885033271358),(914,28412966809682178847457288),(916,3383639),(917,3383607),(918,18740379517029239962648584),(919,3416445),(922,6287861431433450082987026082316294),(923,42207532655818064223487422742362464392),(925,13023973324872827199510),(926,38388006895679900658098201),(928,3383679),(930,10268893316),(933,12953575596),(936,119307280056392),(937,119303454654488),(938,2892061),(939,10805313600),(940,3121473),(942,101715093749800),(943,1030000267533357900967287398422),(944,1585336894333083680),(947,141295700901952),(948,257522661221276443965124845590),(949,8457992612893942333916327576748038),(951,29319919527919614859722784),(952,3514721),(953,29319919527907518755242016),(954,1445708813008764960),(955,37781330218939061262123040),(958,101715093651496),(959,127557644099636),(960,4686035996358868475959),(962,1148557008301629628),(963,1992356458997280194564),(966,257515709381291294091886379016),(967,2292184663154700393794777030926374),(968,15200626076827186176032),(969,3320765255823988736044),(972,29319919473864323361013792),(974,123709488152729),(975,4827787959666002072814074915397640),(976,1139543212379734209),(977,9445881507353825247385),(978,911223011752229737491532685329),(980,37781330218940160975093792),(983,7933005263191407771793),(984,14497259653),(985,314474552304843223513463930918),(987,11437553318590417354790),(988,1855518784765788192),(989,38385793119740276106379296),(990,563017030140698686),(991,2629929),(992,31435871731111196889497625),(996,3449161),(997,2892105),(998,257520848017045989606123896840),(999,257520848090832965900962103304),(1001,3320765255821304053764),(1002,3320792278522472734724),(1003,1135039063063625924),(1004,139100905914420),(1005,3449129),(1006,108202698242201285109932073),(1007,132506654638189),(1009,37783433305410893599178784),(1011,1387141674270367780),(1016,1153061708514320559),(1017,309514329740872973494287368224),(1018,3320778767723322187780),(1019,106390158108042179981795401),(1020,1711437685778513980),(1021,37782916796576829731733536),(1023,29319919527907518889558048),(1024,140203907473601),(1025,12987016787981905764384),(1026,37783433305411993916112928),(1027,4686035998008270037009),(1028,37783433354935644885319712),(1029,38388006945207401125904416),(1030,1261048029516054545),(1031,11437553318590417354774),(1032,3514697),(1035,1585329197751713809),(1038,4132561614353581309996),(1039,7674764375102713897012),(1040,1153060607123636412),(1042,96718234826095207771217926),(1043,12349120564),(1044,4612172457769041264657),(1045,279807093712985204193264795680),(1046,3800421132487614603289),(1048,139102986404013),(1049,34154847921516098097430545),(1051,37783101155916329745850390),(1052,68626588210671336022206808027711397910),(1053,1585335794821480473),(1055,12617996332615961337863),(1057,1153061708514320556),(1058,127557644353669),(1059,15237402456538739040278),(1060,19647258394216945212899336),(1061,38388006873149807557795872),(1063,14765695109),(1064,120960776315013),(1065,4685981958111478079561),(1066,29319845655362830996938769),(1067,279805582297442755326731616278),(1072,138551351550127),(1073,1441220604597764121),(1082,1837521980321570889),(1083,14499577740583022215241),(1084,314470925933311842184455307286),(1085,124825428261900238379884582),(1086,1585335794821480513),(1087,38387564205347329960124464),(1090,9445818439364976771232),(1091,14906410399175895490592),(1094,128107601895589),(1095,257520848090887012944982867976),(1097,1022571721747150195295640870967),(1098,11006746693),(1104,8191183131675536392342),(1106,139101174472878),(1107,118761551110277),(1108,7969952807728964640901),(1109,1720444885033402430),(1110,3579060206902842753046),(1112,14967038156),(1113,27179294726),(1115,140204713058492),(1117,139104395796644),(1118,208915598639163),(1120,1585320400316342304),(1121,15237582629114357489719),(1123,11806488200064071442464),(1124,3320765255821773815812),(1125,1720444882952609847),(1127,99135754491495030974652441),(1128,6004048852978029629298392831410212),(1132,1153060609002537133),(1134,1148557009375428796),(1135,1819489987478298665),(1137,11843278096073809510408),(1138,257511175503540295367743766536),(1139,38387896273750158593155097),(1140,10921224649951181832200),(1141,38387453493361539474243616),(1142,972895730703843460),(1143,257515709381282286892631638024),(1145,89464311009554755215458329),(1146,9445818439365111021713),(1149,123709555384525),(1151,1824027674583752780),(1152,1783495277937418316),(1154,4612194975767178092576),(1157,1148557009375371469),(1161,119860794867909),(1162,12987016787982040137801),(1164,999920078253695163),(1165,2576175538829759688598220207218732),(1166,139653479407679),(1167,62871780490838325389951121),(1169,4686035998008270110773),(1170,1153060607593250989),(1171,1950163646374445088),(1173,8191223667918795579534),(1174,14020097521895774543925),(1176,855787294971756698),(1178,309514329740872988338164072470),(1179,9408924951217289167001),(1180,132506721820724),(1183,1842020078028251140),(1184,62871669742819887916654734),(1185,15200585535083281694728),(1186,89464680079549716725309476),(1187,4612122917624860639254),(1188,123709890928846),(1189,15101321420),(1190,1585335794821365785),(1193,1148557009375166637),(1194,15237906891035434999890),(1195,123709823819929),(1197,9408924968811622957209),(1198,77379554463060768196919446),(1201,140204712665261),(1202,1013420427345838225),(1204,19647332235249081641074710),(1205,96718751479049957876768785),(1206,1135012671898615963),(1208,1441187617906696224),(1209,115457101809195093984813111),(1210,120411020501147),(1211,138554573168781),(1215,1135039063399170237),(1218,1441205211435089980),(1220,120960709206169),(1222,140204713058524),(1224,1013428675763445910),(1228,71939646596767063437787270),(1232,9408771827179080302737),(1234,563017030140936257),(1235,279805884528888644087987830792),(1236,72846082459332233862955144),(1237,1139534415213011097),(1238,139103791587380),(1241,12986944727637813633041),(1244,139104395993308),(1245,12550586515),(1246,9445746396616225054880),(1250,314473646385412920766806753312),(1251,218258762801158),(1254,762589200042668544762002423814),(1255,111225344864155832655675433),(1256,27203967239142594794635270),(1260,1783478785128718412),(1261,100615582687284),(1263,1013428675763691673),(1265,14093884498193834369086),(1267,2231322579062905063612209149960214),(1268,12618144960200965808201),(1269,1787976884513071108),(1270,129756667355188),(1271,141304224686144),(1274,120409275465915),(1275,139104396042404),(1276,89464347903039054343864345),(1277,2576123542324171682469133957726216),(1278,126457260597391),(1280,14093884496543895789647),(1282,17531453724441157293981700),(1283,11806425149670295044137),(1284,15200585531234789654536),(1286,12986944724889437282336),(1287,1819524072808636460),(1289,72846082639509208333557920),(1291,14020088496555651866684),(1293,31133308234798268361678855),(1295,4686035998008270037024),(1297,15052948535947314143303),(1298,1819484489450373164),(1299,27204041057644087159070738),(1300,1736757),(1301,1000345016090395721732169203716),(1302,76171182117819895287709829),(1304,6287700499228342970042139849932804),(1305,14020088496555383365692),(1306,1711436585126035507),(1309,4686035980413466746912),(1311,1819489987813892140),(1312,237713202851774116047855476780),(1313,77380661375799826956157078),(1314,71946229990064425484256049839284043780),(1316,1499262),(1318,2089062),(1319,8302021240249244057760),(1320,10201079841),(1321,1639371844329447468),(1323,16911933493),(1325,1085491219885859020),(1326,77380144799408472895103136),(1328,7674777876553801015432),(1329,1892406),(1333,26297162171439285639913479),(1334,9445746396066469290144),(1335,99136086609449551411879953),(1338,1892478),(1339,123708950913159),(1341,12617973812),(1342,696345),(1343,126451421356105),(1345,689131017068421252),(1350,12987070831176427577376),(1351,16979959860),(1352,72846562295392469364818062),(1353,123709756711108),(1354,124825428261902436262141993),(1360,1441220604597706769),(1362,314473646385417427662821318694),(1364,11806488217657465602103),(1366,12986944728737727979552),(1368,7708226811039982178460666365280301),(1369,636368282696950539571294249095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612746,get4 s2612746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da101c5770211 0x24dc38c8487100e 0x4bc38182030452 0x74063870502a2) (w 0x1c3c38384750eba 0x40207dc0fb0002 0x3ec037847502a2 0x31c38284750eba)) (q (w 0xa440b40fb803a 0x1c3c243870709de 0x27d41bb40298002 0x167c4188517038e) (w 0x1cdc12888a504b2 0x4be0a88717097e 0x167427f84470dc1 0x81c17f83070b36))) (q (q (w 0xf3438b84ad025e 0x1c54387871909de 0x7842cd412f8e0e 0xbec49282590762) (w 0x4bc17e874b05ee 0x3ec06380290df6 0x11d4382801d02a2 0x438c8717097e)) (q (w 0xc5444740298e2a 0x3fc2028407088e 0x1c6424380290072 0x1c3c38b84bf08ea) (w 0x1c5427783cd0002 0x290a014c0fb0e0e 0x4be2dc89630b32 0x740a880c70052)))) (q (q (q (w 0x1c5c25f84750e0a 0x75c1db40298002 0x1c3c38b84bf0d2e 0x22920bbc7070002) (w 0x78611f88f50e6e 0xcd4276818503a1 0xf8453041d18482 0x12fc0f0874b010a)) (q (w 0xc545044085847e 0x101c273833503ae 0x14341d983550e26 0x8fc042803901fe) (w 0x121c0bb847d0df6 0x54413787030e32 0x12b4387870708ea 0x2160008717097e))) (q (q (w 0x178412c83130d41 0x27bc042890b1002 0x1c1407d80c70052 0x438b84bf003a) (w 0x438b84bf004a 0x5fc2c181f48053 0x1cbc0d681af0706 0x196c31f86190c66)) (q (w 0x12142098a6f0cc6 0x13bc06a80d30482 0x2932042c21b00a2 0x214383845f0286) (w 0x1c1c23a826f0e06 0x3fe000870f0e2a 0x1c0bbc10f0879 0x1f9c0b1884509aa))))) (q (q (q (q (w 0x13bc389827105aa 0x15cc0d7c7150e0e 0x4dc043870308be 0x268423f84130266) (w 0x31c16f80ff0df6 0x4387826f02a2 0x288c20a40ff88ea 0x2fc2b385010bbe)) (q (w 0x1cbc394858f0b26 0x117c48a86990d2e 0x34c07f83cd0cc2 0x1c0c38a870701aa) (w 0x4387847504de 0x1a5c513863c81ff 0xc5c4ec809f0cc2 0x271c0818039022e))) (q (q (w 0x1c3421b83f708ae 0x13bc0c6871901fe 0x3ec0638715079a 0x1c0c0a880d501a6) (w 0x11d4382801d04de 0x438787070052 0x75c4a1409f895a 0xf3c028833509da)) (q (w 0x1f9c465873481ff 0x1b7c31f86330e82 0x117c08bc58f0dd6 0x34c38c84870afe) (w 0x11d4137870301aa 0x2820f0c0010e1e 0x164c35c836f14a6 0x1cbc40885cf0bbe)))) (q (q (q (w 0x1f9c35786b502ce 0x13b416a802d070e 0x104c2d987130a3a 0x11fc240848502de) (w 0x16f42a280d501a6 0xb6000870f05be 0x12bc2c085df10e9 0x184434b858f08c6)) (q (w 0x13b40c281d70dbe 0x117c01685730e26 0x1c0c06a80d303c2 0x1c3c383847504de) (w 0x7407d809f0002 0xa600c80290e0a 0xb63f388cb03e9 0x19a404fc0bf13d5))) (q (q (w 0x1f9a050c45d089a 0xf0c43f862b034a 0x7405084ef0746 0x1c1c07d80010e1e) (w 0x18cc3a0802c8143 0x245435186970c7e 0x1c1c24381f70142 0x1c3c00e80d301f6)) (q (w 0x4bc38c402d8002 0x1c1423a8151005a 0x12fc38a801d018e 0x1c3a016c0010e2e) (w 0x2863838715055a 0x1c0c2bb816f8002 0x26840d7402d805a 0x4cc09b86fb010e)))))) (q (q (q (q (q (w 0xcd40a1847f010a 0x1c5438380c70e26 0x5442b980010e1e 0x21622f82df08ea) (w 0x54404284370209 0x1c1423a818d0e32 0xa407d801d018e 0x1c3c38a84ad0e0e)) (q (w 0xd72042c02d0002 0xb404287030aee 0x5442e18048805b 0x121c2bf811708ea) (w 0x1c5c06a80d30e32 0x1c3c23a81510b86 0x11fc07f40498002 0x1bec14287130266))) (q (q (w 0x221411f82370ae6 0x1242de893705be 0x1c1c063847502a2 0x1f3a024c0010e1e) (w 0x1c5a042c33509da 0x117c08bc7050d56 0xb438280490e06 0x11d400e80fb0052)) (q (w 0x1184276887a8287 0x1c84160826702fa 0x50c2c786df0e82 0x1c6424381170afe) (w 0x1c3c38380c708ea 0xb402487030002 0x1c1400e80fb0052 0xb402487030aee)))) (q (q (q (w 0xa407d801d0e0a 0x22b4312401d8032 0x47c1eb845d089a 0x1c543ae81f7003a) (w 0x11d4382826f0e06 0x1c64000870f0e0e 0x73405f8a048053 0x9fc33c82cd0abe)) (q (w 0x1a5c34e873b0e52 0xa43fb402d890e 0x4387801d005a 0x1c6438a84ef079a) (w 0x1c1413787030eba 0x1a5a014c70708ea 0x113425a86250746 0x121c08f83d708ba))) (q (q (w 0x7dc00e8049879a 0x1c1c3ae87190e2a 0x11d4382826f0e06 0x16b207dc0010e1e) (w 0x6ac38e831904b6 0x7d42ed804b111e 0x232c0e686230c42 0x18643a087c90cf2)) (q (w 0x1a5c34d869d0c7e 0xf3424387f70d46 0x35406981f709de 0x1c5401480fb0287) (w 0x1c3c38c8707003a 0x9bc381875d0002 0x3f2014c4750e0a 0x3ee15a86a10e96))))) (q (q (q (q (w 0xb043d081d10e25 0x438788f507c2 0x3fc1db40fd8e32 0x3ec12c80fd0df6) (w 0x121c00e828b13de 0x544383801b0e1a 0x1c643ae826f0e06 0x11d438280010e1e)) (q (w 0xa600e8a570052 0x117422682cf07a5 0xa4c1518049023e 0x12600e83cd090e) (w 0x1c64000870f0e2a 0xcc40cc40fb8e0e 0x11d4026841b0a3a 0x214c389801b0e1a))) (q (q (w 0x1c3c24387070e2a 0x39a00dc7290002 0xa434b801b018e 0x12b438288530e26) (w 0x1c5407d87f708ea 0x438787190e0e 0x6c08487168037 0xa9c00e401b8e0e)) (q (w 0x6e00d834b0e2e 0xb4a026c1b10e29 0x1c5c4f7830b11b2 0x28415387050452) (w 0x74145801b0e06 0x1c3a00dc0290002 0x1c1c38c80010092 0x1fdc0a1802c8093)))) (q (q (q (w 0x4387801d0092 0x6c38c84ef079a 0x295a00dc7150e0e 0x11d40a8801b0b86) (w 0x6e014801d0e0a 0xa600d816f0e05 0x1c0c01482a7022d 0x6e00e84750036)) (q (w 0x15cc09780c707c9 0x425f847502a2 0x1c5c23a875d0053 0xb6383801b0e0a) (w 0x11d401680290151 0x6c38287170e0e 0x1d9c25f88211002 0xa2c38280010e2e))) (q (q (w 0xa9c00d85a3003a 0x1c5c25f8025003a 0x6e00e82a70002 0x760a287750315) (w 0xf1c05f85850fa5 0x62c00e8341033a 0xb2424381450532 0x1c1c28980d501a6)) (q (w 0x438c801b0e1e 0x438b84bf004a 0x121c00d82c91246 0x76000870f0e32) (w 0x74381804d0e31 0xa6000870f0e0e 0xb624382dd1309 0x1b437d814f06d1))))))) (q (q (q (q (q (q (w 0x121c14b80498d2e 0x7a026c7070e32 0xd1c26781c71376 0x21ec273850d02e6) (w 0x99c0c8819702fa 0xb0402480e30476 0x38c2bd8713009a 0x6c0a28a1f0e2e)) (q (w 0x1c3c3838719090e 0x1c0c11d80290002 0x21200fc475003a 0x1aa2014c051079e) (w 0x1e1c2ee816711be 0x61c2b783fb01ae 0x1ca443d81250e36 0x74243847501e6))) (q (q (w 0xb416284ed028a 0x1c3c383801f0532 0x12638c801b0002 0x23043b08a0d06dd) (w 0x51432286970106 0x1b60bb8408809b 0x1c64026804908c1 0x1c3c383801d0e06)) (q (w 0x7600d801f0002 0xa200fc05f1505 0x6400e4029829a 0x71c48c8376803b) (w 0x237414183e90a72 0x1262da83131216 0x26cc29c89270d45 0x16d4024844704b2)))) (q (q (q (w 0x25c01f85d4809b 0x1b6c460812313b2 0x192c32685f10ee2 0x87417a80b1017e) (w 0x1c3c00e804d0e2a 0x6c14c81450002 0xfe38383cf08fe 0x1a7c4d98213001d)) (q (w 0x51401f871708be 0xf3c00d87030532 0x804171400f8e0e 0x53c043808f026e) (w 0x44403081c6807f 0x1024194837707e6 0x66c09b81330112 0xca41f9405f829e))) (q (q (w 0x1ec0b883b10042 0x17a041c20100c2 0x20c171819b04b2 0x1bec0068069029e) (w 0x12b400e847f001e 0x1c1c00d80c30e1a 0x964036405f88ea 0x1b60a7819b0266)) (q (w 0x23044ec80bf0ba9 0xbc406a864d0ee2 0x29c03682c112d2 0x7401f805f000e) (w 0x90414c8145095a 0x1bec23a800d08fe 0x1c0c061870d001e 0x438787070036))))) (q (q (q (q (w 0xfe4a08952801b 0x96442183e10116 0x8d42da890b0092 0x53c23f801d001a) (w 0x30c386800f0df6 0xf3405e400d88ea 0x9f202fc45f028a 0x13fc3fd406d80fa)) (q (w 0x1ec0b883bf03c6 0x4440e3406180c2 0x4dc09983770112 0x247a03dc14f0336) (w 0x1d54093407d87c2 0x26c1df8079096e 0x20e085812b0cae 0x1ec04181351261))) (q (q (w 0x53c036806105c6 0x8d438b845f00d2 0x49c30382f080c3 0x4c403c82c10216) (w 0x1b60438059026e 0x71c1bb807f04f9 0x4cc044810d021e 0x1a40a7819b026e)) (q (w 0x191c31689cc80f3 0x25a417881c901aa 0x29c03c82c105c6 0x1843a2806d000e) (w 0x117c02f8715046a 0x53c00687170386 0x11d423f800f0df6 0xa640a2801d05d6)))) (q (q (q (w 0x1c0c061870d0482 0x438787070036 0x20fc05f85da801b 0x193c39485bf0abe) (w 0xf3425a86a30d2e 0x14e2007c299028a 0x111c12c87ff0582 0x16d448585e10092)) (q (w 0x72c31989cc80bf 0x1fcc35180d301aa 0x117c43e89350ee6 0x3c38a805f0e2e) (w 0xa640a2801d001a 0x1c0c061870d0482 0x438787070036 0x5944a281ee801b))) (q (q (w 0x230430e850b0d7a 0x1f6c33c8771139e 0x193434f833b0e56 0x13bc32286490c96) (w 0x5141e686dd0432 0x8e401f400f8532 0x53c42183e10116 0x13402486fb04b2)) (q (w 0xfe38685b51216 0x1c3c38383af0039 0x2762024c2410002 0x43c1bb8379013e) (w 0x66c0998101003e 0x53c000870f08fe 0x281200fc0c708ea 0x1ea40e4858302ce)))))) (q (q (q (q (q (w 0xb0417187bd0eee 0x1bec02480d3003e 0xfc38b845f10aa 0x1204242800f0e2a) (w 0x742d1847508fe 0x30c1208299028a 0x438787070e06 0x6c175800d0346)) (q (w 0xb1c0b38a44801f 0x1fcc2c186a301a6 0x269443e89350ffe 0x1c5402f871708be) (w 0x1c34006800f0ce6 0x1c1c00e87030186 0xa640a280010e1e 0x3600e85770036))) (q (q (w 0x51422f80cb0edd 0x36012800c801f 0x1e4c51f85830f79 0x1d64168401b8c4a) (w 0x28a200ec29b05ea 0x57c0a3400d801a 0x1d7438880650862 0x28a423a800d0e0a)) (q (w 0x24c1ef83f4803f 0x9623884c9137a 0x1bec3c083df0d11 0x1c5c51d8141023a) (w 0x10c40a98a6d004a 0xfe23a800d0e22 0x1c3401f84cb0b95 0x4175870f0186)))) (q (q (q (w 0x6401fc719001a 0x7200cc703003e 0x50410e8905017e 0x1c5c37d839b003b) (w 0x941ef8377088e 0x29b41c484c30f46 0x10c425081530e2a 0x438780c30e1a)) (q (w 0x9623a800d0e22 0x11d400689570e21 0x40c3d887448093 0x1a400e86fa809b) (w 0x111c4a4839b009a 0x10c40a987150092 0x11d438780c30e1a 0x7c01285b70e2e))) (q (q (w 0x1c4400c87030002 0x28a423a8433001a 0x13244de89128033 0x10c4123401d94da) (w 0x29b452d402582a6 0x10c42dd895b14ba 0x2524260404982a6 0x26a4012812d0116)) (q (w 0x1bec1f8823500d2 0x12438c8a3b0282 0x1c0c0a986cb0e2e 0x10c400c801f05d6) (w 0x28a423a800d0e22 0x10c411d89de8033 0x11d400c800d0e22 0x2acc05540199452))))) (q (q (q (q (w 0x7421e894b149e 0xdda00fc949064e 0x40c09989750602 0x1d40018286804b) (w 0x29b426383df005e 0x57c081802505fa 0xe155894b0862 0x29dc4a4801f0815)) (q (w 0x30c38684310006 0x34388847502be 0x10c408240038032 0x34388847502be) (w 0x1c12001c0031452 0xe3818003007e 0xc00c85410345 0x11d400687110862))) (q (q (w 0x1c4421885408007 0x264200fc475001a 0x11d400687110862 0xcd404040038006) (w 0xe0018a28804b 0x18cc3f380b10821 0x163c37586df0c7e 0x1c3c1538851088e)) (q (w 0x242bf80190002 0x11d400687110862 0x3438880cf0e2e 0x11d438187451452) (w 0x1c6400f8a28805f 0x7e0018715005e 0x7c382803f0e05 0x54c4548744805f)))) (q (q (q (w 0x6400f81a30006 0x11d400687110862 0x1b3c37580f4807f 0x6f40dd8a450d16) (w 0x29ac05a85db03f6 0xfdc16c80c50536 0xbc2d1803f0e1a 0x31c00f87050432)) (q (w 0x1c3c38a84ef0006 0x4383800d0032 0x262001c7030482 0x7e2e38a131296) (w 0x34388843102be 0x54c23a402f88ea 0x41401fc00d0e22 0x10c400c802f0346))) (q (q (w 0x13623a800d0e22 0x18dc38b872f1259 0x1c1401f880f0b56 0x343888475005e) (w 0x1c0c02680c70482 0x124388402f8006 0xbc38c8475001a 0x27a44e840038006)) (q (w 0xfdc197843f07fe 0x13b4012402f866a 0xe0018a28804b 0xc137815f0209) (w 0x13623a800d0e22 0x41c02688a701b9 0x10c4001815f04de 0x13623a800d0e22)))))))) (q (q (q (q (q (q (q (w 0x400684cb0e1d 0x172c00e840280bf 0x34388843100be 0x1c34026803f08ea) (w 0xb04327829e803b 0x172c3fc895d0dd6 0x111c4a484710e2e 0x1c442188003003a)) (q (w 0x6410c8475001a 0x1343828299007e 0x38c38a870d0e32 0xc2bb800308ea) (w 0x10c4514401d8186 0x136006871108ea 0x74061870d003e 0x11d40068711007e))) (q (q (w 0x114c23380b2803f 0x1f6c16587f90852 0x191c32487410e5e 0x504550880b0c8a) (w 0x15fc00f8705042e 0x1c342d58717054e 0x3438884750186 0xfc276801d0a8a)) (q (w 0x6402887190e26 0xc0a00cc6fb0e0e 0x641f8804d0556 0x7e0068711003a) (w 0x1d041de851d1155 0x22c36f834f0582 0x1fe453b849f03fe 0x38c00f84471292)))) (q (q (q (w 0x1c342d58717054e 0x1c6401f80010186 0xc00e801907e2 0x623a800d0e22) (w 0x6000857b0005 0x103c00085770005 0x224c4f1400188ea 0x1f32001c51f0e82)) (q (w 0x1922006c45b078e 0x12241e04019837e 0x7e240844a803b 0xd6a01fc839108d) (w 0x1363ea86690d1e 0xd1a02fc18f06ed 0x2ab43124061845a 0x196460876111fe))) (q (q (w 0x28cc1ac406d828a 0x39203ac3c708b6 0x70417440798252 0x1fe000836280f7) (w 0xaec4fd804501b1 0x1774446855d040e 0x614145838d04aa 0x11600082c909da)) (q (w 0x2aa42b68a950c89 0x71c0f280450f76 0xd3400380a70dc6 0x51447680e10662) (w 0x1c1c2768185081a 0xed454787050e26 0x15d438c808d0e06 0x10cc00280f30a1a))))) (q (q (q (q (w 0x9642bc807f0732 0x421382d71312 0x8641648180808b 0x51438180450e2a) (w 0x26ac38880050e0a 0x1fc219870709da 0x15d438c85790e26 0x421382d7011a)) (q (w 0x962022c7170afa 0x22dc4c687d90fe2 0x193c46340818b6a 0xa7414786a30d82) (w 0x1ffc47584b10736 0x20e0a2844704b2 0x1914288856712a9 0x2aa437683410a6e))) (q (q (w 0xb24243828b0fb2 0x20c2cf8001028a 0x1514243871309e2 0x1c1c2f282c90a1a) (w 0x6e2041c07f0866 0x21ec08086110072 0xb04133817d029e 0x276c06e826d005a)) (q (w 0x1c4c01486fb09da 0xa600084870af6 0x20c38182750516 0x403f84330e0e) (w 0x24740a28798805b 0x8641e688530e26 0x1fc21987070e2a 0xb601684870b46)))) (q (q (q (w 0x401680810e31 0xa7414786388103 0x20e0a2833b1056 0x4dc042c9ed0e89) (w 0xadc3ec82e30112 0x1c1c113847f0b3e 0x40a2814f0866 0x25c41b28944811f)) (q (w 0x1a8c327861905e6 0x13fc0478447096e 0x148c37d81450106 0x1e3c02580510a42) (w 0x13bc19a8185004a 0x1c1c03f83cd0432 0x1c0c04087150866 0x401687190aee))) (q (q (w 0x1c3c0168719149a 0xb43438710805b 0x1438b80450e0a 0x8c426a402d8002) (w 0x11600081750646 0x1c52040c02d0df9 0x186000817500c2 0x2322041c00104a9)) (q (w 0x15ac05b845d019a 0x120c041828b0e3e 0x15e4389851f00e2 0x52c1e585a30a8a) (w 0x1c0c0ba83cd0592 0x20403087050afa 0x402287070e2e 0x8cc12740618502)))))) (q (q (q (q (q (w 0x1c5c03082b300e3 0x1c42030c00102ea 0x18638b80610db2 0x322047c00114f5) (w 0x23c1458aa90f7e 0x614164826b0e5a 0x52c029802d04ae 0x15d438c80810e0a)) (q (w 0x1c1c2bc871309da 0x1b5c00080610046 0x15e415e87128127 0x1c0c38a87190592) (w 0x15f41b8857514a2 0x1c1c38280930e22 0x18438b802d0046 0x932040c0010102))) (q (q (w 0x1d0401a40938002 0xd647986111166 0xce401a816304a9 0x10740c2821109c6) (w 0xf34048851f0566 0x1c54389805309de 0x1c1c06787110126 0x20401686fd0046)) (q (w 0x1c0c000871700c2 0xd614085790afa 0x186381823d06a5 0x1e42040c00109b6) (w 0x8bc381871507c6 0x204389857b13ee 0x8c38384870296 0x2282040c00102ea)))) (q (q (q (w 0x55c41387d901d6 0x11fc381823d02b6 0x19741d480550df6 0x8c383871314fe) (w 0x423889b90e2a 0x40ba825480ab 0x147402c89988123 0x15ac0ca82250562)) (q (w 0xe44048828b0fb2 0x1c0c17c81750046 0x55c11789ad0af6 0xb2441986fb0002) (w 0x26e438a857b0e06 0x4011870708e2 0x15ec38180d114a2 0x1bf4040871100aa))) (q (q (w 0x1c5c01a870f005a 0xd54157820c80ab 0x143411685b5116e 0x1f2c23940598002) (w 0x101c22383150d7e 0x8c38383cd080a 0x293402c87150002 0x1bf401184ad0872)) (q (w 0x1c5c01a870f005a 0x438280550e32 0xfc322882480b3 0x1c4c53f8335067a) (w 0x794381857301a2 0x1f642bb87150d1a 0x1e142db898d072e 0x1c6402c871108e2))))) (q (q (q (q (w 0x1bf4011870700aa 0x1c5c01a870f005a 0xd0202ac0010e0a 0x187c2e98a0f0b0e) (w 0x193c4b888c71166 0x114402185910d46 0x2932021c14b090e 0x15dc3818059905a)) (q (w 0x1c1c02180818e32 0xb437e80010046 0x15438280350e1e 0x10c18787108087) (w 0x74c36e40918e2e 0x1924363854d06ce 0xea40df851f0916 0x8642bd80570e26))) (q (q (w 0x427780530786 0x60c2e98848812f 0xb24105863514a2 0xff404b870301a2) (w 0x1c1c02980350e1e 0x86401686fd0046 0x1c1402a80910e2a 0x6fc38940978002)) (q (w 0x294436e85730c92 0x25c38c87850516 0x24438a821909de 0x1c1402a80430e22) (w 0x1bf4011870707fa 0x1c5c01a870f005a 0x5d403840438002 0x298a02ac0010566)))) (q (q (q (w 0x214c29e871301a2 0x204038c3cd090e 0x1540498715027e 0x1c3c02180cf0e22) (w 0x1bf438b80230e0e 0xb60008035005a 0x6840db81610325 0x171c1b9877f0366)) (q (w 0x5d42bc822d0452 0x4119807f008a 0x10e03f86fc806b 0x212a022c0050df9) (w 0x117c02ac2a1028a 0x199a048c02d0103 0x24438240938a3e 0x50403d86fa812f))) (q (q (w 0x1c54150884b0272 0x13b4049851513fa 0x23438982050842 0x15e4383871102aa) (w 0x26241cc82d7088e 0x15fc2d18257084e 0x10c387802d0866 0x21f203dc705012e)) (q (w 0x121c4b986f50ee2 0x28a04bc705005a 0x111c548884b0116 0x252c53b84c1069e) (w 0x199c28e82a102a6 0x10c4206857f0e26 0x266102837707ba 0xbb441481630fbd))))))) (q (q (q (q (q (q (w 0x26e1508141042e 0x70417485550109 0x26c37d808b00fa 0x252c26384c1088e) (w 0x95c04c838b02a6 0x1c1c164802d0b46 0x8141bb83dd0866 0x25c388843111f6)) (q (w 0x50442540998002 0xb9204dc02d0542 0x22c03e8555010a 0x1304223809b0df6) (w 0xe2c0a9894b098e 0xf7404c84ed0e26 0x8141bb85a304ae 0x25c388843111f6))) (q (q (w 0x1f600084330e0e 0x111c1ef809b0df5 0x54c4a589bd098e 0x168c2c4807d0b96) (w 0x23ec1028377005a 0x1c1404b87110862 0x1ee37e804300f6 0x17e24f849700bd)) (q (w 0x116000804500f5 0x8bc1f5838f09a9 0x40ba802d0b12 0x1f61968a2c80f7) (w 0x21602882170049 0x191404bc72b04b9 0x1f8a04cc185130a 0x14bc2b286bd10ee)))) (q (q (q (w 0x13b435688930fba 0x1e4a04dc3350832 0x1b7c32c897100ea 0xb1c161809b0c8a) (w 0x3c20c84850132 0xcd4150814508be 0x1514002870509da 0x43bf400f8002)) (q (w 0xb40078a4c80eb 0x10cc38887190e0e 0x8641e6869e801f 0xb4388800f0e2a) (w 0x1438284330e0e 0x144471400f8002 0x27e10c84ef043e 0x1d1407c817b00f9))) (q (q (w 0x1e8c1de85b103fe 0x1bec1ef80db0116 0x614138834f013e 0x1c1c016858909b2) (w 0x10c400287050866 0x29dc02487151296 0x410282ab06ee 0x9c206800f149a)) (q (w 0x3e022807f0e32 0x98c12f817f1449 0x3e00786fc804f 0x1161b780b70bbd) (w 0x1c42024c00104a5 0x24ac039407d8122 0xcc0fe80ed1162 0x1dfc0db81c505b6))))) (q (q (q (q (w 0x8cc11481a10366 0x3cc12b807d0e0a 0x8b41468023001e 0xce000857902ea) (w 0xe402782350369 0xcc140404f8002 0x120c48d40338e2a 0x271450089e30a96)) (q (w 0xaa4140857f0a3e 0x1a7439787410cf2 0x117c4a686990d2e 0x15e453f8713027e) (w 0xb43888033079a 0x40118707001e 0x13fc1c085928067 0x1cbc256802d09a2))) (q (q (w 0xbc41a085290c8e 0x8b42bf82c911ce 0x3c0798a5102ea 0x95c01a87050542) (w 0x15e43898033005a 0xa04000870f0e2a 0x147c0a440338e1e 0xa84007857f11ce)) (q (w 0xcc3878281005a 0xd611980488067 0x3b418240498002 0x12b416087570936) (w 0xcc024870480e7 0x1e4a019c00102ea 0x13c07b800d0c06 0xa443e0817d0312)))) (q (q (q (w 0x3440a588ad128e 0x164a024c707066a 0x193c397803b039e 0x253434f86a30d32) (w 0x3dc0058357015e 0x117c068814b0522 0xfe42c9400b8542 0x1814301872f0d46)) (q (w 0xa84024800b0bfa 0x1c542b9871308be 0x22b44a3873d0e32 0xcc068814b005a) (w 0x1c440118707001e 0x2a3432a400b8002 0x11fc01f86590d2e 0x29fc389833510ae))) (q (q (w 0x15142e68573079a 0x1cf40a587190016 0xb42c483fd05d6 0x8c01980d10e0e) (w 0x2e0008711001e 0x1c1400081750069 0x211c3dc400b8016 0x44449c81c68077)) (q (w 0xc4c4a48377092a 0x1c642dd868d00b6 0xfe00082c10592 0x294406882a10075) (w 0xb4383833501e6 0xfc00780230066 0x2c1168175051a 0xa84089403b8002)))))) (q (q (q (q (q (w 0xfac27f8a5101a2 0xa3401f803b0e26 0x5d4079802d045a 0x4005800f0066) (w 0x140c09181d48017 0x18840b582150552 0x1cbc05b88b30c1a 0x1f040c482a10ebe)) (q (w 0x29fc389833d066a 0xa4438a80230e0e 0xcc068802d0016 0x952019c001001e) (w 0x2c0ba803300f6 0x3c0798a510002 0x2c01a87048017 0xa02005c00102ea))) (q (q (w 0x20ea019c45f00aa 0x185c3b88a8d1202 0x4fc05b80c90daa 0xd600084ed030a) (w 0x72c1e786290441 0x23cc0d684b700ca 0x1d042e886a30172 0x17ec30086050d5a)) (q (w 0x13b40c2813f00a6 0xec01a80f68077 0xa0422f813f00a6 0x1c1c007802d0066) (w 0xd6000800b0046 0x4445986191455 0x269c36986a30672 0x13b401a83cd1006)))) (q (q (q (w 0x2c3838053030a 0x117c007813f0046 0x1c3c0a48001005a 0x10ec0fc88088023) (w 0x239412183a508ce 0x1eec333884b0dda 0x614150813d0592 0x2a9438a40358afe)) (q (w 0xd4382807302b2 0x136421180530afe 0xa0438384ed030a 0x8c005800f005a) (w 0x4438884230f62 0x1c3c0a480010e1e 0x17ec28e88c28023 0xb2406880f70f3e))) (q (q (w 0x12e201ac57f027a 0xda01dc13f08be 0x44400381c7046e 0x25241bb8445021e) (w 0x1d2c02f84f100ea 0x144201bc0010716 0x43413080070692 0xbfc11b8a350512)) (q (w 0x15642b0844709fe 0xdc1ee8535098a 0x1d5c2e3807501a2 0xec388805f0d66) (w 0xd4382838b0e96 0x44416871309e2 0x2c011870700a6 0x17f4397802d001e))))) (q (q (q (q (w 0xde00085fb0e56 0x1bec1f8881f11e9 0x171c0688037101a 0xe2c3a5803b0e22) (w 0x1c4c27880350e0a 0x1c1c0298011105a 0xb4007800b0046 0xec38882ab0002)) (q (w 0x2c416871309e2 0x3c00880230e0e 0x1c4c53a8001005a 0x2c0078011105a) (w 0xd600080230e0e 0x9a01bc13f00e1 0x1852013c6251482 0x724108851b0bd2))) (q (q (w 0x1ca41ec809d004e 0x23bc2fd83c90e56 0x14c1e180d101ee 0x9e3eb831509de) (w 0x14041e4838500b9 0xeb404e87d28077 0xd7a01fc72b0e52 0x19642c989f90a8e)) (q (w 0xec01f86df0c22 0x2dc08c811d0236 0x14c1e180d1015e 0x25fc12a403b89de) (w 0x9c01d816309a2 0x1c4c2c487d7062a 0xdc38882ab105a 0x4401a8715005a)))) (q (q (q (w 0x3c00580230e0e 0x133412a40278002 0x1c141df881f004e 0x1e9437d80d1106e) (w 0x174432f84ef0cf2 0xdc38882ab0c02 0x4401a8715005a 0x3c00580230e0e)) (q (w 0x81c00a40278002 0x9540b181790c2a 0x9c54983770116 0x1c1447783bf103e) (w 0x1c4415588370eae 0x19e43d286fb006e 0xd438a84ef005a 0x3dc30085d10cbe))) (q (q (w 0x44068800b00a6 0x40118707001e 0x16a448d854a802b 0x154c19883bd0a3a) (w 0x1d042bf84ef0f1a 0x3dc30086790bf6 0x2dc3ea402780a6 0xddc04580270792)) (q (w 0x5418a8a9307be 0x19e404e87a50df6 0x180439485d10cbe 0x3441fe80f70bf6) (w 0xaac4a584ef0786 0xb401b871100a6 0x1c1c00880350e2a 0x4007800b0046))))))))) (q (q (q (q (q (q (q (w 0x1b341d6827a802b 0x20443e4863f0e52 0xf0c331865b0cb2 0x152a013c4ef00a6) (w 0xc7c28085930d8a 0x47408d85cf0ca6 0xef428e80af016e 0x2a4c1ef83770116)) (q (w 0x233c18a8331066e 0x252c27783fd0a76 0xe7201dc13b0df6 0x474026809d0d0a) (w 0xf2405780b7022a 0xaac00a80270076 0x1c4427783c307fa 0xd438a8053006e))) (q (q (w 0x1c1c068800b005a 0x400780230022 0x1c1c02c800a802b 0x1c6400780230022) (w 0x218a005c001002a 0x9a4359400f8432 0xa438340118002 0x1c6413683530046)) (q (w 0x15f438782750516 0x1c0c00287050aee 0x277a00ac0010016 0x9b400a87110862) (w 0x437e800b0e06 0x40058060802b 0x2c15c8702804f 0x1cbc40e85928053)))) (q (q (q (w 0x117c02085fd0c06 0x106433485450542 0xb40f68335001a 0x14c2bd871309da) (w 0x1c1c0148015004e 0x2c38180570046 0x24fc3c640358002 0x1c5410c83cd0b5e)) (q (w 0x7b4006836f006a 0x13b4029802d0832 0xa419a8015004e 0x15ec38980230e0e) (w 0x4005870300ae 0xde0888376806b 0x13b410b80191541 0x4cc0ff80368033))) (q (q (w 0x285a01bc94b02ae 0x122c1ea872f08ce 0x1c943c685fd091a 0xdc0e3403b81ee) (w 0x213c03b403785c2 0x21c04580a51292 0x8e412a894103ba 0xaac0e0803702f2)) (q (w 0x3cc00587030046 0x40ab83f1002a 0x6437d803b018e 0x14c01683fd0542) (w 0xcd400a802709da 0x1c4c01187070052 0x2c38180570af6 0x42a280350e22))))) (q (q (q (q (w 0x6600587031492 0x8640df8649001d 0xb41fe80190e2a 0x1c4c383802709da) (w 0xa400587030af6 0x3e00080150046 0x3450d80af0089 0x4fc243801d0832)) (q (w 0x15fc19a84ed00a6 0x4c4748062801b 0x233c075837b0faa 0x122c308865909ba) (w 0x1c541d483c302d2 0xff400687110022 0x9c2768053005a 0x1c1c0148335002a))) (q (q (w 0x209c2bd87130046 0x1c0c007870504d2 0x1c0c52480010016 0xcc43ee400b8016) (w 0x3e19a8768801b 0x12c0d5801306b5 0x1c62008c6590c22 0x4e38b87030102)) (q (w 0x560a2806d110d 0xe9c19f839f0159 0x1ac1f7832106d6 0x6627b842d0a1a) (w 0x91401e80470be9 0x1cac3ed87b7034e 0x85c32286490576 0x6400ec6fb12d6)))) (q (q (q (w 0x5ec125808d028a 0x1c4c0c288bb02c6 0x438c82c90af2 0x91419c876a8033) (w 0x1eec04c86470ade 0xf6c041828b1552 0xb2422c81450892 0x13b40c2800b0e1a)) (q (w 0xf1c32040238e0e 0x141c34c8121062e 0x54463828f0c4a 0x1164554888712e2) (w 0x5616481450892 0x1dc40d4806d06d9 0x1924326872b0fb6 0x5141ed80150c8a))) (q (q (w 0x614276802302c6 0x642bc87070e26 0x1c3438187190592 0x10c00580130b12) (w 0x184c4d940138a8a 0x17b200cc051042e 0x1ef417886450ad2 0x4a013c1450542)) (q (w 0x53c00e40138aea 0x1c4c0f381850272 0x15e40b1817b0592 0x1c5c2ba88bb0e32) (w 0x1c5a00ec0010066 0x2342014c7030066 0x234324814f0fb6 0x58c0bd80150df6)))))) (q (q (q (q (q (w 0x13b401183db0032 0x16243838545030a 0x11642ba87190592 0x40a2800b0e1a) (w 0x1c0c00e80290292 0x1bf438780430026 0x5627580928027 0x540c284eb0d6d)) (q (w 0x562bc87130a3e 0x1c0c02182810e2a 0x1c12009c0130e1e 0x4c00cc6fd000a) (w 0x115c13b40138002 0x83c18e401d85b2 0x115c43e87730d32 0x1fd2011c2a1028a))) (q (q (w 0x115c1fb83ff0182 0x1ba40f4402985b2 0xa433f867d0c9e 0xa8400f8457096e) (w 0xc72014c14505b2 0x1a8c34c864f12e2 0xa8401184850052 0x1c341a882d9028a)) (q (w 0x3a2011c5450016 0x12144e8809b0cee 0x3c0f980d501a6 0x13b416c801f08ae) (w 0x9c16385730e26 0x8c38381450542 0xb642a28043091e 0x1c34381801d0e32)))) (q (q (q (w 0x6a00ec0130016 0x1a7c48282c7078a 0x6a011c145004e 0x7c1e2802302fe) (w 0xa8434f89050456 0x1c5403f8219028a 0x1bf416c8457003a 0x4c005870d0e06)) (q (w 0x1c32009c0010032 0x66079800b01de 0x2c38640138026 0x76000816c8037) (w 0x76200fc00102f5 0x441340238002 0xa600089da804f 0x9b2016c00103bd))) (q (q (w 0x40ba40338002 0x160008004806b 0x15a01bc0010ef9 0x4139403b8002) (w 0xfe0008392807b 0x1e2000c0010729 0x1c3c38885c10856 0x1c5c009801b05b2)) (q (w 0x1c42020c7150dfa 0x1ebc37d40458026 0xbbc42582170272 0x1c1438c84650542) (w 0x142ba834501be 0x1ab4006879c808f 0x1ecc3fc856d0dbe 0x1c140c284650542))))) (q (q (q (q (w 0x11c38384ed000a 0x259437d400d8502 0x19bc3a282ef042e 0x994069802e808f) (w 0x13b40f88465001e 0x61416480470e0e 0x1c62017c70f07ee 0x21437d404781e2)) (q (w 0x12843d1815d077e 0x12638387190b76 0xa52025c185012d 0x1aec10788df0a12) (w 0x25b41718132809b 0x58c00e80830392 0x1b7c308804d0352 0xc5c2ed860d0096))) (q (q (w 0x162419783ff0182 0xcd41fb8005030a 0x34c06a80c708ca 0x13b400784a102a6) (w 0x58c1428082803b 0x237c0e481a9038e 0x184400885db147e 0xb0416183750266)) (q (w 0x54c2508313003a 0x3c06380d501a6 0x1c6427683350b76 0xbc02380490ea2) (w 0x3438781850026 0x6c0208043008a 0x1c5437e80050e0a 0xb640a4870e801b)))) (q (q (q (w 0xf418a82be8023 0x762b9871907ee 0x7ac35e86510da1 0x1c84455848d0a5a) (w 0x82410786df0e82 0x119415082ef0ff2 0x1c3c1fb82c9003a 0x1c6400d80110292)) (q (w 0x1c1400687130ae6 0xfa006c6fd000a 0x3438a4011806e 0x765288342801b) (w 0x72006c0190019 0x34381401d81e6 0xbe36f8094801b 0x2ac201ec0190085))) (q (q (w 0x3201fc44f0bf2 0x1c1200ac03d002a 0x29f4020c6fd000a 0x2c00a80438e1a) (w 0x10e0058042802b 0x1bf401b806f06f9 0x6c05d80450e0e 0x11e10c82ee808b)) (q (w 0x2c022801b002e 0x5e0218015001a 0x1c4c164866b005d 0x14008857f0e0a) (w 0x12fc38686fd0e2e 0x342a2800b0e1e 0x1c5a008c017002a 0x7638684bf003a))))))) (q (q (q (q (w 0x1b0c2fc803f0b15 0xc0c482cd0dbe 0xcd443c89e70916 0x29fc28f82e70752) (w 0x7438280010e26 0x34438b83f70afe 0x4438784bf0e1a 0x5400685450016)) (q (w 0x11c3824001802e 0x1c3437e8717000a 0x400a800b097e 0x600581db001a) (w 0x164a001c70f0502 0x191c39785e3112a 0x9c3a2401188ca 0x87c37d80690202))) (q (q (w 0x1c1415081530022 0xd40068005006e 0x1c34001871105b2 0x1c34077800b0026) (w 0x25dc26b40118016 0x87a00ac3250042 0x40c37d803911c6 0x14382821912ca)) (q (w 0x5e16c874502a6 0x5c00f80670029 0x1514015818509d6 0x1c643a98a4d0e0e) (w 0x1c4437e80030e1a 0x3400580130002 0xf4401240158022 0x15a4518401780a2)))) (q (q (q (w 0x25445e82a90636 0x1cac39785e30bee 0x119450386450c8e 0x71a00ec2d90542) (w 0x146a010c10d005a 0x134430f832b0392 0x2400f89eb09aa 0x1a004c00d0a8a)) (q (w 0x21c04480090042 0x31c37d8133026e 0x1364007801704e2 0x13bc1a882190056) (w 0xb040a987190942 0x5400e82c3058e 0x34008870d0a8a 0x1bf400280030e0a))) (q (q (w 0x2c00980010e22 0x640008719149a 0xe2be80018e06 0x1c3a002c28b011d) (w 0x1440240038006 0xb642bf848708ae 0x99c430819e800b 0x8c08082e10062)) (q (w 0x1c4406e8153011e 0xbac01e857b000a 0xcc014802b0076 0x6c37e8a490002) (w 0x6c53e80030002 0x2c38680bb0082 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h44 h58 h59 h64 h78 h79 h114 h123 h124 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612746 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),Z2154,Z3436⟩,⟨(R (R Z294 u69 69) u78 78),Z1470,Z2383,Z3716⟩,⟨(R Z612 u74 74),Z1646,Z2767,(R (R Z4047 u60 60) u124 124)⟩,⟨Z943,(R u37 Z1911 37),(R u57 Z3111 57),Z943⟩⟩,⟨⟨(R Z87 u74 74),Z1206,(R Z2218 u105 105),Z3524⟩,⟨Z403,(R u14 Z1516 14),(R u79 Z2418 79),Z3763⟩,⟨(R u14 (R u10 Z688 10) 14),(R u114 Z1750 114),Z2812,(R u14 (R u10 Z688 10) 14)⟩,⟨(R Z988 u81 81),(R u37 Z1970 37),(R Z3210 u122 122),(R Z988 u81 81)⟩⟩,⟨⟨Z149,(R u57 Z1239 57),(R u101 Z2311 101),Z3591⟩,⟨(R u14 (R u10 Z477 10) 14),Z1553,Z2483,Z3825⟩,⟨(R u14 Z791 14),Z1797,(R Z2855 u117 117),(R u14 Z791 14)⟩,⟨(R u85 Z1060 85),Z2016,Z3304,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,(R (R Z1365 u28 28) u59 59),Z2346,Z3658⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),(R Z2618 u59 59),Z3874⟩,⟨Z823,Z1850,Z2910,Z823⟩,⟨(R u85 Z1112 85),Z2047,Z3328,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1187,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3488⟩,⟨(R u79 Z334 79),(R (R Z1496 u89 89) u125 125),Z2390,Z3722⟩,⟨(R Z617 u74 74),Z1653,(R (R Z2776 u50 50) u53 53),Z4115⟩,⟨Z954,(R u101 Z1933 101),Z3158,Z954⟩⟩,⟨⟨(R u1 Z102 1),Z1216,Z2254,Z3550⟩,⟨(R u10 (R u1 Z408 1) 10),(R u14 Z1520 14),(R u79 Z2428 79),Z3773⟩,⟨(R u79 Z751 79),Z1756,Z2823,(R u79 Z751 79)⟩,⟨(R Z1011 u28 28),Z1983,(R (R Z3233 u59 59) u64 64),(R Z1011 u28 28)⟩⟩,⟨⟨Z155,(R (R Z1310 u28 28) u58 58),Z2330,Z3616⟩,⟨Z515,Z1560,Z2487,Z3829⟩,⟨Z795,Z1810,Z2878,Z795⟩,⟨Z1076,Z2023,(R Z3311 u124 124),Z1076⟩⟩,⟨⟨Z184,Z1421,Z2356,Z3665⟩,⟨Z547,Z1601,Z2653,Z3878⟩,⟨(R (R Z906 u17 17) u50 50),Z1867,(R u57 Z2925 57),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1131 21),Z2052,Z3337,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1195,Z2183,Z3508⟩,⟨(R u79 Z346 79),Z1504,(R Z2406 u15 15),Z3739⟩,⟨(R u79 Z660 79),Z1657,(R u114 Z2792 114),(R (R Z4138 u60 60) u124 124)⟩,⟨Z967,(R u101 Z1938 101),(R Z3183 u58 58),Z967⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2262,Z3568⟩,⟨(R u14 (R u10 Z465 10) 14),Z1537,(R (R Z2458 u44 44) u64 64),Z3787⟩,⟨(R u79 Z772 79),Z1765,(R Z2832 u53 53),(R u79 Z772 79)⟩,⟨Z1018,(R u101 Z1988 101),Z3246,Z1018⟩⟩,⟨⟨Z160,(R (R (R Z1337 u74 74) u89 89) u122 122),(R u14 Z2336 14),Z3620⟩,⟨Z522,(R Z1577 u15 15),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3833⟩,⟨(R u79 Z809 79),Z1818,(R Z2884 u64 64),(R u79 Z809 79)⟩,⟨(R u21 Z1083 21),Z2030,Z3318,(R u21 Z1083 21)⟩⟩,⟨⟨Z188,Z1428,Z2367,Z3677⟩,⟨(R u79 Z556 79),(R (R Z1629 u28 28) u64 64),(R u114 Z2674 114),Z3882⟩,⟨Z921,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z921⟩,⟨(R u21 Z1144 21),Z2057,Z3395,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1200,(R (R Z2194 u44 44) u59 59),Z3515⟩,⟨Z386,(R u14 Z1512 14),Z2413,Z3759⟩,⟨(R u14 (R u10 Z682 10) 14),Z1725,(R u114 Z2797 114),(R (R Z4166 u60 60) u124 124)⟩,⟨Z972,Z1957,(R (R Z3205 u122 122) u125 125),Z972⟩⟩,⟨⟨Z141,Z1224,(R Z2274 u124 124),Z3575⟩,⟨(R u14 (R u10 Z471 10) 14),(R Z1547 u78 78),Z2462,Z3810⟩,⟨Z777,Z1775,Z2840,Z777⟩,⟨Z1041,(R u101 Z1998 101),Z3294,Z1041⟩⟩,⟨⟨Z173,Z1353,(R u14 Z2342 14),Z3652⟩,⟨(R Z534 u15 15),Z1584,Z2594,Z3861⟩,⟨(R u79 Z813 79),(R Z1839 u44 44),Z2906,(R u79 Z813 79)⟩,⟨(R u85 Z1107 85),Z2043,Z3323,(R u85 Z1107 85)⟩⟩,⟨⟨Z247,Z1437,(R Z2378 u78 78),Z3708⟩,⟨Z599,Z1636,(R u114 Z2686 114),Z3907⟩,⟨(R u114 Z927 114),Z1905,(R u123 (R u121 Z3039 121) 123),(R u114 Z927 114)⟩,⟨(R u85 Z1158 85),(R u57 Z2076 57),Z3428,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R (R Z2164 u105 105) u122 122),Z3437⟩,⟨(R (R Z297 u69 69) u78 78),(R u85 Z1475 85),Z2385,Z3718⟩,⟨(R Z613 u74 74),Z1647,Z2768,(R (R Z4062 u60 60) u124 124)⟩,⟨Z944,(R u37 Z1913 37),(R u57 Z3112 57),Z944⟩⟩,⟨⟨Z88,Z1213,Z2250,Z3525⟩,⟨Z404,(R u14 Z1517 14),(R u79 Z2421 79),Z3764⟩,⟨(R u14 (R u10 Z689 10) 14),(R u114 Z1752 114),Z2813,(R u14 (R u10 Z689 10) 14)⟩,⟨Z989,(R u37 Z1971 37),Z3211,Z989⟩⟩,⟨⟨Z150,(R u57 Z1248 57),(R u101 Z2317 101),Z3611⟩,⟨(R u14 (R u10 Z478 10) 14),Z1554,Z2484,Z3826⟩,⟨(R u14 Z792 14),Z1798,(R Z2856 u117 117),(R u14 Z792 14)⟩,⟨(R u85 Z1062 85),Z2017,Z3305,(R u85 Z1062 85)⟩⟩,⟨⟨Z180,(R (R Z1366 u28 28) u59 59),(R u14 Z2347 14),Z3660⟩,⟨(R u79 Z544 79),(R u79 Z1595 79),(R Z2619 u59 59),Z3875⟩,⟨Z883,Z1859,Z2911,Z883⟩,⟨Z1128,Z2048,Z3331,Z1128⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1189,(R (R Z2169 u74 74) u122 122),Z3491⟩,⟨(R u79 Z335 79),Z1500,Z2394,Z3724⟩,⟨Z618,Z1654,(R (R Z2778 u50 50) u53 53),Z4120⟩,⟨Z956,(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64),Z956⟩⟩,⟨⟨(R u1 Z103 1),Z1217,Z2256,Z3563⟩,⟨(R u10 (R u1 Z411 1) 10),Z1527,Z2429,Z3774⟩,⟨(R u79 Z761 79),(R u114 Z1757 114),Z2824,(R u79 Z761 79)⟩,⟨(R Z1013 u28 28),(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),(R Z1013 u28 28)⟩⟩,⟨⟨Z157,Z1325,Z2332,Z3617⟩,⟨Z516,Z1562,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3830⟩,⟨Z796,(R Z1813 u97 97),(R Z2880 u64 64),Z796⟩,⟨(R u21 Z1077 21),Z2025,(R Z3312 u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨Z185,Z1422,Z2358,Z3668⟩,⟨(R u79 Z550 79),Z1606,Z2654,Z3879⟩,⟨(R (R Z907 u17 17) u50 50),Z1869,(R u57 Z2926 57),(R (R Z907 u17 17) u50 50)⟩,⟨(R u21 Z1133 21),Z2053,Z3339,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1196,Z2188,Z3510⟩,⟨(R Z349 u69 69),(R u14 Z1506 14),Z2409,Z3752⟩,⟨(R (R Z669 u69 69) u78 78),Z1658,Z2793,(R (R Z4151 u60 60) u124 124)⟩,⟨Z968,(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64),Z968⟩⟩,⟨⟨(R u65 Z117 65),Z1221,Z2264,Z3570⟩,⟨(R u14 (R u10 Z466 10) 14),Z1539,(R Z2459 u64 64),Z3789⟩,⟨(R u79 Z773 79),Z1770,Z2837,(R u79 Z773 79)⟩,⟨Z1037,(R u101 Z1995 101),(R Z3261 u125 125),Z1037⟩⟩,⟨⟨Z161,(R (R (R Z1338 u74 74) u89 89) u122 122),(R u14 Z2339 14),Z3632⟩,⟨Z528,Z1580,(R u114 (R Z2590 u113 113) 114),Z3835⟩,⟨(R u79 Z810 79),Z1819,(R Z2885 u64 64),(R u79 Z810 79)⟩,⟨(R u21 Z1085 21),Z2031,Z3319,(R u21 Z1085 21)⟩⟩,⟨⟨Z189,Z1431,Z2369,Z3680⟩,⟨Z565,(R (R Z1631 u28 28) u64 64),(R u114 Z2676 114),Z3883⟩,⟨(R u114 Z922 114),(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),(R u114 Z922 114)⟩,⟨(R u21 Z1145 21),Z2058,Z3399,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1201,(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨Z400,Z1513,(R u79 Z2415 79),Z3760⟩,⟨(R u14 (R u10 Z683 10) 14),Z1727,(R Z2803 u117 117),(R u14 (R u10 Z683 10) 14)⟩,⟨Z981,Z1958,(R (R Z3206 u122 122) u125 125),Z981⟩⟩,⟨⟨Z146,Z1226,(R u37 Z2278 37),Z3577⟩,⟨(R u14 (R u10 Z472 10) 14),(R Z1549 u78 78),Z2467,Z3816⟩,⟨(R u14 Z788 14),Z1782,Z2841,(R u14 Z788 14)⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z3298,(R u21 Z1044 21)⟩⟩,⟨⟨Z174,Z1358,Z2343,Z3653⟩,⟨(R u79 Z539 79),(R u79 Z1587 79),Z2613,Z3866⟩,⟨Z820,(R Z1842 u44 44),Z2907,Z820⟩,⟨(R u85 Z1109 85),Z2044,Z3325,(R u85 Z1109 85)⟩⟩,⟨⟨Z285,(R Z1442 u124 124),(R Z2379 u78 78),Z3710⟩,⟨Z600,Z1637,(R u114 Z2689 114),(R (R Z3915 u60 60) u124 124)⟩,⟨(R u114 Z929 114),(R u37 Z1906 37),(R u123 (R u121 Z3040 121) 123),(R u114 Z929 114)⟩,⟨(R u85 Z1159 85),(R u57 Z2080 57),Z3432,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1180,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3439⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1481 85),Z2387,Z3719⟩,⟨(R Z614 u74 74),Z1648,Z2769,(R (R Z4076 u60 60) u124 124)⟩,⟨Z945,Z1931,(R u57 Z3117 57),Z945⟩⟩,⟨⟨(R u1 Z90 1),Z1214,Z2251,Z3528⟩,⟨Z405,Z1518,(R u79 Z2424 79),Z3767⟩,⟨(R u14 (R u10 Z690 10) 14),(R u114 Z1754 114),Z2814,(R u14 (R u10 Z690 10) 14)⟩,⟨Z1001,(R u37 Z1972 37),Z3225,Z1001⟩⟩,⟨⟨Z151,(R u57 Z1251 57),(R (R Z2325 u105 105) u125 125),Z3614⟩,⟨(R u10 Z479 10),Z1557,Z2485,Z3827⟩,⟨(R u14 Z793 14),Z1800,Z2859,(R u14 Z793 14)⟩,⟨(R u85 Z1066 85),Z2019,Z3306,(R u85 Z1066 85)⟩⟩,⟨⟨Z181,(R Z1367 u59 59),(R u14 Z2348 14),Z3661⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R Z2643 u113 113),Z3876⟩,⟨Z894,Z1862,(R u57 Z2923 57),Z894⟩,⟨Z1129,Z2049,Z3333,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1191,Z2170,Z3495⟩,⟨(R u79 Z343 79),Z1501,Z2399,Z3735⟩,⟨(R u79 Z656 79),Z1655,(R u114 Z2790 114),(R (R Z4121 u60 60) u124 124)⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),Z1218,Z2258,Z3564⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1530,Z2435,Z3784⟩,⟨(R u79 Z768 79),(R u114 Z1758 114),(R Z2829 u53 53),(R u79 Z768 79)⟩,⟨(R Z1014 u28 28),(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),(R Z1014 u28 28)⟩⟩,⟨⟨Z158,(R (R Z1335 u74 74) u89 89),(R u14 Z2333 14),Z3618⟩,⟨Z520,Z1566,(R u114 Z2583 114),Z3831⟩,⟨Z797,(R Z1814 u97 97),(R Z2881 u64 64),Z797⟩,⟨(R u21 Z1078 21),Z2028,(R Z3316 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z186,Z1423,Z2361,Z3670⟩,⟨(R u79 Z551 79),(R Z1627 u28 28),Z2657,Z3880⟩,⟨(R (R Z908 u17 17) u50 50),Z1870,(R u57 Z2927 57),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1140 21),Z2054,Z3341,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1197,(R (R Z2191 u44 44) u59 59),Z3512⟩,⟨Z378,(R u14 Z1510 14),Z2411,Z3756⟩,⟨(R u14 (R u10 Z672 10) 14),Z1712,Z2794,(R (R Z4162 u60 60) u124 124)⟩,⟨Z969,(R u101 Z1940 101),Z3199,Z969⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2267,Z3572⟩,⟨(R u10 Z469 10),Z1541,(R (R Z2460 u44 44) u64 64),Z3791⟩,⟨(R u79 Z774 79),Z1773,Z2838,(R u79 Z774 79)⟩,⟨Z1038,(R u101 Z1996 101),Z3292,Z1038⟩⟩,⟨⟨Z162,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2340,Z3635⟩,⟨Z532,(R u79 Z1582 79),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3840⟩,⟨(R u79 Z811 79),Z1830,Z2900,(R u79 Z811 79)⟩,⟨Z1102,Z2035,Z3321,Z1102⟩⟩,⟨⟨Z190,Z1432,Z2372,Z3689⟩,⟨(R u10 Z567 10),(R (R Z1632 u28 28) u64 64),(R u114 Z2677 114),Z3885⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),(R u123 (R u121 Z3037 121) 123),(R u114 Z924 114)⟩,⟨(R u85 Z1156 85),Z2060,Z3424,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1202,(R u123 Z2202 123),Z3519⟩,⟨Z401,(R u14 Z1514 14),Z2416,Z3761⟩,⟨(R u14 (R u10 Z684 10) 14),(R (R Z1735 u33 33) u50 50),Z2806,(R u14 (R u10 Z684 10) 14)⟩,⟨(R Z983 u81 81),(R u37 Z1959 37),(R (R Z3207 u122 122) u125 125),(R Z983 u81 81)⟩⟩,⟨⟨Z147,Z1227,Z2299,Z3578⟩,⟨(R u10 Z475 10),(R Z1550 u78 78),Z2478,Z3820⟩,⟨(R u14 Z789 14),Z1785,Z2849,(R u14 Z789 14)⟩,⟨(R u21 Z1046 21),Z2009,Z3299,(R u21 Z1046 21)⟩⟩,⟨⟨Z176,(R (R Z1363 u28 28) u59 59),(R u14 Z2344 14),Z3654⟩,⟨Z541,Z1588,(R Z2615 u59 59),Z3868⟩,⟨Z821,(R Z1843 u44 44),Z2908,Z821⟩,⟨(R u85 Z1110 85),Z2045,Z3326,(R u85 Z1110 85)⟩⟩,⟨⟨Z286,(R Z1445 u124 124),(R Z2381 u78 78),Z3713⟩,⟨Z601,Z1639,(R Z2698 u124 124),(R (R Z3937 u60 60) u124 124)⟩,⟨Z936,(R u37 Z1907 37),(R u123 (R u121 Z3041 121) 123),Z936⟩,⟨(R u85 Z1167 85),Z2117,Z3433,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3452⟩,⟨(R u79 Z331 79),(R u85 Z1487 85),Z2388,Z3721⟩,⟨Z616,Z1650,(R (R Z2775 u50 50) u53 53),(R (R Z4111 u60 60) u124 124)⟩,⟨Z946,(R u101 Z1932 101),(R u57 Z3118 57),Z946⟩⟩,⟨⟨(R u1 Z92 1),Z1215,Z2253,Z3546⟩,⟨Z406,(R u14 Z1519 14),(R u79 Z2426 79),Z3769⟩,⟨(R u14 Z695 14),(R u114 Z1755 114),Z2815,(R u14 Z695 14)⟩,⟨(R Z1010 u28 28),(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),(R Z1010 u28 28)⟩⟩,⟨⟨Z153,Z1288,Z2329,Z3615⟩,⟨Z512,Z1558,Z2486,Z3828⟩,⟨Z794,Z1809,Z2875,Z794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2022,Z3310,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z182,(R Z1388 u89 89),(R u14 Z2349 14),Z3663⟩,⟨Z546,(R u79 Z1599 79),Z2647,Z3877⟩,⟨Z897,Z1864,(R u57 Z2924 57),Z897⟩,⟨(R u21 Z1130 21),Z2051,Z3335,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1193,Z2181,Z3505⟩,⟨(R u79 Z344 79),(R u14 Z1503 14),(R Z2404 u15 15),Z3737⟩,⟨(R u79 Z657 79),Z1656,(R u114 Z2791 114),(R (R Z4130 u60 60) u124 124)⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z115 65),Z1219,Z2260,Z3566⟩,⟨(R u14 (R u10 Z460 10) 14),Z1533,(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨(R u79 Z771 79),(R Z1760 u97 97),(R Z2830 u53 53),(R u79 Z771 79)⟩,⟨(R Z1015 u28 28),(R u101 Z1987 101),(R Z3237 u59 59),(R Z1015 u28 28)⟩⟩,⟨⟨Z159,(R (R Z1336 u89 89) u122 122),Z2335,Z3619⟩,⟨Z521,Z1571,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3832⟩,⟨(R u79 Z808 79),(R Z1815 u97 97),(R Z2883 u64 64),(R u79 Z808 79)⟩,⟨(R u21 Z1080 21),Z2029,Z3317,(R u21 Z1080 21)⟩⟩,⟨⟨Z187,Z1426,Z2366,Z3672⟩,⟨(R u79 Z555 79),(R (R Z1628 u28 28) u64 64),Z2666,Z3881⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),Z920⟩,⟨(R u21 Z1142 21),Z2056,Z3352,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1199,(R (R Z2193 u44 44) u59 59),Z3514⟩,⟨Z379,Z1511,(R u79 Z2412 79),Z3758⟩,⟨(R u14 (R u10 Z677 10) 14),Z1723,(R u114 Z2796 114),(R (R Z4165 u60 60) u124 124)⟩,⟨Z970,(R u101 Z1941 101),Z3204,Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1223,(R Z2270 u124 124),Z3574⟩,⟨(R u14 (R u10 Z470 10) 14),Z1544,(R (R Z2461 u44 44) u64 64),Z3792⟩,⟨(R u79 Z775 79),Z1774,Z2839,(R u79 Z775 79)⟩,⟨Z1039,(R u101 Z1997 101),Z3293,Z1039⟩⟩,⟨⟨Z172,Z1341,Z2341,Z3639⟩,⟨(R Z533 u15 15),Z1583,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3854⟩,⟨(R u79 Z812 79),Z1837,Z2902,(R u79 Z812 79)⟩,⟨(R u85 Z1106 85),Z2042,Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨Z191,Z1434,(R Z2377 u78 78),Z3707⟩,⟨(R (R Z590 u28 28) u44 44),Z1633,(R u114 Z2685 114),Z3886⟩,⟨(R u114 Z925 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3038 121) 123),(R u114 Z925 114)⟩,⟨(R u85 Z1157 85),(R u57 Z2067 57),Z3427,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1205,(R u123 Z2213 123),Z3521⟩,⟨Z402,Z1515,(R u79 Z2417 79),Z3762⟩,⟨(R u14 Z687 14),(R (R Z1737 u33 33) u50 50),Z2811,(R u14 Z687 14)⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R (R Z3209 u122 122) u125 125),(R Z985 u81 81)⟩⟩,⟨⟨Z148,Z1228,(R u101 Z2304 101),Z3579⟩,⟨(R u14 (R u10 Z476 10) 14),(R Z1552 u78 78),Z2482,Z3823⟩,⟨(R u14 Z790 14),Z1796,Z2851,(R u14 Z790 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,Z3300,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z178,(R (R Z1364 u28 28) u59 59),(R u14 Z2345 14),Z3656⟩,⟨Z542,(R u79 Z1589 79),(R Z2616 u59 59),Z3873⟩,⟨Z822,(R Z1844 u44 44),Z2909,Z822⟩,⟨(R u85 Z1111 85),Z2046,Z3327,(R u85 Z1111 85)⟩⟩,⟨⟨Z289,(R u21 Z1449 21),Z2382,Z3715⟩,⟨Z611,Z1643,Z2753,(R (R Z4031 u60 60) u124 124)⟩,⟨Z941,(R u37 Z1908 37),(R u57 Z3106 57),Z941⟩,⟨(R u85 Z1169 85),(R (R Z2138 u44 44) u58 58),Z3434,(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
