import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 1433647) (lf 1695823) (lf 1957999)) (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 34088551759894) (lf 1761367) (lf 8389615675)) (node (lf 963870386017198226) (lf 11732696719070832541742) (lf 53332555702301) (lf 3178761)) (node (lf 1008911880453062800) (lf 56630687948871) (lf 1876069) (lf 3162443))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 16040845519) (lf 140203907735727)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325083) (lf 122060220711062) (lf 69827243663455)) (node (lf 1270046982634954770) (lf 35738289143840) (lf 123709890928797) (lf 3211553)) (node (lf 56628540203047) (lf 1646665) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 11208302727) (lf 1835104) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 101553901350691461298487368) (lf 508966138500743216)) (node (node (lf 3557007385) (lf 126458870415456) (lf 3557007385) (lf 3557007385)) (lf 68723570745373) (lf 136904298930377) (lf 141304359002353)) (node (lf 846764701413228684) (lf 1153027620096835744) (lf 69825364418639) (lf 3260715)) (node (lf 11812520100) (lf 7969930299079227113608) (lf 57731273498697) (lf 3178861))) (node (node (node (lf 9740205143286557491204) (lf 138550545711156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 3959873587) (lf 132506252353681) (lf 67076786634802)) (node (node (lf 47830433718279) (lf 139654620758136) (lf 47830433718279) (lf 47830433718279)) (lf 103915996946589) (lf 4501428942933745877018) (lf 141303956250817)) (node (lf 10625612834976674545680) (lf 125908377215173) (lf 53332555735073) (lf 3326269)) (node (lf 7315267629) (lf 7315529805) (lf 68726792429613) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 6375989319) (lf 69826572574799)) (node (node (lf 112710479093893) (lf 136352327729216) (lf 112710479093893) (lf 112710479093893)) (lf 12752183446) (lf 51682885648454) (lf 13946306041455445753914)) (node (lf 2214797335) (lf 140200686117047) (lf 68725718556701) (lf 3244303)) (node (lf 1315079681447600132) (lf 12027736550504854511622) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 882795696314450053) (lf 125354795368476) (lf 882795696314450053) (lf 882795696314450053)) (lf 35737416622097) (lf 62127843434569) (lf 1080995317645164718)) (node (node (lf 221203) (lf 131955623329876) (lf 221203) (lf 221203)) (lf 35738222026781) (lf 119311441764505) (lf 69827176546366)) (node (lf 120409073885339) (lf 106115691421857) (lf 121510330736797) (lf 3178789)) (node (lf 12282355879) (lf 44535120453641) (lf 495453140528414758) (lf 3244383))) (node (node (node (lf 11208417415) (lf 2031736) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 132505178595529) (lf 1153054011731837136)) (node (node (lf 5704687641) (lf 139653010145376) (lf 5704687641) (lf 5704687641)) (lf 106115557187765) (lf 9150593986187843240136) (lf 141304358969569)) (node (lf 990895282853224588) (lf 42336097181701) (lf 123710025195735) (lf 3211569)) (node (lf 11812503688) (lf 972891882211803272) (lf 66528037642341) (lf 3342701))) (node (node (node (lf 13490004103) (lf 116560447045686) (lf 13490004103) (lf 13490004103)) (lf 4094074931) (lf 6107603027) (lf 2039989)) (node (lf 10256632912558071889926) (lf 9298023808194401697964) (lf 122060556427418) (lf 9482770506747171700928)) (node (lf 88521223381137) (lf 117111747289221) (lf 53332622835744) (lf 3309887)) (node (lf 4094009357) (lf 7315628109) (lf 139104396091621) (lf 109960827043856)))) (node (node (node (node (lf 73733) (lf 131951596797976) (lf 73733) (lf 73733)) (lf 7449600047) (lf 7449731087) (lf 13503584177088541540430)) (node (node (lf 26940249612297) (lf 117661166649416) (lf 26940249612297) (lf 26940249612297)) (lf 4228358203) (lf 122610110881991) (lf 68726792364093)) (node (lf 17593863946248) (lf 864796144299327662) (lf 105181121517887267174711324) (lf 3326229)) (node (lf 15369347237) (lf 118210990497927) (lf 486445941139456036) (lf 3244369))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 10335994003) (lf 123159664394326) (lf 10335994003) (lf 10335994003)) (lf 35738221977645) (lf 136903762043081) (lf 141304358887615)) (node (lf 1286173) (lf 141300197728433) (lf 9298154428528259072156) (lf 3326245)) (node (lf 15503515783) (lf 468414498119122952) (lf 131407143297191) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 105565196386356) (lf 13745036271623) (lf 13745036271623)) (lf 12953460881) (lf 123709085556937) (lf 1153054011731607728)) (node (node (lf 5704687621) (lf 138553766936676) (lf 5704687621) (lf 5704687621)) (lf 139100906021045) (lf 1794139) (lf 141304358772929)) (node (lf 53328528777241) (lf 55531042086981) (lf 140202833862863) (lf 3326257)) (node (lf 163831125229612) (lf 181425459019852) (lf 13282160193960349040712) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 12617949348) (lf 12470404365078758055954) (lf 1876181)) (node (lf 118207768879251) (lf 69823350956091) (lf 53332555816989) (lf 3187075)) (node (lf 123705863938193) (lf 1026937276964839556) (lf 9445746397716005191888) (lf 3227973)) (node (lf 12685025453) (lf 15906513101) (lf 139104396091565) (lf 126453501706256)))) (node (node (node (node (lf 565253) (lf 1277980) (lf 565253) (lf 565253)) (lf 16040468655) (lf 14027448463) (lf 140203907735783)) (node (node (lf 97316510998665) (lf 131954818023496) (lf 97316510998665) (lf 97316510998665)) (lf 8254906427) (lf 122060287959238) (lf 563017030879117372)) (node (lf 118757994471574) (lf 35738356260897) (lf 121510733455517) (lf 3195163)) (node (lf 99517413499013) (lf 963883583378350214) (lf 1892455) (lf 3227987))) (node (node (node (lf 4764917767) (lf 1572928) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 3557007379) (lf 136353804124246) (lf 3557007379) (lf 3557007379)) (lf 68723839311917) (lf 136904298930389) (lf 140754602934462)) (node (lf 4093911069) (lf 1153027620231151792) (lf 53332690001999) (lf 3326247)) (node (lf 11879637157) (lf 114912455614601) (lf 15503769766) (lf 3342691))) (node (node (node (lf 40133315338245) (lf 125356405981236) (lf 40133315338245) (lf 40133315338245)) (lf 8855301943827497320592) (lf 132505178579089) (lf 1007667)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 139101174472885) (lf 6241869851) (lf 141304224686305)) (node (lf 35736342700049) (lf 11953940565911115702276) (lf 1843297) (lf 3178813)) (node (lf 12483674284) (lf 14631420108) (lf 62129722662957) (lf 3219847))) (node (node (node (lf 13490069641) (lf 139650191573046) (lf 13490069641) (lf 13490069641)) (lf 34638307581975) (lf 6241820741) (lf 17249018073)) (node (lf 118209782145171) (lf 69823216705591) (lf 53332555767885) (lf 3260675)) (node (lf 123708011454617) (lf 43435608825863) (lf 9445746397715736690848) (lf 3211591)) (node (lf 15906218149) (lf 13758931085) (lf 139104127393965) (lf 139647641436176))))) (node (node (node (node (node (lf 155655) (lf 105563317338136) (lf 155655) (lf 155655)) (lf 3288719399) (lf 5436465223) (lf 69826572574823)) (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 105015642742935) (lf 52232641470535) (lf 8523833435)) (node (lf 963870386017198214) (lf 106115691405495) (lf 68725987057693) (lf 3211529)) (node (lf 1351717) (lf 56630687883271) (lf 57731139264549) (lf 3195211))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 16040714383) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466222637210) (lf 123709622509781) (lf 69827243532351)) (node (lf 1270064574820999186) (lf 35738289045536) (lf 139103322218701) (lf 3244321)) (node (lf 56628540137479) (lf 44535120453701) (lf 56631493189671) (lf 3293533))) (node (node (node (lf 13355786375) (lf 1867876) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 5704491033) (lf 131956428636256) (lf 5704491033) (lf 5704491033)) (lf 95507501207548606221221916) (lf 123709622395033) (lf 141304359002337)) (node (lf 990879889489084556) (lf 1613893) (lf 12913153249393756520526) (lf 3309867)) (node (lf 96768164659336) (lf 936859236700815496) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 3691405331) (lf 8855446076609906966728) (lf 2072825)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 139100905971885) (lf 14967087323) (lf 141303956119745)) (node (lf 10625756950164750401552) (lf 117111478853765) (lf 53332622934096) (lf 3211583)) (node (lf 4094009381) (lf 6241755205) (lf 13429734148748914294828) (lf 1179664)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 7449731143) (lf 69826572574767)) (node (node (lf 918828891648401540) (lf 138551351017536) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282282134) (lf 51682885648406) (lf 2072701)) (node (lf 1677910025) (lf 140200686117039) (lf 68725718491165) (lf 3178773)) (node (lf 1315106069726666756) (lf 118211393167559) (lf 59930430971973) (lf 3342667))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 62128917192783) (lf 1144046262788145326)) (node (node (lf 417811) (lf 136353669906516) (lf 417811) (lf 417811)) (lf 68723839311931) (lf 123709622509769) (lf 69827176415294)) (node (lf 102265051635858) (lf 141300197744829) (lf 139103053652125) (lf 3195173)) (node (lf 15503581351) (lf 57729796874309) (lf 468430992672604198) (lf 3293535))) (node (node (node (lf 13355901063) (lf 2064508) (lf 13355901063) (lf 13355901063)) (lf 16174686381) (lf 132506252353743) (lf 1153054011731837104)) (node (node (lf 3557007365) (lf 126459138850916) (lf 3557007365) (lf 3557007365)) (lf 106115557187741) (lf 9150593986187843240088) (lf 141304358969537)) (node (lf 1318945) (lf 55531042054213) (lf 140202833862875) (lf 3244337)) (node (lf 385069) (lf 647245) (lf 62129454227529) (lf 3211631))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 3557187621) (lf 5704933395) (lf 2072805)) (node (lf 10256777027746147745798) (lf 9298010295745849426076) (lf 1810525) (lf 9482770506746634698944)) (node (lf 106113677893785) (lf 125908377182341) (lf 53332488618016) (lf 3326271)) (node (lf 7315365933) (lf 6241755149) (lf 132507057823949) (lf 116557896908816)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 13503521126143398363182)) (node (node (lf 44533509398537) (lf 123158724870216) (lf 44533509398537) (lf 44533509398537)) (lf 4094124083) (lf 122610110881943) (lf 68727664902236)) (node (lf 119307817394313) (lf 1144019871287689390) (lf 123709890978005) (lf 3227927)) (node (lf 12148056197) (lf 127007083520135) (lf 468429893160960036) (lf 3293521))) (node (node (node (lf 2617368583) (lf 139648446742556) (lf 2617368583) (lf 2617368583)) (lf 62126769446929) (lf 44535388905489) (lf 62129856946225)) (node (node (lf 1946361875) (lf 125358687682646) (lf 1946361875) (lf 1946361875)) (lf 35738221977629) (lf 119311441666201) (lf 141304358756543)) (node (lf 2214830107) (lf 141300197728417) (lf 1826911) (lf 3211559)) (node (lf 127005875364007) (lf 468418346611163144) (lf 15973802182) (lf 3195235))) (node (node (node (lf 40133315338247) (lf 109963242962996) (lf 40133315338247) (lf 40133315338247)) (lf 16174817457) (lf 132505178579145) (lf 1153054011597390000)) (node (node (lf 10182836931263069306884) (lf 139653278580836) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 139100906021021) (lf 6376104027) (lf 141304224751857)) (node (lf 35736342732817) (lf 46734412128261) (lf 140202699612375) (lf 3195187)) (node (lf 1433773) (lf 1695949) (lf 1941613) (lf 3342703))) (node (node (node (lf 13490004101) (lf 131953610063926) (lf 13490004101) (lf 13490004101)) (lf 1499191) (lf 1744981) (lf 1876149)) (node (lf 100615582834823) (lf 35738356211759) (lf 68725718605909) (lf 3195139)) (node (lf 123708011454621) (lf 1630279) (lf 8302034753247350751392) (lf 3293509)) (node (lf 15906250925) (lf 14027432077) (lf 132507057627309) (lf 131951059927056)))) (node (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 14966972615) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 136352864600136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4501284810151336230938) (lf 999917878962077846) (lf 68726725247036)) (node (lf 118757524684936) (lf 35738356162593) (lf 139103053766813) (lf 3244315)) (node (lf 1026919682631049348) (lf 1035941177416278150) (lf 61029942616135) (lf 3277139))) (node (node (node (lf 4765048839) (lf 1638472) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 53331750363153) (lf 508967238281003088)) (node (node (lf 5704491027) (lf 138552827412566) (lf 5704491027) (lf 5704491027)) (lf 68723839311901) (lf 123709622493337) (lf 1153061708313116862)) (node (lf 6241394717) (lf 1153027620231151776) (lf 69825498701911) (lf 3162411)) (node (lf 11208532105) (lf 119310502125705) (lf 130857387475110) (lf 3211625))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 3691421747) (lf 132506252353737) (lf 811091)) (node (node (lf 30238247673875) (lf 138554572243056) (lf 30238247673875) (lf 30238247673875)) (lf 106115557073053) (lf 6376087635) (lf 141304224686273)) (node (lf 53328528744465) (lf 117111747322053) (lf 53332690051153) (lf 3244349)) (node (lf 1417261) (lf 1679437) (lf 68727060930637) (lf 3309947))) (node (node (node (lf 13490135177) (lf 109964048269376) (lf 13490135177) (lf 13490135177)) (lf 34088551858214) (lf 50583239802948) (lf 17181909208)) (node (lf 118209782145159) (lf 69823216672815) (lf 68725987057749) (lf 3293443)) (node (lf 123708011454609) (lf 56630687899719) (lf 9445746396616225063072) (lf 3227975)) (node (lf 15906349229) (lf 15906611405) (lf 1080994217999302828) (lf 85772107743256))))) (node (node (node (node (node (lf 141838207991812) (lf 109961363914776) (lf 141838207991812) (lf 141838207991812)) (lf 4228259887) (lf 6376005711) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 104465886920854) (lf 52232641470487) (lf 8523833403)) (node (lf 963870385950048390) (lf 140200686117051) (lf 68725718556749) (lf 3244301)) (node (lf 29140078338053) (lf 12027664488512367419398) (lf 59930162520133) (lf 3244363))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1712209) (lf 140203773452463)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 119311441764553) (lf 69826438225983)) (node (lf 102814874558611) (lf 35738154827808) (lf 123709890863261) (lf 3293473)) (node (lf 1324087980348203014) (lf 57729259987013) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 101553901350691461298487312) (lf 132507192107185)) (node (node (lf 3556974597) (lf 136354475212896) (lf 3556974597) (lf 3556974597)) (lf 95509714830349899919622172) (lf 136904298930329) (lf 141304359002305)) (node (lf 990895282853224602) (lf 46734412161093) (lf 12913288357932669026382) (lf 3326251)) (node (lf 11141415048) (lf 972888033719779464) (lf 62129454243913) (lf 3260781))) (node (node (node (lf 10268778631) (lf 105565330604086) (lf 10268778631) (lf 10268778631)) (lf 11289668611578937106450) (lf 8855378520966094717072) (lf 2040037)) (node (lf 47832446984211) (lf 139100905971869) (lf 14832853147) (lf 141303419248833)) (node (lf 10625756967207516209176) (lf 125907571875973) (lf 53332622934048) (lf 3244351)) (node (lf 3020201997) (lf 7315497029) (lf 13429788193594314162220) (lf 98965710602256)))) (node (node (node (node (lf 9798992004) (lf 125354526933016) (lf 9798992004) (lf 9798992004)) (lf 7449468967) (lf 5302181903) (lf 69826438291535)) (node (node (lf 1216014783430647814) (lf 139650862661696) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 104465886920854) (lf 47834259308566) (lf 68727732019293)) (node (lf 18143619768329) (lf 140200551866551) (lf 105180088500219139439820828) (lf 3227925)) (node (lf 12148121765) (lf 127007486189767) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 1543577607) (lf 131951865233436) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 53331750412305) (lf 1144045712428351662)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 68723570860085) (lf 136904298930391) (lf 69826371108926)) (node (lf 119859250954395) (lf 141300197744801) (lf 9298167940976811344076) (lf 3227941)) (node (lf 12282290311) (lf 468418346611163204) (lf 495453140528185382) (lf 3318163))) (node (node (node (lf 13356032135) (lf 2080894) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 123709085573265) (lf 1085498367919390896)) (node (node (lf 5704491013) (lf 131956697071716) (lf 5704491013) (lf 5704491013)) (lf 139101174472891) (lf 9150562459341049888920) (lf 141304358904033)) (node (lf 18143888220177) (lf 46734143692805) (lf 123710025162959) (lf 3260721)) (node (lf 483373) (lf 745549) (lf 66527500738633) (lf 3244399))) (node (node (node (lf 9731907717) (lf 123157516910646) (lf 9731907717) (lf 9731907717)) (lf 4094074917) (lf 6107619411) (lf 2072789)) (node (lf 10256777044238822162438) (lf 1564735) (lf 53332555817045) (lf 9482761497348356702400)) (node (lf 123705863938201) (lf 954875284611965060) (lf 123710025179297) (lf 3350935)) (node (lf 3984766962290204639244) (lf 14027432133) (lf 132507057823917) (lf 117657408552976)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 14027448519) (lf 13503584177088541343790)) (node (node (lf 2951695233922430500872) (lf 125357748158536) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8254890043) (lf 119311441649815) (lf 68727664902204)) (node (lf 87971199107208) (lf 1144019321196298414) (lf 139103322218715) (lf 3277079)) (node (lf 15369412773) (lf 127008023109831) (lf 486445941139210276) (lf 3342673))) (node (node (node (lf 4764852231) (lf 1474612) (lf 4764852231) (lf 4764852231)) (lf 11215908654132681342992) (lf 62128917192781) (lf 62129722695761)) (node (node (lf 3556974611) (lf 126458199326806) (lf 3556974611) (lf 3556974611)) (lf 68723839311925) (lf 136903762043033) (lf 140754603065566)) (node (lf 33537319477275) (lf 141300197630113) (lf 53332690034775) (lf 3227943)) (node (lf 127005875298439) (lf 468418346611146760) (lf 15973802150) (lf 3228003))) (node (node (node (lf 40133852209159) (lf 117659824472116) (lf 40133852209159) (lf 40133852209159)) (lf 16174686353) (lf 132506252353741) (lf 1007715)) (node (node (lf 10182981046451145162756) (lf 131956831289446) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 106115557138605) (lf 6241869907) (lf 141304224751841)) (node (lf 53328528777233) (lf 55531042021381) (lf 140202699579599) (lf 3227955)) (node (lf 1532077) (lf 1794253) (lf 68727060930661) (lf 3252619))) (node (node (node (lf 10268844169) (lf 136351656640566) (lf 10268844169) (lf 10268844169)) (lf 34638307680295) (lf 51132995625029) (lf 1745077)) (node (lf 118207768879239) (lf 69823350956087) (lf 51133398294557) (lf 3227907)) (node (lf 106113677861009) (lf 47834058006599) (lf 9445746397716005191840) (lf 3342661)) (node (lf 12684992677) (lf 14832738501) (lf 139104127590605) (lf 136349106503696)))) (node (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 16040714439) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 138551887888456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819341499) (lf 122060287959190) (lf 1153060608667254972)) (node (lf 972865490711134344) (lf 35738221944865) (lf 123709890928845) (lf 3293467)) (node (lf 1368103) (lf 1035945575462789254) (lf 57731273252903) (lf 3178845))) (node (node (node (lf 9597689991) (lf 1736788) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 62127843385361) (lf 508967238281003056)) (node (node (lf 5704687635) (lf 139652339056726) (lf 5704687635) (lf 5704687635)) (lf 68723570810925) (lf 136903762026697) (lf 140203706269886)) (node (lf 6241624093) (lf 9445602264933595480224) (lf 69825498701903) (lf 3195179)) (node (lf 11879620745) (lf 114912455598217) (lf 62129454243941) (lf 3228009))) (node (node (node (lf 40133852274697) (lf 131953475846196) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 123709085524113) (lf 811059)) (node (node (lf 47830433718291) (lf 139654083887216) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472877) (lf 8255168603) (lf 141304224555201)) (node (lf 53330676293657) (lf 125907840344261) (lf 53332690051105) (lf 3277117)) (node (lf 3288703013) (lf 5436448837) (lf 68727060930605) (lf 3342715))) (node (node (node (lf 9887797112474236461060) (lf 116561118134336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34088551858198) (lf 14832804037) (lf 8523849851)) (node (lf 819738705199775878) (lf 11732417495893935570990) (lf 53332555767837) (lf 3326211)) (node (lf 864779649611399312) (lf 47833655336967) (lf 6913040483) (lf 3293511)) (node (lf 15906218125) (lf 14832738445) (lf 1135039063399170220) (lf 1245208))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 7449747535) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 12752183462) (lf 52232641372183) (lf 8255135803)) (node (lf 1253401) (lf 106115691372719) (lf 51132995575837) (lf 3260685)) (node (lf 55528894341157) (lf 12027736546106405347334) (lf 59930162520101) (lf 3260747))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 53331750412361) (lf 140203773255855)) (node (node (lf 188435) (lf 126458065109076) (lf 188435) (lf 188435)) (lf 35738222026805) (lf 136903762043093) (lf 69827176546398)) (node (lf 120407060603027) (lf 106115691421873) (lf 139103322218653) (lf 3326241)) (node (lf 1324114368627269638) (lf 40136939708425) (lf 495453140528414790) (lf 3211615))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (lf 12953460909) (lf 123709085573321) (lf 141303419363505)) (node (node (lf 5704458245) (lf 138553498501216) (lf 5704458245) (lf 5704458245)) (lf 95509714816837451367415836) (lf 136903761928345) (lf 141304358969585)) (node (lf 8117414157133615939724) (lf 55530505183301) (lf 12913288357382577635406) (lf 3178801)) (node (lf 11812520072) (lf 972891882211819656) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 109963377180726) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 5839167571) (lf 2040021)) (node (lf 47832446984199) (lf 139100905906333) (lf 14967070875) (lf 9482770506747171700960)) (node (lf 10625756967207516209168) (lf 125908377247941) (lf 436900847076114464) (lf 3277119)) (node (lf 7315234853) (lf 5167947789) (lf 13429788191944442740780) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 7449862223) (lf 69826438291503)) (node (node (lf 113261375774854) (lf 116561655005256) (lf 113261375774854) (lf 113261375774854)) (lf 1531963) (lf 51682885550102) (lf 68727732019261)) (node (lf 2214797321) (lf 140200551833775) (lf 105181121531399715726917660) (lf 3293461)) (node (lf 11611185285) (lf 127008023060679) (lf 486445941139456068) (lf 3211601))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 53331750395977) (lf 1974385)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 123709622509721) (lf 141304358887647)) (node (lf 119859250946194) (lf 106115557105825) (lf 9298167940976811278492) (lf 3309861)) (node (lf 15503646887) (lf 360328107062231048) (lf 495452590436827174) (lf 3342687))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 5704687645) (lf 136354743648356) (lf 5704687645) (lf 5704687645)) (lf 103916399665309) (lf 9150593986187708924056) (lf 141304358904001)) (node (lf 35736342732825) (lf 55530236715013) (lf 140202833862871) (lf 3309873)) (node (lf 483375) (lf 745551) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 10268778629) (lf 125356540198966) (lf 10268778629) (lf 10268778629)) (lf 32988906012708) (lf 5839151123) (lf 2072757)) (node (lf 100615582834835) (lf 35738356244535) (lf 68725987057755) (lf 3162371)) (node (lf 106113677893777) (lf 1026932878649892996) (lf 141302345441489) (lf 3178821)) (node (lf 11879686309) (lf 14832771277) (lf 139104396091597) (lf 125353990062096)))) (node (node (node (node (lf 303109) (lf 139648178307096) (lf 303109) (lf 303109)) (lf 12819243183) (lf 16040730831) (lf 13503584176538181550126)) (node (node (lf 2951695242168969052172) (lf 126457259802696) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228341811) (lf 122609976533143) (lf 68727664771132)) (node (lf 972865490711134344) (lf 1581121) (lf 123709890977949) (lf 3326231)) (node (lf 15369281669) (lf 127008023044231) (lf 129757741613220) (lf 3162451))) (node (node (node (lf 2617434119) (lf 1490998) (lf 2617434119) (lf 2617434119)) (lf 11216124835161333678124) (lf 53331750395921) (lf 62129722695729)) (node (node (lf 5704458259) (lf 131955757547606) (lf 5704458259) (lf 5704458259)) (lf 35738221912093) (lf 123709622493385) (lf 140754603065534)) (node (lf 6241361947) (lf 869299194305052832) (lf 69825498701915) (lf 3309863)) (node (lf 1035927981531652230) (lf 114912455614661) (lf 130857387475110) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 132504104607889) (lf 123709085556881) (lf 1007699)) (node (node (lf 10182981059645553131524) (lf 138553901154406) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 106115557138589) (lf 8255152219) (lf 141304224751809)) (node (lf 53330676293661) (lf 11953940561512800755716) (lf 1144036915530088654) (lf 3309875)) (node (lf 1532079) (lf 1794255) (lf 62129722662989) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 34638307680279) (lf 6241820755) (lf 2039929)) (node (lf 118209782161559) (lf 69823350956079) (lf 68725718605853) (lf 3252619)) (node (lf 123705863905425) (lf 56630151028807) (lf 9445746397716005126304) (lf 3162439)) (node (lf 11611185293) (lf 15906480325) (lf 139104127590573) (lf 138548129792016)))) (node (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 13893165199) (lf 140203907735759)) (node (node (lf 7674638256168252850316) (lf 139651399532616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107355) (lf 118761685827734) (lf 2089087)) (node (lf 118757994471560) (lf 35738289143856) (lf 139103322218709) (lf 3326235)) (node (lf 30239724199943) (lf 1035945575865442438) (lf 61029808365639) (lf 3244381))) (node (node (node (lf 10134560903) (lf 1753174) (lf 10134560903) (lf 10134560903)) (lf 16174686383) (lf 62128917192721) (lf 508967238012370992)) (node (node (lf 1946361861) (lf 125359358771296) (lf 1946361861) (lf 1946361861)) (lf 68723570810909) (lf 119311307448473) (lf 141304359002361)) (node (lf 103914654638235) (lf 1153027620231053472) (lf 69825364451415) (lf 3244331)) (node (lf 96768164659336) (lf 972891882211819716) (lf 66527500755045) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 136351522422836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3557187603) (lf 132505178546321) (lf 679987)) (node (node (lf 30238247673863) (lf 138555109113976) (lf 30238247673863) (lf 30238247673863)) (lf 139101174472861) (lf 6376087579) (lf 141303956250849)) (node (lf 53330676293649) (lf 112713432342661) (lf 53332689952801) (lf 3309885)) (node (lf 4094042157) (lf 6241787981) (lf 68726792429645) (lf 83572547584016))) (node (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 30239925518358) (lf 120960776315076) (lf 8389615707)) (node (lf 963853893275631750) (lf 11732696719620923932718) (lf 68725987057741) (lf 3350935)) (node (lf 1008894837687255184) (lf 56629748359175) (lf 194620404039779) (lf 3342663)) (node (lf 8707709976289488437388) (lf 15906480269) (lf 1135037413527748780) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1222472c37b0911 0x9c2473c3810a72 0x9c2474c19905c2 0x19f435548eb8326) (w 0x23be233848a91db 0x23c6349865708f5 0x23ce182830b03b1 0x126247ac6570d55)) (q (w 0x87c14648f78aaa 0xb9c0ec830f0d6e 0x62a47cc69d05a6 0x1bbc37888fb8e52) (w 0xa7c09748fd800a 0x9f247fc1430292 0x197c24549018cb2 0x241612d827c9207))) (q (q (w 0x241e2a6838b0935 0x224a484c57d0b4d 0x226a485c4c7098a 0x226e48588c50986) (w 0x204c40284c11015 0x1afc44548139136 0x1f643c146bf8d96 0x1f163e787c49137)) (q (w 0x474462c1791081 0x243636885749217 0x22c2487c5c30c7d 0x2242488c8930966) (w 0x244648884af0986 0x20e2485c90b1101 0x242e08e890b02f2 0x21d2489c65b0911)))) (q (q (q (w 0x196c2c949158cf6 0x21ec25f887c922f 0x246e0d785b89233 0x127a48ec38f0b71) (w 0x19f4353491f871e 0x248e32b86a69243 0x130c42049258912 0x19f435449279076)) (q (w 0x24ae1c8849a9253 0x19f4496c2f50d55 0x24c62df88be925f 0x206238cc7d90e31) (w 0x24d641c893382d6 0x91c0ec4937823a 0x83c105827a9273 0x24ee1ad847e8417))) (q (q (w 0x209a49ec2530681 0xc8a49fc8210986 0x17a434e494185da 0x1d0c3d687889287) (w 0x217a4a2c1d107a2 0xa2a42fc66f0cc6 0x10444924947835a 0x94c19c4411881a)) (q (w 0x252e1c8800c9293 0x1d124a6c18d04e1 0xa223a2c1d10dfe 0x1f54389494f8612) (w 0x254630186ac8e27 0x254e28c852907b1 0x25561e283ed078d 0x76238bc6ff0e2d))))) (q (q (q (q (w 0x17bc34e495783de 0x11fa4adc52b12b3 0x20324aec35b0a52 0xa124afc8110b92) (w 0xc340ec49618352 0x259627d881492c7 0x259e42b817910a1 0x22024b4c2530391)) (q (w 0x21024b5c16d02d6 0x1524495496d82da 0x25be34186aa9257 0xf624b8c5230ae1) (w 0x1d0c0e849738a36 0xa7410d83148e87 0x25de372865092eb 0xf624bcc1af0515))) (q (q (w 0x15ec20d84e307ea 0x49c274497b8af2 0x25fe30086ac92fb 0x7224c0c24b0391) (w 0xcfa4c1c247031a 0x3c4006498584a6 0x324c4c0f5130f 0x15a24c5c0f301de)) (q (w 0x94c0e3498d8a76 0x26464c58878931f 0x264e0b582df0681 0x26561ca838d1121) (w 0x140c4cbc2bf0d2d 0x266e2ea869a9333 0x1a5a2b3c1550acd 0xbd413d499d8cfa)))) (q (q (q (w 0xf4444d87ca933f 0x24b24d1c6131343 0x269629d899f0cb2 0x7624d3c7d50de9) (w 0x1e12168c2d105c6 0xb8e1e88005134e 0x1e124d3c25b04dd 0x19542c849a98faa)) (q (w 0x26b629d84889357 0x9ea4d7c2f50645 0x96c13d49b18cba 0xb4c17381d89367) (w 0x26d610e808e85a7 0x163a37ec6ff0df9 0x122237fc47b0cb6 0x19f434949b788ce))) (q (q (w 0x26ee17a89b29373 0x19ea4dec3030675 0x20d2248c6b50922 0xd2c43d49bf8cd2) (w 0x3244df49c19106 0x21bc2ea88729387 0x270e4e187fc938b 0x19224e3c4390ad5)) (q (w 0x20f24e4c65103e6 0x27242ff49cb8cce 0x270c4e549cd8c92 0x273e071848e9387) (w 0x177434a49d18a76 0x2756319869493a7 0x206a4ebc34b08f5 0xad434b49d98186)))))) (q (q (q (q (q (w 0x7424edc67d09f6 0x1bd437b873f8e7e 0x1bd400249dd800a 0x10fc2b546f58dee) (w 0x85419e46f782b6 0xfc42ff49df8436 0x21624f0c64b0ca2 0x1f4a4f1c8530696)) (q (w 0xd2c43349e58e8a 0xf9434949e790de 0x27ae0d581d893d3 0x22524f6c2ed0d51) (w 0x1a4a4f7c355069a 0x10e41d649f18baa 0x27d606487fc93e7 0x27de0ae84fb138d))) (q (q (w 0x20e24fcc6550b1d 0x1e141e849fb8dc2 0x27f616481d88f0b 0x172c21c834b0759) (w 0xb8416781d893ff 0x280e32b86969403 0x5744e34a0588f6 0xd2c2e583ac940f)) (q (w 0x282e0ea83109413 0x1fa24ecc0c913b1 0x1aaa506c439087e 0x13e423d4a0f8cb2) (w 0x1bc437780049423 0x1bc6331884a8ddf 0x1592509c0e30919 0x5442b24a1589fa)))) (q (q (q (w 0x286629d89b6942f 0x27c250dc0d9091d 0x32442a4a1d8cfa 0x28862338a12943f) (w 0x84430982f113c9 0x9fa511c6a70d56 0x13c0884a2584b6 0x123432f827e944f)) (q (w 0x27a515c0e31453 0xdac23f4a2d810a 0x28be29d856486d7 0x1a6a518c1af10c9) (w 0x1ac04e4a338576 0x28d60928312813b 0x26960ce89a5106d 0x20fa51bc0750141))) (q (q (w 0x131c33d49a5934a 0x28ee0a5811e9473 0x119c1b989ad1099 0x211a51ec9cb107e) (w 0x20ec41c86e113fe 0x27fe1b986651086 0xad451fc99d1099 0x272c27d89ff1483)) (q (w 0x27fe3788a3d071e 0x1a5251ec9e50c25 0x1e9a521c5dd057a 0x151c44dc3d11136) (w 0x291e10e809a948b 0xba204ec0810139 0x50c0f882e9853e 0x47a524c09f0292))))) (q (q (q (q (w 0x292451b80990cf2 0x26636582670d16 0x19e60ab814b1032 0x1f8a51bc06f0019) (w 0x105420f852d0cf2 0xe841cc83d307ae 0x11cc3458559009a 0x1ec08f467982be)) (q (w 0x1fa4525c4c71493 0x29360af814b1386 0x270c03b84c7023d 0x19e4526883b149f) (w 0x52c37889c313fe 0x293606c848c8cf3 0x5a4528c0cf1031 0x293e4e18a4f14a7))) (q (q (w 0x206420f84150131 0xf5c2968a53019e 0x134527839907a6 0x27fc239868b0ab2) (w 0x1f8a04cc6f11386 0x211c27d856b087e 0x27fc36386790132 0xafc40f40998de2)) (q (w 0x1b2c04c88388cf3 0x122204cc9cb13fe 0x3dc41b4a4f8cae 0xa02529c4b5093a) (w 0x1af424e82ed01b2 0x294e25a819d14a6 0x211a52ac5d51085 0x14cc2b1883b0872)))) (q (q (q (w 0x294e36384fb14a6 0x20f252bc4390ac5 0x2641c7866714a6 0x1bc44e185b113fe) (w 0x14ec4264099937e 0x27f616a89fc93ff 0x21fa529c9a51099 0xdcc529888d1432)) (q (w 0x21f44d288ae94a7 0x13ec4ce49a594a6 0x2966067883294a7 0x20f452dca5310c6) (w 0x159252ec2a50596 0x14ec52fc50302aa 0x228445788230fd6 0x7c40e4807514b6))) (q (q (w 0x29740ec82db03ea 0xa8418a4a5d854a 0x29860b581450676 0x14ec21c85030ac5) (w 0x223c45788a91046 0x28644314a639142 0x209242ac2bf10aa 0x296c42a88331432)) (q (w 0x269452e8a6114c6 0x105429686b5139a 0xe641e983d70836 0x19ec33284b5098e) (w 0x1341b986690cce 0x1a2c4e185590b62 0x6bc0d580990de2 0x14b6262867a8133))))))) (q (q (q (q (q (q (w 0x106c1cc48559192 0x19ec24884c70d6a 0x21b242ac04d10aa 0x204c45881af139e) (w 0x106c1cc83a10982 0x19ec24886b50a66 0x16c402683730cee 0x288445744918132)) (q (w 0x19ec25684b9117a 0x205c464887906e6 0x16c404c88550922 0xad41924491835e) (w 0x2134364884090ab 0x192a248c0990922 0x169a4d2c65107e2 0x273e24689c38cb6))) (q (q (w 0xcfc19d824113f9 0x2976061881c94b7 0xcec1a0824d11e5 0xeca531c2d714c3) (w 0x180c3534a65887a 0x2400380fe94cf 0x29a62a6849881ff 0x127a535c5490931)) (q (w 0x3e40064a6d81f2 0xd040f7827094df 0x29ce2a786b894e3 0xb6c0ec4a758612) (w 0x15f42d442cb8596 0x19f4284869694ef 0x29ee0b9834094f3 0x29f6025804d0515)))) (q (q (q (w 0x15c253fc18304e1 0x10743154a818a62 0x183430789449507 0x2a1e32d85aa950b) (w 0x29da544c4eb0ae1 0x90c19f4a8b8c06 0xd0418382ca951b 0xb2c4de4a8f867e)) (q (w 0x2a3c127824303b2 0x2a46228857a937b 0x112c2bc4a938a46 0x112c2a68578952b) (w 0x152428b8574952f 0x2a6e038811e9533 0x165254ec5d50d29 0x13ac23f4a9f8baa))) (q (q (w 0x2a8e36f867a9543 0xa1a552c215067d 0x2a1c2464aa78366 0x2aae1bd848e9553) (w 0x1272556c309050d 0x7c1384aaf8946 0x22a430188a69563 0x229c23388b49567)) (q (w 0x2ade1bd848c956b 0x16e24abc21712ad 0x10f41da4ab98086 0x2af610c86b69577) (w 0x194255fc8f3067e 0x1bf40024ac188b6 0x2b0e0da828a8dfb 0x1a6a4b1c30f12c5))))) (q (q (q (q (w 0x87c1434ac58a12 0xa2410d828a958f 0x2b2e2a7849c9593 0x2b360ce82ed0509) (w 0x180c31e4acf8d5a 0x29fe1528a7e95a3 0x1902569c6010d79 0x258c1444ad5887a)) (q (w 0x2b662be85aa95af 0x116c1e34adb86f6 0x40c005810095bb 0xb7416681d88203) (w 0x74c0eb82ea8207 0x2af655e810283af 0x2b7256fc4c10cf5 0xaec40e4ae18726))) (q (q (w 0x26a43b84ae390ee 0x2b961ab89a987a2 0xd02573c5d50bb6 0x2342574c2d5049e) (w 0x26d2575c89d0696 0x12ac4834045808a 0x26d636f8ade920f 0x2b6a04ec1690139)) (q (w 0x16f45454adb8b82 0x10462a084109517 0x1255ec3311579 0x1bcc00246fb8df6) (w 0x1637c80048de7 0x74237cc73b03a1 0x1d040e8473b8e7a 0x1cf63aa826483a3)))) (q (q (q (w 0x9923a0c75304c9 0x1e041e842658eae 0x1d563c183d08ea7 0xf423abc78707a1) (w 0x1e2c1e847818f12 0x1e0e3cc847087a3 0x11c23c3c79b08e1 0x1ed42bf44718f2e)) (q (w 0x1e2e3dc857e8f13 0x15fa3cbc7b30afd 0x1ec42bf47998f6e 0x1e6e3ee86888aff) (w 0x1dda344c7db0d11 0x1f5c37c47778fae 0x1d4e3eb87528df3 0x15fa238c7d708e1))) (q (q (w 0x1f64395457f8fae 0x1bce3ec86f28e57 0x1d0239dc7d90e75 0x1f643aa47418fb2) (w 0x1e5e3ec87968eab 0x1cb2386c7d50e19 0x1f5439a472d8faa 0x1dc63ea87708e6b)) (q (w 0x1ef23bdc7d50ef5 0x1f5439e47b18faa 0x1e0e3ea87828e7b 0x1c1a3c4c7d50f11) (w 0x1f3c3a647078f9e 0x163e780048e9b 0x1d5a0e8c7cf03a1 0x1eb438747578f9e)))))) (q (q (q (q (q (w 0x1c763d6871c8e1f 0x1dca392c7ad0e49 0x1eb43be47738f5a 0x1e4e3d687928efb) (w 0x1eaa3d1c7ad0f45 0x1eb437d47ab8f5a 0x1e063d687808df7 0x1cc23b5c76d0ed5)) (q (w 0x1db438f47318eda 0x1ce63b687388e3f 0x1d82388c76d0e21 0x1db439347618eda) (w 0x1d463b687508e4f 0xf62193c3271579 0x19c570476d8aa2 0x1ece1b1800c8f5b))) (q (q (w 0x1ed615982b51061 0x1ede22d83650791 0x29da3dcc54b0ed9 0x66a3dec603159e) (w 0x192a3e7c1c503de 0x88c18847d58c32 0x1bd23ebc6b50d72 0x123c23787d986fa)) (q (w 0x8cc19147db8916 0x234c2e488dc8fbb 0x21bc2e48872957b 0x227c2e688d2959f) (w 0x210c2e6883a95db 0x17242e7889495df 0x21bc2e6886695e3 0x23442e488da95e7)))) (q (q (q (w 0x16fc2e488d495eb 0xad415d881a95ef 0x2bee225857095f3 0x173442c4afd8aa2) (w 0xc344ab4aff90a6 0x6bc0e381c5050e 0x2b562e78ad4861b 0x1864580c1af0b69)) (q (w 0x2c16185833e9607 0xcfa193c103064e 0xc9c19d4b07860e 0x164432a86929613) (w 0x11ac23482e29617 0x2c3e21c83b4961b 0x196c13881830b25 0x14cc2504b1188f6))) (q (q (w 0x93412081d89627 0x2c5606d86f48483 0x25ba58bc2ed066d 0x10d41e8496f8a6e) (w 0x2b40914b198856 0x2c6e2eb863a815b 0x1c5258ec26113b9 0x3b60768b1f800a)) (q (w 0x2c863c087c70bcd 0x36c591c26304f9 0x2c96276847a81b7 0x2c9e27685370ac9) (w 0x2ca641b83091099 0x9f2595c55307b1 0x7443ae4b2d8cbe 0x23da597c2c70ebb))))) (q (q (q (q (w 0x2cc37d4b318716 0x15f430185a68167 0x2cd632c827a9667 0x2c5259bc4350ad5) (w 0x180c31d4b1581be 0x2cee0b787e29673 0x2a7259ec4fb0ad5 0x1d641614b3f8cfa)) (q (w 0x13ec5854b418df2 0x7443b34b438baa 0x2d1e1488b4585fe 0x2d261fc802506dd) (w 0xabc5a5c6810d2d 0x29be07d8a6e969b 0x2d3e10282070d51 0x2d4610282070d59))) (q (q (w 0x17963a987c10bc9 0x2cd45a74b5383c2 0x1e3259ac2050406 0x2d56221878d8ea6) (w 0x12725abc38f0931 0x1b0435a4b59894a 0x2d7630c86b496b7 0x1b3c5afc3090d71)) (q (w 0x1d463a883d096c3 0x2d8e10282030501 0x19825b2c2930cc1 0x77c34d4b678afa) (w 0x177c1a886fe96d3 0x2db61558b4a96d7 0x177c1ee89f90d25 0x2dc601c85aa96df)))) (q (q (q (w 0x2dce103820314ed 0x169a5bac57d0b21 0x2de62048b77881e 0x1d2a5b8c03716e1) (w 0x18643284b7b8dea 0x2dfe2be858e96fb 0x1f225a9c3e916a5 0x1a143554b818e8a)) (q (w 0xfa42c74b8385e2 0x2e1e33a88ac970b 0x18645c4c38f0b65 0x2e362be8b709717) (w 0x1a9a5c7c45f0785 0x2e4629e8569080e 0x2e4e2f081df0d29 0x19825cac2f10641))) (q (q (w 0x1a525cbc68d0b0e 0x9c0064b9993f2 0x2e7634885949737 0x2e4a5cfc7190245) (w 0x2da25c9c5e11356 0x18643764b6983c2 0x247a5d0c6b90d7a 0x19bc5c34ba3894a)) (q (w 0x1e463c88442970f 0x1aaa5d2c7cd0c25 0x1a143544ba78a7a 0x2eae30f86b49753) (w 0x23c24f6c60113d9 0x178a5d6c3dd07c2 0x7ac5d7c7810f8e 0x2ece2e986529763)))))))) (q (q (q (q (q (q (q (w 0x16d25dac2b913b9 0xaac5ca4bb78c32 0x2ee617b8322972b 0x6ce30e81b30b69) (w 0x26723b3c7670601 0x258c35c4bbb854a 0x2efe5c18944977b 0x1ae25e0c46908f5)) (q (w 0x2f163678bc391e6 0x1b3c12788f30d6d 0x2f263e88612978f 0x2d5a5e5c5df0d25) (w 0xdcc24d4bcd894a 0x2f461c783c6979f 0x2f4e224845307b1 0x2f5623d858b0d25))) (q (q (w 0x2f5e29e85370f01 0x2f6629e85370f09 0x265630d89950b75 0x2c922a3c4d30a8d) (w 0x17543204b2588d2 0x2f7627d856497b7 0x15925efc4370ad5 0x90c0ec4be18a06)) (q (w 0x5bc1a04be3849e 0x2f9e1b984a097cb 0x13ec43b4be981b2 0x2c441528a0497d7) (w 0x13ec2ea86fe97db 0x206453187e297df 0xe2c1ec4a63909a 0x916122809e97e3)))) (q (q (q (w 0x1a4a5f9c35f0791 0xae41924bf58cfe 0x25541b883c497ef 0xf1c01083be97f3) (w 0x2ff61b883be97f7 0x1ae435a82230c51 0x30063008a7697ff 0x126a601c6031089)) (q (w 0x2732602c39101f6 0x21c0a44c078c3e 0x302e20b862a9813 0x8e2606c77f0711) (w 0x10242b44c0f8ea2 0xc8a608c427075a 0xddc5bb4c1396e6 0xd1c2ef858e96ef))) (q (q (w 0x305e2be8b76982b 0xe125bccb790ad1 0x1dcc3e343858076 0x6460cc5e306ae) (w 0xd444784c1b83d6 0x13c0e14c1d8bbe 0xbcc0d0827a8387 0x30860d1827e983f)) (q (w 0x1d0c39f86fb162a 0x101c20185a69847 0x325bccb79184b 0x1852031c06300da) (w 0x7404f406d8f96 0x6a4143401d8142 0x30a62e9869a984f 0x622615c5530931))))) (q (q (q (q (w 0x18042d44c2d83ce 0x30be34b86550d7a 0x1a7c2d984910b69 0x30ce15a86949863) (w 0xf6261ac41d0735 0x30e628e8c378a26 0x3a261dc15117c1 0x19ea61ec0050e2a)) (q (w 0x12f433d4c3f8dc2 0x56c21d8568897b 0x28560ab8a149883 0x15e2621c2f50641) (w 0x180c4904c45888e 0x31262ea863c988f 0x1b4447982d514e1 0x2c261848b0894e3))) (q (q (w 0x2e625f6c34b17d9 0x18645e34c4b8baa 0x31361a583b0978f 0x127c2a680430735) (w 0x10455c4c4f893a 0x2ae62f586528083 0x266a625c2b51895 0x3dc24e4c51856a)) (q (w 0x2c263628b0898a7 0x15a262ac6c50d6d 0x1ac08f4c578872 0x316e363867a98b3) (w 0x2afe16d8abf0595 0x127462ec41b0735 0xddc2d34c5f893e 0x23cc19d4c618c0a)))) (q (q (q (w 0x47a632cae918c7 0x2f52633c119007e 0x1dbc1ab4bd58cfa 0x2a1c4724c698dde) (w 0xbb406c8285033a 0x171c4768a879556 0x2642da4c6b86f6 0x17345f640998b66)) (q (w 0x2b1e1118ac697db 0x1bf2636c1e70bc9 0x1f6c637c0dd01c2 0x104a638c78507a2) (w 0x18241ba84138822 0x31d61a5859298e7 0x194a63bc05d1575 0x1745324c7988b6))) (q (q (w 0x15f42de859094cb 0x13bc29a856498f7 0xae45b4832498fb 0x36c0d08b1c98ff) (w 0x255a58ec28104fa 0x32061a0833b0542 0x47a641c0fd0939 0x27543544c8580de)) (q (w 0x116c255857093ab 0x32261b1847e990f 0x1b64645c4610aed 0x188c1c685b2991b) (w 0x32460ca8270991f 0x1aea044c08911fd 0xec2649c61f0aa2 0xb7c34e4c95809e)))))) (q (q (q (q (q (w 0x32661298992992f 0x9c264dc07b0235 0x2fec5fe4c819902 0x3276396818a97fb) (w 0x127a226c44d0af1 0x45220dc49d0836 0xad41904c9f80ea 0x328e30085a69943)) (q (w 0x19ea652c2a10d71 0x15da653c4c50dc6 0x12c24e4ca982e6 0x139c0974cab8932) (w 0x32b6024849e89cf 0x24ba657c05d0221 0x5e42ba4cb18a76 0x96c3304cb38dba))) (q (q (w 0x32de0a78320996b 0x32e6228835d0781 0x11fa65dc6031251 0x3c40584cbd86c2) (w 0x241c49583d8997f 0x24ae2a78570920f 0x193a660c1530649 0x1c43db4cc3842e)) (q (w 0xe4465c89068f6f 0x17f2033c06701ea 0x152427445fd83fa 0x32e60278116920f) (w 0x13a2662c2f5063d 0x1ec1e34cc78a96 0x274e15c89d29993 0x96c665c2f504f9)))) (q (q (q (w 0x8cc21e863e999b 0x116404380a2999f 0x334e224865099a3 0x165a66ac0810281) (w 0x187c3284cd78306 0x336e1cd849899b3 0x11ea66ec16b0289 0x116c1e44cdf89f6)) (q (w 0x338e0d781c499c3 0xa12672c20d0c29 0xa7434e4ce78612 0x33ae299857299d3) (w 0x130c676c07b0239 0x33c60f881c899df 0x2c2679c5511755 0x4941514127824e))) (q (q (w 0x2fec1fb837099eb 0x112c6034371877e 0x9fa1fbc6cd07a6 0x29c4ee4c079206) (w 0x9ec60f827f05de 0x33e610c862a99ef 0x123249cc23b1271 0x10c1cf4cfb88ce)) (q (w 0x33f61df83c9083a 0x33fe1f484d307a1 0x25122ddc6190b75 0x692680c2f905f6) (w 0x340e2d385ab041a 0xeb2682c5d50b1d 0x176c218869307c6 0xecc08685689a0f))))) (q (q (q (q (w 0x31862e28c609a13 0x1ff2685c15f0fc5 0x1b6c34e4d0d82ba 0x34437e4d0f85be) (w 0x13ec5024d11817a 0x241e28a89069a27 0x1146223845107b1 0x34562e385cf11a9)) (q (w 0x9f268bc9630d6d 0x33fa481c0e31206 0x1a5c34a80170dfa 0x19f44cc4d1984de) (w 0x347615e86969a37 0x45408c80770991 0x348664e873e9a3f 0x18a2691c1e70d35))) (q (q (w 0x9ba692c2250846 0x1232691c2bd1a46 0x349e073827f0076 0x2ada694c403070d) (w 0xc1c6134d2b88ce 0x34be275899c9a5b 0xc82698c0fb128d 0x2582699c14f0576)) (q (w 0x248c2454961860e 0x34d630c86b69247 0x1e1a69bc3e50759 0x6340e04d398eae) (w 0x180429986ba9a77 0x34fe0bc833e9a7b 0x350633e853b0d4d 0x15aa6a1c5e30d29)))) (q (q (q (w 0x18644f04d458876 0x23cc5464d478d9e 0x2a366328ae913fa 0x2612574c9a10c29) (w 0x10741cc49858612 0x19408a4c658b6a 0x4242474d4981e6 0x12e625c867a9a97)) (q (w 0x16e2669c61f19a5 0x7226a6c1b10726 0x18646184d4f831e 0xffc0fe85fa9aa3) (w 0x35562618a489aa7 0x46408a807b0991 0x2cda6acc0d91aaf 0x5d419f4b3789f2))) (q (q (w 0x357634186609ab7 0x2e4420186571359 0x3586256867a9abf 0x1a726b1c0f1123d) (w 0x11543294d658be2 0x12cc48f4d678bde 0x35a616f895a923f 0x35ae23f86711691)) (q (w 0xffc2fe4d6d8292 0x35be3608d348bfb 0x35a26b1c4b31ac5 0x130c3d64d698db6) (w 0x2bf63668afc8f5b 0x2e3256cc5bf15b1 0x130c3db4b8d8b7e 0x337616b8cdc8f6f))))))) (q (q (q (q (q (q (w 0x2dd2599c5bd1665 0x141460e4b758b7e 0x35c60058c5e983b 0x2f2a033c4b300cd) (w 0x1b3c5464bcb87be 0x34162e48d04951b 0x2fda5c9c1dd1725 0x15046394bf78462)) (q (w 0x2dae2828b6a98e7 0x2eb25b7c3df16dd 0x14ec4724bad8a0a 0x31ce2148c729ae7) (w 0x35d627684f907a1 0x522059c0bf0165 0x354e34e80bf9aa6 0x9dc37e878b0cc1))) (q (q (w 0x23b41be837b01ca 0xd2c1a684890916 0x9de233847b08ce 0x1ad26bbc46713ad) (w 0x1b346454d798d86 0x11bc06e848c9917 0x13326bec37b1af7 0x35fe2ba857708b6)) (q (w 0x3606148829304f5 0x81c10289b10b51 0x360e032800c9363 0x15f46c2c37b0b4d) (w 0x145429183d89b0f 0x116c25b85709b13 0x363601b85ac9b17 0x1e641be8603091a)))) (q (q (q (w 0x31cc1e887810dfa 0x3742454d8f8cb6 0x1940d681c49b23 0x36561c082e29b27) (w 0x365e3aa87a70a89 0x196c1a385d70b1d 0x394131827e9b33 0x14144f4847a9b37)) (q (w 0x1a5c00c8bb49b3b 0x1c2c0694bb588f6 0x10141d94d9f8dde 0x4626d0c375136e) (w 0x5e408f4da381e2 0xdec1d64da58976 0x36a60aa856a9b4f 0x6fa6d5c5030876))) (q (q (w 0x27fc41f4dad843e 0x36c616489389b5f 0x22626d9c5030d35 0x36d657888cd0b9a) (w 0x2a726dbcc57108d 0x55440c49ab9356 0x10ec44c4db98fc6 0x39c6cf4dbb887e)) (q (w 0x15da6dec0e301ca 0x158a6dfc4550a4a 0x18fa6e0c4d509b6 0xf626e1c203041a) (w 0x6bc5564dc58a96 0x18fc0f08b209b8f 0x136c3c34dc98c76 0x1e1e15c869689b7))))) (q (q (q (q (w 0x9f413d803701d5 0xfc021849a81d7 0x29ae1c78a6a8937 0x372e341853f0d4d) (w 0xe1a6e6c9010d51 0x15044a24dcf8efe 0x17341d64dd18a7e 0x15a41ef85649ba7)) (q (w 0x375e21389449bab 0x69a6ecc2b51339 0x21c26edc6fb0e6e 0x1e826eec86f0b7e) (w 0x10e44484ddf8eae 0x1cfc39a81a49bc3 0x37962a086ac9bc7 0x1ab26f3c4390c7d))) (q (q (w 0x19408e4de98a76 0x37b64c5800d1bd7 0x29ea6f7c15717c1 0x10e45724a7b8596) (w 0x37ce0b7833c9be3 0x37d60d082fb1365 0x326fbc0f90939 0x7c0e04df980e6)) (q (w 0x304411401f838e 0x12bc2bd4dfb8192 0x7ec0a44dfd82f2 0x126c08b4dff83fa) (w 0x1e74286449b81ea 0x136626c8e018ea6 0x23f6137801711f9 0x1ac12080830135)))) (q (q (q (w 0xe6c30c84648483 0x7cc19e4e03882a 0x8344d941f383f6 0x13cc68089451252) (w 0x381615e82ad0a0a 0x182435384050c75 0x173413685949c0f 0xdd42444e098696)) (q (w 0x34443c54e0b8a82 0x9ba706c37b06fa 0xe5c2dc4e0f830e 0x29c6cf4e118362) (w 0x14e429a87849c27 0x385e10386129c2b 0xb8a70cc9630d79 0x33405d8e1b868a))) (q (q (w 0xdf41ba846708f6 0xd8c25f847e9c3b 0x96c071827c9c3f 0x388e6d788ec9c43) (w 0xe1a712c0430731 0x69a713c7850ef6 0x3dc1454e29841a 0x19f429d82769c57)) (q (w 0x31263018c4884ef 0x1d0a716c5dd1289 0xdcc2db4e2f855a 0x38ce0718c069c63) (w 0x286a6e7c6fd1b9d 0x284a146c28d06e6 0x198250dc27f0cbe 0x3942454e3588de)))))) (q (q (q (q (q (w 0x38e6078811a9c6f 0x9ea71dc0f70239 0x2cb45094a0f941e 0x1ec08a4e3d81c6) (w 0x390600b81889c7f 0x390e0f181eb0b21 0x391615382b10e89 0x3122723c8f511c9)) (q (w 0x32ac66d4c498b7a 0xe0c0738aa89c93 0x624396873e9553 0x19fc27986929c97) (w 0x32b60268cac9c9b 0x2512727c04d0735 0x19f434a4e518c0e 0x39562ea8c7a9ca7))) (q (q (w 0xdec2e28d09091d 0x1acc24e4d098872 0xbd465d4e578512 0x396e2778a849cb3) (w 0x3976472865b1b09 0x10e472fc53b0ac5 0x398e21886409cc3 0x308a023c0470735)) (q (w 0x399e0628e65816a 0x31aa734c4fb17d9 0x30b42c74c6b8a76 0x2d41714e6b8b26) (w 0x39be12e826e9cdb 0x14f4738c60d0d4d 0x39d65c686fa9ce7 0x2f0273bc53f05c5)))) (q (q (q (w 0x39ee1a58e7989e6 0xdec236853f0911 0x1e363c684449cfb 0x2e3424380e31a05) (w 0xe0c56c4e7f8afa 0xed41f1856a9d03 0x1545bd4e83885e 0x2ea25bdc23900b6)) (q (w 0x8343a24e8585e2 0x3a2622e85729d0f 0x3a2e33f84d30d25 0x2c62746c10911dd) (w 0x3a3e2b2856909de 0x3a4634082ad0d29 0xe62749c1df1289 0xd2c6824e958096))) (q (q (w 0x8c418f4e978afa 0x3a6e0f0863a9d33 0x5746504e9d8c7e 0x3a8627c856a9d3f) (w 0x3a8e153822b1289 0x38c018802f1435 0x15d422e84cc9d4b 0x1cec3994ea78aee)) (q (w 0x3aae1ef86409d53 0x18ea756c2ed0641 0x3abe2ed869307be 0x3ac620284090759) (w 0x69a759c5d50c75 0x176c31d4ea99d52 0xbc43a14eb59632 0x2e3467d4eb785ee))))) (q (q (q (q (w 0x3aee2338d9c9d73 0x325a75ec02108fd 0xa0264bc6dd0a4e 0x7741374ebf833a) (w 0x3b0e32a85a89d83 0x23ba762c60314ce 0x13fc5ef4d599ab2 0x3b1e108863e97bf)) (q (w 0x1bd2764c53507a1 0xbbc39f4ecb81ce 0x2aa60d18aa89d9b 0x3b3e10482110b51) (w 0x326a075cb1f01d5 0x10941e04b1f8966 0x3b4e0f586409da3 0x46276ac4b319d9))) (q (q (w 0xd2c48b4ed782d6 0xbb40ce89b2922f 0x3b6e06886f49db3 0x3b7620784050c7d) (w 0x384a76fc1590fb9 0x4e418f4ee18072 0x1b0c35c4ee38646 0x3b9e1c1848c9dcb)) (q (w 0x1902774cc6f0dfa 0xc7a775cbad0bb6 0xa5e13282970526 0x624330868f16e9) (w 0x1cbc3af8297058e 0xc9437d82911c86 0x15f40848b8d0646 0x1a3e33788d6858f)))) (q (q (q (w 0x2e161a88b8508f5 0x2482776c4d70cc1 0x15042448eef8816 0x3ae61c18eb89de3) (w 0x1d5e3ab87a10a1d 0x1222287c3cf0a1d 0x19fc34b4ef39a52 0x13b43c24ef589e6)) (q (w 0x12246ea85650806 0xe1a77bc4670ad2 0x1bf43bf83d11cf6 0x3bee2f086949df3) (w 0x3bf61e8835108f5 0x207a77fc2f31639 0x3c06419881d129e 0x145c781c52507b1))) (q (q (w 0x149c6bf8d529e0b 0x3bea6bfc1730dba 0x3c1e29f8d011c86 0x350e3e086811a85) (w 0x2102784c6810d29 0xbd43544f0b82e6 0x3c3e34486609e1b 0xa02788c66f11a1)) (q (w 0x151417a8dcd0b4a 0x10243798dcf0f4e 0x3c4e11986408f4f 0xb1278ac6591b39) (w 0x84417e475d8eba 0x267449088ed0522 0x3c6637d82649e2f 0xf426bfc2df1afd))))))))) (q (q (q (q (q (q (q (q (w 0x14fc2a0867d1d76 0x3c760ae856a9e37 0xe1a77dc2b91df5 0x19bc40a4b6796ce) (w 0x84453b4f1f8ffe 0xe1c2cf86609e43 0x167e1e784d71b96 0x3c224bfc97f0b6d)) (q (w 0xdd41714f098556 0x2b344a84f23869a 0x6d42dc49519d8a 0xc0c18381d8836b) (w 0xb8a792c2891d8b 0xb8e06684f50a0e 0x18ea27ac1770fc5 0xf42283c4030816))) (q (q (w 0x1a0c1e84f27868a 0x1ab4355840b1e53 0x3c8c7068d5c9e57 0x2f4233834b068a) (w 0x29c0668c3c9e5b 0x1a1414886aa9e5f 0x3cce33589e69e63 0x1e6279ac6190b65)) (q (w 0x3cde1ba837b0f02 0x179a79cc7990cc1 0x13cc3c24f3b87d2 0x149c4104f3d8a0a) (w 0xab47374f3f9126 0x143e1e5850e9cdf 0x3d0642585271031 0x232793cf2708f5)))) (q (q (q (w 0xf9434d408d841e 0x3d0e335884a841f 0x198270ec67f1c39 0x3b827a2c27b0532) (w 0x23bc23d84890032 0x19bc4314ee188ce 0x1b0c36088c29e8f 0x3d2e33588429e93)) (q (w 0x3c8a7a6c3b306ad 0x21127a7c34506fa 0x2c27a8c6c116ba 0xf943204a35946a) (w 0x1d5c1f48eaa9ea7 0xf42755cedd09a6 0x2c827a9cb191ea6 0x1b744644b2187ca))) (q (q (w 0x3d5e29385749eab 0x3d6636286c31101 0x3d567ac8f551119 0x1e6a7acc0e50919) (w 0x16b43c586610532 0x123214cc25b1366 0xf4438a840901d2 0x3442338d11000a)) (q (w 0x180c79c4005817a 0x19cc46847158d42 0x213c5af88508f37 0x2ec1714f3990c6) (w 0x21443628f3885c7 0x18946bc4f3990c6 0x2c8e0728b229eb7 0xcea7aec0110769))))) (q (q (q (q (w 0xc82538c17914e2 0x19827afc13d0276 0x9847a24f6184c2 0xf441ee856a9e8b) (w 0x646cf86fd02ae 0x3d960538c3c9ec7 0x34a7b0c6811ec1 0x2b943888ab7014e)) (q (w 0x1ff27b3c01907a2 0x2d844614f69918a 0x5e44134f6b90da 0x36455b4f6d82d6) (w 0x3dc611383369edf 0x2db43c38ebb1289 0x3dd633988be9ee7 0x1d0a7bbc1630649))) (q (q (w 0x29fc34d4f7985e6 0x23227becb0b1ef7 0x21ca7b5c8811ed6 0x390c1614f7f8c32) (w 0x3e0e36788469f03 0x38627c2c2d70675 0x9c41708a01158e 0x215c464886d104e)) (q (w 0x3e266808d969f0f 0x3d5a79ccf3910c1 0x3ba41e84f578986 0x11ec05b83511f17) (w 0x23527c6c467018e 0x3e3e438888516c2 0x2d0c34d81e30311 0x3e2c4224f918baa)))) (q (q (q (w 0x371c1aa8351016e 0x20e4425883719be 0x14d429c84670ffa 0x16427c5c4811b5e) (w 0x1a5c0c4863f0bca 0x3e040e582050422 0x197413082ff0abe 0x1cb43b587610cb2)) (q (w 0xf4469382810222 0x389c01d80310f0a 0x11ec7c68a1306a2 0x38c06180c713ae) (w 0x14e429a8f8b0ffa 0x24223b0c26708ce 0xd446cb8409081e 0x3e127c5c46708f6))) (q (q (w 0x20e43688b291e16 0x212c7808eb31ed6 0x1aea759c0c301b2 0x3c065948dc71efe) (w 0x10142078eb30919 0x11ec1a88d970812 0x692759c53308ce 0x1bec78c8737039e)) (q (w 0x15f448485a90706 0x8347408f18834b 0x1f4c0d28615039e 0x198406380ab1dd2) (w 0x1982740c57d08ce 0x3a020d2c57d034a 0x27c44634f7f84ce 0x3e1659486bb0da2)))))) (q (q (q (q (q (w 0x18047c289f11115 0x198406380ab034a 0x99c7bf857d08ce 0x20e43688f00834b) (w 0x212a780cf6b1f1e 0x6947808f6b93e2 0x14cc75983cf09ba 0x6963b087fd109a)) (q (w 0x2c743a182751e41 0x1d647c086990bc2 0x198437786fb04c2 0x1a66071857d0706) (w 0x3ace36886cf1185 0x3acc19f8db10675 0x444140814b05da 0x1a6477c8ea50076))) (q (q (w 0x31c07182671096 0xd4405b80c31426 0x3dac41c846708f6 0x10246cb84dd109a) (w 0x1ff423d8a1306a2 0x6962338761034a 0x33405d83830de9 0x119c5b58785091a)) (q (w 0xb5c0b9893c8d33 0x36c6136869a8ec3 0x1ff4759c0c91069 0x200a0d2c1a51e03) (w 0x8ec1654f218192 0x278460088449ed7 0x263c4c18d47033a 0x1b3c129883b00f6)))) (q (q (q (w 0x212c2c08e69108e 0x1cb47c8884a9803 0x11ec1aa83511c2a 0x69413384671802) (w 0x3da454688469803 0x17547be4d47820e 0x30046a3884b1efb 0x96c6934c01834a)) (q (w 0xcfc37a8b291a8f 0x20641a8816b1c2a 0x33c06880bd19be 0x211c12988351096) (w 0x3e427bfc4671f06 0x212c2ea8b431b62 0xd541a88e150e5a 0x6942338f7f08f6))) (q (q (w 0x275c41d43559802 0x41c7b488411aaa 0x20e40d2835508ce 0xd566a38d10834b) (w 0x23ca0d2c1a51099 0xcfc1a08c0185aa 0x91c4fe8c629eff 0x2c2a7bfcf7f0476)) (q (w 0x1ec6704b0b9b62 0x46c1b98a4c9b63 0x2936261807b15ba 0x37c62b58b371be1) (w 0x6947c0c6731085 0x3c2e78588189f07 0x27f27c2c6d11efd 0x91c4794f8f8352))))) (q (q (q (q (w 0x3c027c8c33b0682 0x14c1d94f839f06 0x34447a7816100a7 0x3bac7a98ae50e4e) (w 0x3bae05e80cf0032 0x351c7c9cd2311f9 0xcfc1528b2904b6 0x2f440c816b0682)) (q (w 0x119c41a884b019e 0x259c0678f6c9f2b 0x1b3c1298f949f2f 0x6947c18f81108e) (w 0x370c156873e9f2b 0x351c4d986f511fa 0xcdc1768b2904b6 0x212c775822716d2))) (q (q (w 0x646f8814b020e 0x3e6605e846708f6 0x1c9c116c22d02c1 0x1a041f283d1128a) (w 0x3bac34b869b16d2 0x119c23d80191be2 0x3e64152884b019e 0x37c42af8835020e)) (q (w 0x14e429a847b0032 0x6947c18f8108ce 0x1b444204b699f2a 0xecc4934eeb9f22) (w 0x36408c8115009e 0x365c2048405091a 0x1a5c34d84dd07ca 0x119c77582a508f6)))) (q (q (q (w 0x3e045b48f971096 0x165a0d2cf83034a 0x25125b4c1910bda 0xb41d94eeb9a46) (w 0x6960d2884c9f07 0x8b6391822d0e7d 0x15120d2c1a51071 0x20d27cac3cb079a)) (q (w 0x344477e4f998cde 0x3e6406488011a8e 0x14d43628b5f08ce 0x3bf629981a50a72) (w 0x33c4058d7f0ff5 0x12042398f990192 0x3bf42c085330cee 0x35fc4194efd834a))) (q (q (w 0x232440b84730186 0x12042c08efd13fe 0x3bf60d285330cee 0xb647cdcc911085) (w 0x3bf43fe80c9106a 0xc9c7c84efd834a 0x3e764b383278d8a 0x33c193c933064d)) (q (w 0x3bf47cfc66f106a 0x6440e44fa1834a 0x51415089389f47 0xb7c29389930676) (w 0x3d547a380cf1066 0x24e24c9c8c902f2 0xd0419d8f478606 0x40c49c8b069eab))))))) (q (q (q (q (q (q (w 0x264a583cf55059a 0x69477e8fa113fe 0x190c6a941a59072 0x15dc34e866b1af2) (w 0x3bf606488009327 0x119c1aa4fa1909e 0x1bd40738b6286ab 0x3e961798b230646)) (q (w 0x2bac7d3cc7f0e85 0x18840ec8cfd051e 0x1bb41a18ba10d7a 0x1d127d4c3170cee) (w 0x1bd40ef8d2704c2 0xbb459183230642 0xf443c08fa51f52 0x10941ee855f1c2a))) (q (q (w 0x14e42ac85330902 0x3ea6233847b0a6a 0x201403c845f0791 0x20340af89d70fbe) (w 0x11ec1a18f1d0ad6 0x225c53b8ae49f57 0xf241d186011f5b 0x6bc0dd848d0d7a)) (q (w 0x258c14380d9033a 0xf747d4883715ae 0x19cc0c68fab084a 0x14d429c853304e2) (w 0x119c23d80190686 0x120426583170dda 0x6ee2ac84730cee 0x20041e48c6f144d)))) (q (q (q (w 0x2d52513c34313ce 0x31fc1178aeb0742 0xc9419082ef0e86 0xf743c080191f4a) (w 0x3eb27d4c46708f6 0x1af41d1860119fa 0x6740d780d9091a 0xd0c24082870512)) (q (w 0x289c75683dd084a 0x157c70a83d11f52 0x3eac152842507ba 0x14cc78086730376) (w 0x11ec00c85350a72 0xc5c376862f08ce 0x11cc33b84810996 0x2db47d341bb8ab2))) (q (q (w 0x3d8a513cfa50997 0xdcc24680a701ce 0x132c575807b0786 0x119c33988371f4a) (w 0x99c08380190686 0x3e965b88d029d5b 0x21141b9857d091a 0x20ec03d830d0786)) (q (w 0x3ab41398f8113ae 0x157c70a87810e6a 0x14d429c842507ba 0x6ec233847b0686) (w 0x2e3e03a8b8e9d5b 0x3e061a187e713ce 0x198434485e10d35 0x69c2d187431ece))))) (q (q (q (q (w 0x366c17982ef0632 0x34c00182631646 0x38543c0870d0e6a 0x55c00c85350a72) (w 0x1fbc5c7889484c7 0x2e3e1a18351068a 0x1d40c980810051 0x3e046a48d0b001a)) (q (w 0x34c05282631032 0xdcc5c78e150e1a 0x19cc6ab80d9091a 0x15ac0a5815702be) (w 0x120423982671d5a 0x119c23d80190686 0xc5c2ac86770dda 0x2e3e0d281bb020e))) (q (q (w 0x348c396858d0315 0xf9432c8e1504de 0x3ab615a869b0d2e 0x132c19282050641) (w 0x20d442582b50997 0x14e41ee855f0f02 0x3d9e233847b0a6a 0x98e6de82630919)) (q (w 0x14e41e8883706aa 0x119c23d80190a6a 0x1a6a7c0c157020e 0x213c43b8fa7856a) (w 0x1a6c18c89009f53 0x21846de89019d76 0x119c23d83e50032 0x3eac7d3884a9f57)))) (q (q (q (w 0x11ec7c083e51f52 0x21127c0c15708ce 0xc3406c80051dce 0x3e9c03a8d1f07ca) (w 0x9cc41a884b1a16 0x3d9c2b5814b1f02 0x14d42408473171e 0x156433b846708f6)) (q (w 0x6ee0d281bb020e 0x1232131c15704c5 0x31bc08886fd0062 0x2e3e233815d016e) (w 0xf7478e86731019 0x2e3c3fe4ee786a2 0x14d429c8ee707a2 0x694233847b0032))) (q (q (w 0x64513884a9dcf 0x20dc131846708f6 0x14d429c8e150f02 0x694233847b0032) (w 0x98e773810704ce 0x24027b3c67310dd 0x2406233847b07ca 0x355c06c8f670f36)) (q (w 0xd441ee856b0296 0x19dc240847304c6 0x119c0d2847b0ab2 0x6344c042639dce) (w 0x20ec423807b177a 0x212c42189d71efa 0x119c77382630ce6 0x9ba0ddc1bb0a66)))))) (q (q (q (q (q (w 0x3ab442542638cb2 0x11ec00c81bb106a 0xf420ddc1a508ce 0x6478e8b8f07ba) (w 0x36ba4c0c46708f6 0x1ff20ddc4810376 0x365c20488371426 0x373a756c4670376)) (q (w 0x3a941d38bb51dfe 0x12343c38b6d08f6 0x3be442143a788ce 0xc64140803b163a) (w 0x1ff405b83a70222 0x65441b8dbd091a 0x1e1c15282bb04e2 0x6413381a50d2e))) (q (q (w 0x13741e7846708f6 0x21ca1d3c84b1d5a 0x16047be89e7149a 0x119c23d886d1ece) (w 0x355403a87e8963b 0x17c6ab81151b42 0x1c0426581530296 0x39c15d86ef0df6)) (q (w 0x123406c80a71b7a 0x19dc24084730812 0x119c23d801904ce 0xbcc14044cb820e) (w 0x367c385803b0df2 0x1d143c54ead81a6 0x198417985850b46 0x3ab40558b231b36)))) (q (q (q (w 0x1e1c15d8dbd091a 0x365c26e8e8b1dea 0x6945b68b1d0996 0x11ec00c82670376) (w 0xe9c425810708ce 0x1ea43d58a26874f 0xaec6de85451202 0xf341e580190d36)) (q (w 0x1e6c233847b07ca 0x11ec1a882671ece 0x6ec0d283a708ce 0x16342cb886e874f) (w 0x1a5c32c826f0306 0x213c7d482b50ba6 0x6941d3847b0686 0x163447e43cb88ce))) (q (q (w 0x3e9c15a8d2304de 0x11ec05e8d4704b6 0xf2c41a84cb88ce 0xc7a1e5c1a5074e) (w 0x1e6e13788fd03ba 0x1cfc33081a10f31 0x1e6c15382b10d12 0x2bac2c0829904f2)) (q (w 0x103c24680d919de 0x231c2338d970812 0x96c7ca86fb0dea 0x168c0d342998f5e) (w 0x9f413f82f30f53 0x2b5430a4901890e 0x9e419285ad02c6 0x23f43cd81dd03ce))))) (q (q (q (q (w 0x1d0a513c25b04de 0x289c56ac2a70562 0x22742c08799183e 0x123406c8cef15d6) (w 0xf3c26e86611202 0x5b439187370532 0x20c43e986f50df6 0xd546a3825b102a)) (q (w 0x231c06480cf017a 0x6ec1e5887710c2 0x6941d3847b0032 0x7ec63c429988ce) (w 0x2ef40c6824b04e2 0x3df440288110d9a 0x202c40b880d13ae 0x3e2c42243a78ce6))) (q (q (w 0x25e43ba83b306ae 0x123406c8c6f0216 0x6ec6cb8409080a 0xa64233847b0032) (w 0x180431d88cc8797 0x6345de8e190d9a 0x22fc34d82a504e2 0xd441ee83e511a6)) (q (w 0x14cc33983a70796 0xa64233847b0376 0x340798ad68797 0x3e1c0528193031a) (w 0x23041c186990dea 0x9cc449807b061a 0x289e23389d704ce 0x130c575c07b0789)))) (q (q (q (w 0x2c76233847b0686 0x352400688e91779 0x34c41080a502da 0x225a756c10704ce) (w 0x1b34756869916ba 0x1c445138b1d1132 0x102424383d10f0a 0x640dd853306e6)) (q (w 0x119c4eb83cb08f6 0x235234cc2991efa 0x2b644608897149a 0x3644bc828b033a) (w 0xf2c0dd8699091a 0xa647be846713ae 0x227c52688dc8d33 0x275c7be86991192))) (q (q (w 0x210c1e581bb08ce 0x5b46aa46998ce6 0x19cc44a8829144f 0xf9434d82bb1eea) (w 0xf2c34c8351068a 0x119c0d2847b0376 0xc6418e82128797 0xec01880350222)) (q (w 0x1f3439f848d0c22 0x198478c873d01c2 0x2db47be8e810b0a 0x99c233847b0032) (w 0x210c05b87870d2e 0x19cc1398467074e 0x20ec5f68842863b 0x2064420816d1aaa)))))))) (q (q (q (q (q (q (q (w 0x1a5c15d8673063a 0xf2c1e784dd1d16 0x69414c81bb0a66 0x202c0648856863b) (w 0xf2e18e8f00874f 0x1634308c2630d2d 0x1cf67d382b50d33 0x5b442e8af91335)) (q (w 0x215c4f18d55149a 0x1cf639e858108ce 0x3d32526c31d1069 0x1234397802d0ee6) (w 0x9bc20484050316 0x1432c8d971a46 0xad41f286971dea 0x41c39e8a4d1f4e))) (q (q (w 0x11ec00c831d0796 0x9cc0dd81a508ce 0x2b720ddc84b0532 0x260214cc4c300f6) (w 0x284a18ec5390a6a 0x19bc0dd43cb8812 0x24041778f0e8e7b 0xc0558b23091a)) (q (w 0x12324c0c0d31b7a 0x130c6d84a4d86fa 0x2c762be859295f3 0x217640880c910b9) (w 0x27643fd80cf0ffd 0x3a06064880c9b63 0x2602756c73d1e01 0xf44386873506aa)))) (q (q (q (w 0x14e42338e150f02 0xd4442149818a6a 0x6434581311302 0x20dc083846708f6) (w 0x3b9e0d281bb1d5a 0x109424683730785 0x3d8c2b5807b01ce 0xd540ab80bb13c6)) (q (w 0x1a2c1a883d11302 0x11ec00c83430376 0x3ab408384670e7a 0x26060d285350a72) (w 0x260442c80cf1051 0x260639e88371dce 0x26064c0866b0375 0x278c361816d1ead))) (q (q (w 0x2d7446049e390ae 0x3b9e06c8cef1186 0x1024207848d1212 0x123277ccf490a66) (w 0x1984480857d1dce 0x3d2477c8d9709ba 0x3d1439f49018a66 0x8ac1188585034e)) (q (w 0x103c76e863b1212 0x18f2773c409080a 0xbcc11589b3041a 0x9bc15382b10e7e) (w 0x137433085850b12 0x3b9e12d8ee71b2e 0x10242078909034d 0x1a246cb81cf1e8a))))) (q (q (q (q (w 0x73e39b866109ba 0x24044498f3f1325 0x9bc1528ee71e92 0x14cc4eb81cf0b12) (w 0x1bd409881bb0d16 0x1cdc1aa87af1f2a 0x11ec00c8d470df6 0x96c4b68467017a)) (q (w 0x3ab44c081a5106e 0x11ec29989e31086 0x6ec75684670e7a 0x294441a41cf9302) (w 0x20d20e7c73d039e 0x180435d44dd8e7a 0x24060738a4c8d13 0x73a4c0c96d1031))) (q (q (w 0x73e42681bb0cd6 0x3d2a4f1cf51108d 0x18046c64a4d86a2 0x1b041c186b5091a) (w 0x2934002884713c6 0x14d41398533106a 0x293618e846708f6 0x363640c81690fc5)) (q (w 0x3ab60a5856b087e 0xc32773c963050d 0x20ec4228ef980f6 0x3bfe23389d71d72) (w 0x1324787c075023d 0xd5c6f883a11a16 0x385400287711dfe 0x9cc33b848108e6)))) (q (q (q (w 0xc7429a85390ab2 0x3ab4233847b0032 0xa0c0e34005819e 0x18041138d1f0d7a) (w 0x18ec3208d0b00f6 0xd141f28b371076 0x33c756800507ba 0x11ec7808a4d106a)) (q (w 0x119c24084730ab2 0x3592002c5330cee 0x2174293896305a6 0x1ae41878db1074e) (w 0x5c43f2431d9e92 0x1ffc1698edf1326 0x1f7a3f2c6c30a4e 0x264c0a581710fba))) (q (q (w 0xc3c3f280c905a6 0x149c36186b905da 0xc7618e8db1074e 0x3d043f2c2d31325) (w 0xc3c34589811032 0x33c42086c30d72 0x14cc002831d09ba 0x73c39e81bb034a)) (q (w 0x31c5c74005909a 0x6ee337884a834b 0xc7600281cf89f6 0x10243fe8a21106d) (w 0x1428284d31b2e 0x137618e866f1096 0x1cf64638d551139 0x134c6cb85050375)))))) (q (q (q (q (q (w 0x20ea4c9c31d000a 0x355408a804f1b42 0x19dc24084731aae 0x102467d80d91302) (w 0x137626e831d1326 0x1426e85090375 0x264e12a81c689bb 0x25e40ce85ad1089)) (q (w 0x103c67d80d90516 0x14142698d970812 0x36467d4a4d800a 0x258c500894c971f) (w 0xc74526494d861e 0x130c08d431d89ba 0xc740dd44dd80f6 0x2afc7c8431d906a))) (q (q (w 0x1b0c3f24a4d8da2 0x14602881108fcb 0x1b0c35c830f0fc9 0x1427d8840861f) (w 0x8fc12581d8957f 0x347e4fa831c847f 0x24d44258b091071 0x3d2c75c89e29613)) (q (w 0xa44108830093c7 0x8cc3ee83250c7e 0x5a442587e313c6 0xc840ed8ea28603) (w 0xa1c17689630646 0x38fc41d4d65835e 0xe0c24683ad01b2 0x212c4f18d65108a)))) (q (q (q (w 0x156c2338b090602 0x20dc23c876b0aba 0x35d427c83551a22 0x347c27e84d30a72) (w 0x14cc002831d157e 0xc0600284fd1032 0xc9e4188327103d 0x1eba180c3011081)) (q (w 0x278e26985451a22 0x278c28783550f49 0x20e2287c4671a8e 0x5cc52649e3949a) (w 0x2c26067831c957f 0x35960bc816d103d 0x26026d0cced10f5 0x3ac44334df18ab2))) (q (q (w 0x123406c847919de 0x134c2338d970812 0xc0468f8df10ab2 0x21da71fc0050a0a) (w 0x3d6c4384ea39e66 0x3a8c1d6837b0fca 0x15dc261842510ce 0x38fc43b86c30aea)) (q (w 0x347c6f884eb0a66 0x20ea3f2c0050602 0x36423c8cef1d62 0x119c6cb8409091a) (w 0x347c6f8855909a6 0x38fe00285050602 0x1f9471f830f1095 0x347c6f884eb0a66))))) (q (q (q (q (w 0x2c2440c80050602 0x1f964bc8844861f 0x252584cb971731 0x198268fc1e503ba) (w 0x38fc28747a98f52 0xc3c1808559000a 0x213418e80cf063a 0xc062be8d02800b)) (q (w 0x321403d89910239 0x3644a78838861f 0xe47468c3c863b 0x11ec24485650032) (w 0x143e23388ef014e 0x8ec1298dc70c51 0xb7c62a83390842 0x218440d83090d8a))) (q (q (w 0x73c79c884f10a2 0x73e28784fb09fa 0x6942b484031ae9 0x73c2448f1f02ba) (w 0x14233850f09f6 0x73e0688f64834b 0x119c244850f8072 0x6944c8c8ef109f)) (q (w 0x6960d280c9000a 0x1ff4681c0e311dd 0x15940ab8ee09be3 0x146f881a49c7f) (w 0xc063998300834b 0x355a746c41d0d69 0x11cc751c5650296 0x3642ac86770902)))) (q (q (q (w 0x17c447c4ead91de 0x3644998d5691f3 0x19dc240847311de 0x69475684fd0ab2) (w 0x7b275cc839000a 0xac42ec81870462 0x1f433086870e7e 0x1c142218c1f0afa)) (q (w 0x1e546e783d104b6 0xe8c4c886f518d2 0x6468883dd0806 0x38fc0ab815f014e) (w 0xe42b2856308f6 0x1f647784670912 0x23e20f6c94d0511 0x3e6442543a38d82))) (q (q (w 0x41c03e84fb0d0f 0x1c160d28eb9000a 0x8ac18d81a71365 0x13ec42547958c7e) (w 0x1475c807d11f3 0x213a71fc1a5020e 0x3b646b7484f820e 0x239c42388450b76)) (q (w 0xdcc4278d111aea 0x119c24488ef0072 0x1475c807d0e0a 0x16ee71f81a5020e) (w 0x69408389910e09 0x102c3ca484f800a 0x2c6477b873311ce 0x344437a86f31aea))))))) (q (q (q (q (q (q (w 0x16ec42780e501a2 0x1224477803909da 0x3ae403e870508ce 0x1f60d28107000a) (w 0x20020d2cf7510ad 0xc7441b45bb94ba 0x37c418ec00511de 0x3e146ab4705800a)) (q (w 0x231433b848108e6 0x1c1447780d91072 0x214a3cac00500fa 0x355434b84891c3a) (w 0x3e44152850908ce 0x293436888611036 0x259c42888571f3a 0x1f400287050f2a))) (q (q (w 0x20dc0f688188e0b 0x1e5647780d903db 0xe43ca80c31ec9 0x119c23d80190912) (w 0x7b23cac00511de 0x6ec47780d90a12 0x37c441a80050f2a 0x41c79741ed800a)) (q (w 0x3b8c101827a8f2b 0x178439f879505e6 0x196433f8f2318d2 0x1bd434d869707ca) (w 0x29c77080cd0576 0xe4083847b16da 0x1e5647784670912 0x213e413896d1aad)))) (q (q (q (w 0x214633b848108e6 0x20ec1bd8f351089 0x36426e8373108e 0x1d433987ee90af) (w 0x259c55d883a92cf 0x384c00b8857153e 0x142401c810708f2 0x36408a804f09ba)) (q (w 0x250242bc5091302 0x215c4284967844e 0x23bc233848901b2 0x1e5641a87950a12) (w 0x214641d89d71085 0x6ea42bc3730911 0x1f438281ed0f2a 0xdd417141ed800a))) (q (q (w 0x7b60f688348e0b 0x73a3cac07d1081 0x2547bb496d820e 0x23f403081e503ba) (w 0x2c24201840d06ea 0x132c13784791e7a 0x1c0c390896d04b6 0x29c06886f30dea)) (q (w 0x41c23380cf056a 0xac470741e58072 0x23f41538742881b 0xe406481ce8997) (w 0x23bc233848912db 0x29360f680051323 0x293252ec91b1089 0x1982526c0051be2))))) (q (q (q (q (w 0x275c7a78e0d0cfe 0x20ec1ba8f3d08f6 0x1bd406c848919de 0xc7412d8d4711de) (w 0x34405e800508ce 0x29340f680cf1aca 0x35944f1431d8f2a 0x7b4067831d064e)) (q (w 0x11ea18eca4d0f2a 0x5dc3f043279e7a 0x2540b149e382da 0x143e083850e82c7) (w 0x35ba22bc45707b1 0x7640a28d530542 0xbbc4d94b0985a6 0x354a706c1a70e86))) (q (q (w 0xb4c584869d0be2 0x210c2068e0d0402 0x1b0c12d88450cd6 0x212c41d837b0a4e) (w 0x34437987330df6 0x79467780bd0072 0x1224287898101b2 0xc74477879508ce)) (q (w 0x1f40f680cf000a 0x7b40678819149a 0x8ac1914005909a 0x8240d3407d85e6) (w 0x7b66cd8b2303cb 0x3754637840307a1 0x4240638569164e 0x14ec47787fd0a76)))) (q (q (q (w 0xc762338005135a 0x17842c28b650585 0x11ec4dc899d06ae 0x2bc006450f8cfa) (w 0x514138818d1e4a 0xa1a3cac2d711d6 0x1e5440c4a4d835e 0xdf441b850f09d6)) (q (w 0x1d7c3b786f50056 0x119c3c087530f0a 0x2dc75d85410a7e 0x1ff40618f0b018e) (w 0xc76002831d0cfa 0x1234287cc6f1e35 0x119c3fe80c7063a 0x3e6a18ec839000a))) (q (q (w 0x19cc414479585ae 0x19741408f070f2a 0x31c37e8d270076 0x38c0618a13016e) (w 0xc7478d84670ffa 0x1433e8ebb0a82 0x3c1c33988828f2b 0x349c01d865d0502)) (q (w 0x284c05b80c70dfa 0x3c6c3ca880301c6 0x3aec2a08467063a 0x6ec41a80050cfa) (w 0xbec3d4431d906a 0x1e5613e827f0d46 0x1bd43b28f3d1e2d 0xe405387fd018e)))))) (q (q (q (q (q (w 0x19f4353840b11de 0x37c423380050912 0xc7641a831d0376 0x211c3b0c6e50ec1) (w 0xd2c2848a9f1032 0x3554421883b10a2 0x9c464881831082 0x20623d4c8c508ce)) (q (w 0x1ea415282d714f2 0x1ea60dd80050a76 0x2c2617186fd1e4d 0xc725b2cf370cc1) (w 0x2ec58447a98f52 0x1ea441c40bb819a 0x13f449947a9906a 0x263a584c8c51d5a))) (q (q (w 0x2c2418e4d53835a 0x15646ac4b098f52 0x383633b848108e6 0x384e13881bd066d) (w 0xdec3c08abb1791 0x24fc3f084f308f2 0xa9416b8a79133a 0x1d420582111c26)) (q (w 0x4642448921009e 0xbb406c8ebb022a 0x119c33e88ed11de 0x1ea45848e0d000a) (w 0x20d441c81bb063a 0x1c141188eaa863b 0xd4c1c3861308f6 0x1cec3be87d31e36)))) (q (q (q (w 0x1cdc39c87550de6 0x98401d81a70e66 0x9f414085a5041a 0x1ea6233848d1b9a) (w 0x24fe1a680110761 0x3d7255dc34d1c35 0xd4c1c386130862 0x1d54379877d0fa6)) (q (w 0x69c39987370e72 0x1a0c20585a5041a 0x24b407286ad141e 0x119c244803905ea) (w 0x1bf21a9c00511de 0x992496c0b7018e 0x26e42c286610156 0x6423c8ae516da))) (q (q (w 0x30b22c2c7810cfa 0x15f42c9858f002e 0x16da584c80d101e 0x21140d7828713da) (w 0xdcc496838313db 0x119c2468f1b0cfa 0x2f263fe8005106e 0x6ea616c9790d1d)) (q (w 0x24b478d4bc99792 0x21da706c0e1000a 0x20047068e138cde 0x1cc45844e0d9792) (w 0x119c78d85851613 0xc7475d85410a7e 0x143a70dc0050cfa 0x1470d850f818e))))) (q (q (q (q (w 0x2f2406c89790ce6 0xd2c5844e1b9c1a 0x143c002880d1e36 0x25e433980051c36) (w 0x143e7068bc901b2 0x198419082930e81 0x15f439986a50d42 0x3c443478e7f1212)) (q (w 0x37424384670212 0x19cc4bc850f0ffa 0xc745e480d91c1a 0x14ec3d4450f800a) (w 0xbd459185410a7e 0x38c3fe4741800a 0x143e287831d0e82 0x178c3d4c60b0d51))) (q (q (w 0x3dcc4dc834b1d6e 0x119c23c85850f0e 0x19f475d87810f8e 0x21b46aa88668b0b) (w 0x6946aa88948f0f 0xc0558b669613 0x5c58e838696cf 0x2c245b380d30002)) (q (w 0x20da584c1070ce6 0xdcc5848ab713da 0x1d543bc867d091a 0x14ec4c0853f0a82) (w 0x3a400080d293db 0x11ec28489ed014e 0x150429f84670b0a 0x1c5c388867d1d76)))) (q (q (q (w 0xc7428781071e36 0x355444b40d3800a 0x249c54d45859182 0x25e4077800d1076) (w 0x16164c08d490b0a 0xec238bcd551075 0x27b61be848d005a 0x355a069c0d30375)) (q (w 0x334584c9810e2e 0x2d9e33b848108e6 0x119c49f80bb1b79 0x137445f40bb81ce) (w 0x11ec1a88673112a 0x1bf46de83d105c6 0x39c06c846716ce 0x2ec17a8b230a76))) (q (q (w 0x34c18e8741090e 0x1429f85410a1e 0x1c4c79e8bb48177 0x19f447680e905ee) (w 0x119c24480391706 0x6ec069c00511de 0x119c70588ef014e 0xc7405d8107000a)) (q (w 0x19f42798b648377 0xe0406942e388ce 0x1e1c33785850e7a 0xe461e80cd1302) (w 0x29c08384670912 0xc7405d81bb11de 0x3bdc38980e8819b 0x3342ac8d570296)))))))))) (q (q (q (w 0x19dc2408473014e 0x119c244803901b2 0x33608380bb11de 0xf44074c0c718dd) (w 0x19f475d80d309e6 0x23bc23380a708f6 0x30b441b40d3800a 0x25e440741bb81b2)) (q (w 0x34c0dd450f9002 0x382c24488ef06f6 0x35720ddc00508ce 0x31bc78c85858f16) (w 0x3741a6834b1e9e 0x2e0c1bd850f0376 0x119c244803901b2 0x1418e80bb11de))) (q (q (w 0x102c06940dd819a 0x1423384891242 0x167c5a9858e81a7 0xe0416387bd0afa) (w 0x1a3c78c8f110efe 0x25e406380c3125a 0x3645c186730ffa 0x29c23d84890072)) (q (w 0x2e120ddc8ef08ce 0x6ec70942c78afa 0x34c00280dd019a 0x2ed2066c31d0176) (w 0x23b417b80a708f2 0x122401c8b830cfa 0x1418e88ef08ce 0x1a7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,567520080482197589),(14,7674638256168252850309),(15,11812520069),(32,15503270023),(34,13825794191),(35,1035941177416278159),(40,144128933447737351),(41,3837283095438648549383),(49,9799082121),(51,8449622213886123122823),(54,14462814868921438027822),(62,508942495712141344),(68,66498963782546637051805829),(70,1216014784571498502),(76,136905171460193),(78,7674552683927042113669),(86,1270064574820999191),(89,222653050986502),(93,54708357918054401754964020),(95,72544293960510362747142301),(102,448170868064665629278993825844),(105,309521583664734564788336107572),(109,34088551653395),(116,1842020082054799383),(117,212944427136656475319624056836),(118,3173083187703512612868),(127,117657945956485),(128,117659959230615),(129,139101174472878),(147,120407060562067),(177,47854155157663836598005195489648148488),(210,123152013983796),(217,132506654793903),(218,127006882062471),(225,96768164659209),(231,3136189716049170718726),(232,220455974060076),(235,1135011022027219100),(242,1324114369768120326),(246,10847144930335655092230),(249,9445800424966601416864),(261,30239925592079),(263,563000536124137532),(278,8032113996839893140672429026410520),(287,16174760113),(288,477901076598062975933941399685),(290,72845455265533976401526924),(305,67623992074276),(306,14905230450026009223186),(315,314474552489432276285918879799),(326,7342659925882056720471),(331,122103906101030099490308114),(332,1085491218744918169),(355,3837386693624248025165),(357,106115557081245),(360,139100905971886),(361,139100905914525),(369,21104029981902114533649342176627843122),(372,9298023808193998979227),(384,118478567708927282362368006),(390,140203236188296),(391,76774759444280291420520502),(398,4464580488033418608692),(403,14610384303066133938244),(425,36573843389496063555018807),(426,1842020082055045173),(437,1031445275444158597),(440,71637267500358471861739718),(450,12027664488512367419431),(465,631425893485956101556803969174),(467,1008905282778824789),(485,3505273232257674829849),(488,224306412503116),(507,9408974517204422500559),(518,454899300049502253),(520,69824827482127),(521,38387453479846891496267846),(525,118761685901462),(550,77379554490087314904318097),(552,123709689569481),(555,1013429776953229457),(568,14351972260597132320786),(584,1121523314164293758),(589,8191327264454791602311),(604,140754200305877),(606,140754200207561),(613,8194341087530132076144479734743046),(620,29017651143494064922656795),(621,14757823148216879308818),(622,123708548259990),(627,122608030015634),(634,123705863905296),(643,508966138500735047),(662,140754200305817),(675,12913288357382778961998),(691,3579091739247529664529),(703,213861857525859),(706,123315119533109041726898226),(733,819740904289640502),(754,37480832969667857997201452),(766,138554573168781),(776,563000534983155748),(828,7084252354570109820981),(835,1015860),(836,1153061707239112815),(844,37782953708079374922121269),(863,1157565308677881920),(887,213856219611140),(888,2039932),(889,216055242866692),(890,218254266122244),(891,508960090381033489),(892,213858904293420),(893,222652312633348),(894,224851335888900),(895,3984965149814021595204),(898,28110735422355059039772678),(899,3285261),(902,3252501),(903,3318037),(904,3350805),(906,1000293939306824141793743487026),(907,123705796796488),(908,3219739),(910,3318043),(911,3350811),(914,3318049),(915,3350817),(917,3219749),(918,3252517),(920,3350821),(922,3252519),(924,3350823),(925,216057927548972),(927,217707194990636),(929,222105241501740),(930,224854020571180),(934,3285297),(936,167681563672652),(937,213861052039244),(938,216060075294796),(939,37480242601799905253621788),(942,37479061866046405432672284),(944,1085491218207907997),(947,14757962747159199006766),(949,3350847),(950,1148541615004664012),(952,3252549),(953,3318085),(955,3187015),(957,3252551),(958,3318087),(960,222657145061452),(961,14647120165776485146642),(962,217709342736460),(964,218259904036963),(965,224307217989731),(966,33853465129440271045066768),(968,119687788577355255106830352),(969,3318097),(970,5963342888958583392891660990070790),(971,216060880781411),(972,222108194734179),(973,247607655189311302961954177030),(977,3318109),(979,130684215305685465001065637476803345956868),(980,572024230469156911),(981,3318111),(982,8892371098750474723463),(984,3252585),(985,959377234770149510),(986,1134992872366907445),(987,8892362091551219982469),(988,140202833862860),(994,3285357),(999,8412526042862402470020),(1002,9445881516151260635312),(1003,9445881505702947012790),(1004,14647106647829904506884),(1005,14647138180724011745284),(1006,508942496181780497),(1010,12282151014),(1033,977347096280104984),(1063,614085967227608346375146438684),(1064,1026930672377962578),(1066,562985691106377760),(1067,109407715909714),(1070,1080962876816883797),(1071,16979525684),(1101,192970331111500),(1122,106113677860960),(1138,463922444504809545),(1139,463924093772251215),(1140,99517413433477),(1141,12617949317),(1142,69827377741886),(1143,51682885672982),(1144,563009333223923780),(1145,140200686117036),(1146,69825297276990),(1147,1148536666665377990),(1148,138544975421525),(1149,1747451633954234372),(1150,30225359338372845508116486),(1151,8117549265122436989068),(1152,391858252457369607),(1153,423386197889835033),(1154,34088551882774),(1155,1139534415481462938),(1156,495453140528439366),(1157,7969682573058013659200),(1158,77077323035185857238147232),(1159,4464621033075656753200),(1160,977365238222078024),(1161,54432134520902),(1162,1153040264077443126),(1163,3837377677628765970468),(1164,8006751703236677795904),(1165,15503769783),(1166,127008023060646),(1167,1040449724912705686),(1168,69827377872990),(1169,572017632124526614),(1170,572017632124526662),(1171,119307280056392),(1172,69827377872958),(1173,77380661308244735987212496),(1174,224855832338438),(1175,572025878461554743),(1176,8412724170455587283040),(1177,106113677860892),(1178,88520954216476),(1179,7969682573058013397020),(1180,12953534641),(1181,990910679573176521),(1182,1153054008711544992),(1183,468421095390232581),(1184,105007722922016),(1185,9445872508951536042172),(1186,3320765255823988736044),(1187,12282151047),(1188,1153054008711561404),(1189,968384434159108228),(1190,1148522920622334109),(1191,140200686051478),(1192,55313890842610679671480414),(1193,121510330744989),(1194,972890232944377992),(1195,105015844151461),(1196,9445872508950931939516),(1197,9445872508949925167261),(1198,972894631259349149),(1199,8855464059666629992472),(1200,106115154436246),(1201,140200551833772),(1202,9297843613625530097688),(1203,105015239254048),(1204,132504104501384),(1205,725165861937872960),(1206,382845004613591063),(1207,69825498669118),(1208,77380587521269540660576461),(1209,1139532215585702045),(1210,1144019321397624999),(1211,8892402623948336406704),(1212,15503646870),(1213,77379554463061318557016224),(1214,999920078253432979),(1215,8523287566048020906046),(1216,88520954478620),(1217,106115020202120),(1218,9445881516148374560928),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1222,572010484829126688),(1223,132504104517768),(1224,423386199433330741),(1225,132502292406408),(1226,8892371088852520714312),(1227,563017029805056029),(1228,563017030140600349),(1229,563012082607030332),(1230,69827377725500),(1231,571992890495352870),(1232,201766424133708),(1233,33854018585810625662386222),(1234,1153054011731583152),(1235,32989040255012),(1236,178676679950412),(1237,37783101313563761207377956),(1238,572010484829143110),(1239,571992890495336480),(1240,3837386668333064380454),(1241,34088551882790),(1242,136905372737737),(1243,51682885673030),(1244,69827377856604),(1245,571992890495377446),(1246,9445818439364641030301),(1247,2039860),(1248,8412616123095850721344),(1249,495453140528291910),(1250,8855464076159572877366),(1251,508960090381426720),(1252,1153054011731607725),(1253,2039892),(1254,77380550699847784177729740),(1255,4058752127208035762198),(1256,4685909891719534927897),(1257,563017031214440493),(1258,38388007008284184792236081),(1259,454914145604223049),(1260,98966516178969),(1261,4686035998007666155573),(1262,2140029502323630850052),(1263,9445602263833211363488),(1264,77380550699847784177467564),(1265,1013398437112283152),(1266,201764276387884),(1267,8412616117598292582454),(1268,563017029805252677),(1269,127006076666023),(1270,3837314625584044212231),(1271,1026930671908069381),(1272,563017031214735452),(1273,4169432588350818664516),(1274,10201243701),(1275,37783101264013718066831385),(1276,554002134774620228),(1277,141303956250688),(1278,106115557138606),(1279,139644487065687),(1280,103915996954781),(1281,68725651431484),(1282,563000536661000252),(1283,4169401060404647960601),(1284,4169419070955336572998),(1285,864796144030826669),(1286,900799097895395409),(1287,572008833883758630),(1288,436895898602676292),(1289,391858252256043033),(1290,436900846606229533),(1291,436900847075696665),(1292,572010484829167686),(1293,3210048751038498021398),(1294,572025879736918108),(1295,963869282075844633),(1296,391859901523484697),(1297,314473646348514927369418973228),(1298,30240126844950),(1299,123708548292761),(1300,391851654179504150),(1301,391851654179504153),(1302,62870636653085369849487502),(1303,572010485164728352),(1304,1040437078246555702),(1305,563009333223759901),(1306,76773873955536453938364563),(1307,84122438541446),(1308,140754200109209),(1309,118757524570145),(1310,33854018585804027250196524),(1311,139646366089276),(1312,1143983031003390005),(1313,563017031214342189),(1314,4649007398023202455628),(1315,53199193175658590463164552),(1316,118760745992345),(1317,136902687850649),(1318,15503704247),(1319,67626274054214),(1320,10469679157),(1321,572025878663045180),(1322,125352715100269),(1323,508960090515800137),(1324,1144000075715485749),(1325,9445602264933125587089),(1326,13289054310),(1327,563003286043729937),(1328,9445881489759759761553),(1329,77378373713788221008347152),(1330,4169432575156477435921),(1331,572024230469492830),(1332,1013428677844263110),(1333,8523409192380991725769),(1334,972895730301067411),(1335,118209782145156),(1336,77380661308229890700910745),(1337,1153061707440644286),(1338,9445881507353758015671),(1339,495453140528439334),(1340,572025877857533981),(1341,9445746381770133455005),(1342,13356163207),(1343,12147204133),(1344,42540407589477549259031706479166587036),(1345,1144046262788087982),(1346,38387490413869084560539692),(1347,453117490250211826354417614911),(1348,9445746397715736690781),(1349,572019281996062758),(1350,1148550409084117152),(1351,9445602261084499345565),(1352,77379554481080115515695264),(1353,77380587521266241387438240),(1354,77380144799411771631329440),(1355,77380144799408473029337248),(1356,77379554476576516559077533),(1357,972888031169290373),(1358,563017031214735420),(1359,4612194982366663966756),(1360,118761551593565),(1361,136905372737752),(1362,9445602264932722991264),(1363,127006345191599),(1364,468430991934283783),(1365,463922444504735766),(1366,140200686051494),(1367,1013431976379195542),(1368,103366240837765),(1369,8855473099851636269140),(1370,1035945576267300947),(1371,463918595878494230),(1372,9445818459157528420528),(1373,27203967239142594794635270),(1374,9372026978707803414633),(1375,140202833617053),(1376,9445818464106471563440),(1377,127005875159175),(1378,563009332753956893),(1379,16040517807),(1380,12282355862),(1381,1148541614534877334),(1382,100615380787239),(1383,8855464076159304409142),(1384,4685981960860727042096),(1385,140202632265839),(1386,1819489987679658030),(1387,140200014872726),(1388,544992186539229222),(1389,463926292795432998),(1390,8892344072204908544136),(1391,140754200305865),(1392,72846304040972138493051015),(1393,9297978754048064987190),(1394,30226466255621554296102916),(1395,309519165997544756919897989124),(1396,38085295888482371839295534),(1397,972888033719779481),(1398,9371972920119112179817),(1399,125357748330601),(1400,1026930674324349033),(1401,8412616117600708796470),(1402,9298240002412830990441),(1403,1080990362527146085),(1404,1085491218744901785),(1405,77380144799411771899838671),(1406,9408924968811891458255),(1407,8412616116501197168692),(1408,15973802167),(1409,140203907670199),(1410,9445881489758954578080),(1411,1153060605781270688),(1412,614082944839006619476465090588),(1413,4612172464368527310901),(1414,3136320334185749331972),(1415,4169432588350818648072),(1416,56826191711672146827321412),(1417,118210788769887),(1418,1787959290313760772),(1419,869298093987987519),(1420,1837530776884428881),(1421,4169459613798752714829),(1422,468430992873914404),(1423,118210990121110),(1424,37480722248671019093499948),(1425,47832917008403),(1426,53332421550148),(1427,572010485097603104),(1428,106115690905654),(1429,1148540514956067020),(1430,45633893752854),(1431,37478951172067865758367772),(1432,1148536666665377993),(1433,572019281996062790),(1434,69822679752751),(1435,508960089911697440),(1436,4685981960860727042128),(1437,106113677893648),(1438,563003285440167968),(1439,572025879736918076),(1440,19345063877848428137775132),(1441,37783101295547713162223652),(1442,4648867771589467684908),(1443,4648867771589669011500),(1444,125357748953229),(1445,68725651243067),(1446,68725651234845),(1447,69827176046639),(1448,69825296998447),(1450,33853243727977340482420752),(1451,1040453574210543817),(1452,999917329072070806),(1453,1148557009375576286),(1454,1153061708514517214),(1455,1153061707239137463),(1456,1148550411030372535),(1457,30239858483222),(1460,132506520682669),(1461,563007134804648013),(1462,68725651284027),(1463,563007134804615245),(1464,468430992672219143),(1465,468430992873758767),(1466,544994935452770340),(1467,3837386691975651647561),(1468,3837386691975785865248),(1469,2271810629665761341908344792809481),(1470,9445881516150924902576),(1471,486445941273698372),(1472,200664764760108),(1473,69825297129531),(1475,12147720276),(1476,130857387614409),(1477,1148550411634532553),(1478,544992186538844167),(1479,83018967064646),(1480,572024229395554336),(1481,563007134804353069),(1482,572025876515348512),(1483,37782953708079925550268453),(1484,4612172464368527114300),(1485,108312969494662),(1486,37782769240639187515318308),(1487,1769964133459124242),(1488,631425591512805177070622081214),(1489,1040449725718405270),(1490,14610325770565971460142),(1491,572024229395554366),(1492,69826370846779),(1493,1153061708514443471),(1494,68725181653069),(1495,33853944789827131569438764),(1496,33853944789827131569438781),(1497,1153054009718079597),(1499,140203907670182),(1500,571992890025566240),(1501,103912372674652),(1502,1153061707239055532),(1503,314465183056012789434441646124),(1504,50583642480708),(1505,1153061707239137452),(1506,1148550411030372524),(1507,1148550411634352305),(1509,563017030409265229),(1510,1040453574143418569),(1511,999917878961684551),(1512,8523368657784785150088),(1513,132505782591689),(1514,38388006931716396070641746),(1515,1824027674583752780),(1516,1783495277937418316),(1517,4612194982366664065072),(1518,563003286044188704),(1519,563003284902903825),(1520,563003286043754525),(1521,132504104681649),(1522,9445602263833278390417),(1523,122060220317767),(1524,122060219670551),(1525,9297978721614351212598),(1526,54708505568571483967103049),(1527,37783101295547713162223684),(1528,981902929958609095),(1529,7969930301278451204229),(1530,68726725247067),(1531,563012080190726176),(1532,68916741666347340694356100),(1533,972891882211819653),(1534,68916741666351189388239046),(1535,9445881515601102094542),(1536,1148524020670898357),(1537,126452360945775),(1538,8191327264457543311495),(1539,423386197419933718),(1540,8117490733720645378193),(1541,1144046262788169902),(1542,15053002578593220976646),(1543,277325772508900886745327173648),(1544,3837359659931050475552),(1545,31435871794158843363450912),(1546,4612154448320548937801),(1547,3837386693624919089225),(1548,277331515718200808123054522372),(1549,33853944789819434585333821),(1550,68726255427661),(1551,463906499438460975),(1552,463901001544548359),(1553,2089231806845254059076751080964100),(1554,468430992672694351),(1555,12752183471),(1556,130300517253180),(1557,1148538315999994054),(1558,824258247678460006),(1559,5172564151737207253092909745405990),(1560,140204444598503),(1561,563017030878896181),(1562,1076486768202145926),(1563,1013431426489106636),(1564,123709890928846),(1565,563003286043729945),(1566,1992356458997280194564),(1567,136905372664001),(1568,436900845800595473),(1569,571992890830938144),(1570,77379554490087314904653984),(1571,572025879736934494),(1572,4686036006804967432240),(1573,37783101295547711215902773),(1574,3837377677628094857224),(1575,69521536635570077278847113),(1576,4612194980716792520757),(1577,999917878961954969),(1578,1148557009173881022),(1579,508960090515644448),(1580,972865490711093381),(1581,140204444623064),(1582,1035950523265114246),(1583,8486475169636828758150),(1584,508963389319012425),(1585,9445881489759759859872),(1586,8523359642338588934278),(1587,118757994471559),(1588,30225949719762040749342724),(1589,453124442385452955703035224137),(1590,37480832969667857997201445),(1591,1842020078028251140),(1592,232759931426677612220204130308),(1593,572019280922140745),(1594,3837377684775725768740),(1595,4169432575156343218193),(1596,9445818463006959935664),(1597,508966138433806372),(1598,563003285842878496),(1599,563000535318634528),(1600,9445602263833613959323),(1601,67103352950425747367018630),(1602,118757994471557),(1603,77380144799411771899830473),(1604,990910679573143685),(1605,77077913344508114605703313),(1606,76473450434700800018350225),(1607,140203236384969),(1608,15369470133),(1609,9445881516150522241214),(1610,617050328453922884),(1611,1139540463197888669),(1612,9445872508949119606937),(1613,118760745934998),(1614,1787984030600568836),(1615,87971199107217),(1616,562985691710398496),(1617,1076417492459208774),(1618,1153061707239088283),(1619,136904298733721),(1620,77379554490089513994952861),(1621,122060287959175),(1622,118761685573767),(1623,328780366661992465),(1624,4686035998007800373303),(1625,76472860125378542650794137),(1626,549493036112338997),(1627,292768064666312729),(1628,972865490711134217),(1629,572025879736934462),(1630,1031445275444158665),(1631,118207836004499),(1632,292766964349378577),(1633,77380144857966262831538351),(1634,571992890830938160),(1635,1148541614803345562),(1636,972891882211819673),(1637,571992890495352854),(1638,571992890495377430),(1639,4169459613796873543697),(1640,72845344589573134576918664),(1641,9445881516149314232496),(1642,6936696433977169420421),(1643,129757741613093),(1644,9445881516149381390512),(1645,69521425955105635424600198),(1646,8117436686676624883865),(1647,563003285440184388),(1648,8892344072204908527752),(1649,127005875273864),(1650,13503584177088541343783),(1651,1148524020133838998),(1652,9445872506202152755387),(1653,8302025743848535490655),(1654,972888031169290390),(1655,1013420427815624854),(1656,103915460001928),(1657,1153061708514468047),(1658,855787295844049043),(1659,255035295166724126634533765124),(1660,1144046262788145329),(1661,47834460635158),(1662,72241804197143180798927044),(1663,1837528577726980174),(1664,38386715538020300621275180),(1665,423386199433338905),(1666,4612231016111485501508),(1667,37783433377475084505653318),(1668,34155954870293305093595161),(1669,79171347292193),(1670,83569393803297),(1671,9335137998564367016093),(1672,224855832567814),(1673,563003285440069692),(1674,1080990362527146057),(1675,1153061708312797356),(1676,2535603286540910613948541442342918),(1677,572025878662783005),(1678,563017029805056045),(1679,2951681734118866010120),(1680,3689610048812018343940),(1681,563000534513369133),(1682,131957436235919),(1683,391858251249369095),(1684,12027736547755672788998),(1685,463918596079820822),(1686,12953510063),(1687,121504558719036),(1688,14429905031),(1689,562985691710201881),(1690,1153061708514517182),(1691,4021858626415561875526),(1692,27204004159657838140555282),(1693,99517614891174),(1694,1153061705090981983),(1695,9445746381771072995481),(1696,572025879535558743),(1697,960679253549839124742575448108),(1698,436899746289025041),(1699,391858251249393671),(1701,423386198426525721),(1702,15503794311),(1703,96768634192005),(1704,140204444623079),(1705,1085473625350406279),(1706,123708548317337),(1707,74961665921338909939409046),(1708,5030592243528567605032046151000149),(1709,9445602264932789985425),(1710,572011034853392434),(1711,4685909891720273322016),(1712,140754200305879),(1713,1040449724912705683),(1714,1013398437112578076),(1715,9445872508951267483824),(1716,1139543210634780829),(1717,990910679573135501),(1718,66498890031621131545608349),(1719,1148557009375518910),(1720,8486475169636828758163),(1721,4685936918815998361673),(1722,1837521980522930254),(1723,454914145738465353),(1724,1148557009174143198),(1725,47833453633555),(1726,463918595274121235),(1727,42041865968848338277653021053246742680),(1728,33539064520742),(1729,84122438541444),(1730,4058752127208774099017),(1731,4058752127208975425609),(1732,139103322218702),(1733,77380144799411771899814089),(1734,88520953921552),(1735,172882219850895418087964708245852385329156),(1736,423386199231766547),(1737,100616321048711),(1738,255042852133805447216663412740),(1739,4649011904371877331020),(1740,4169432590550513066057),(1741,47832447107091),(1742,563017029335531597),(1743,1918587497650707283972),(1744,65289078529574342987677760),(1745,972895727750684819),(1746,1013427027099984008),(1747,3837386685927331012676),(1748,436899746758762513),(1749,563003284634443793),(1750,1076457079710187656),(1751,139652338819167),(1752,98966516727893),(1753,563009333559263261),(1754,1080989268317249641),(1755,1080917243191697440),(1756,85771571437601),(1757,1080973868241920017),(1758,3209981195394148917252),(1759,77380144799411770892746909),(1760,53332421533776),(1761,508963937866604583),(1762,1148541615004565708),(1763,140203236270263),(1764,2515298598550983041090666382344268),(1765,69826371084375),(1766,572017629976780822),(1767,30830486416546749686530052),(1768,38386900045993434027507756),(1769,4464566973385440542788),(1770,53332622811168),(1771,240187571441019956135555612716),(1772,572025878327337013),(1773,3763342978061292322820),(1774,8486529194685113376822),(1775,191870819483724),(1776,7896107245602079424593),(1777,2140065532221906542598),(1778,572017631654699070),(1779,4169459613798484222000),(1780,572017632325853246),(1781,972865490711134343),(1782,7969817686545534173316),(1783,563003286044024861),(1784,684598826245988407),(1785,77378373754336014173970577),(1786,572013781216305199),(1787,999917878961954963),(1788,110510717608070),(1789,116558701961241),(1790,77379554481079565961142425),(1791,1067474069577007261),(1792,29017651170518961356374044),(1793,631421661064923781390836826246),(1794,314474552341826793549437788213),(1795,4686022496006420889679),(1796,36573990994972750306058293),(1797,572004986935435337),(1799,454896551270432813),(1800,15503908999),(1802,1783478785128718412),(1803,13503521126143398363185),(1804,1148548761762848940),(1807,990909029500002437),(1808,391847256133115929),(1809,9371909829592087273534),(1810,963883583378350217),(1811,30830929165428868883472390),(1812,1324119320187691014),(1813,118209782268057),(1814,309519165997544756920166334510),(1815,14905532195049400811564),(1816,130857387212871),(1817,423386197419933721),(1818,549493036447842323),(1819,423386199232012307),(1820,972895727280873608),(1821,7969961814378463568008),(1822,391851654649405465),(1824,160532187676709),(1825,468429893160902701),(1826,1842007985816510510),(1827,4685936917166730846270),(1828,8486502191785355886792),(1829,2140056525022651785220),(1830,68726725238869),(1831,1035941177416278183),(1832,279808000370424894123485380652),(1833,69827377856572),(1834,563012082741321764),(1835,9482774990553374711958),(1836,4686036006804967137335),(1837,2576175538225075449395465706487852),(1838,4058752127208505663561),(1839,572010485164728400),(1840,4685981954812607651913),(1841,4169450606597887303728),(1842,2089231806845364757556692634509316),(1843,255033179546553315131432206361),(1844,54708505568571484302647369),(1845,88255422209552704338296836),(1846,27203708975707365537005572),(1847,68723436593188),(1848,572024229798330447),(1849,572024229798355023),(1850,122408203811973330150506500),(1851,314465485176787228646323568644),(1852,68725584339012),(1853,563005484866117705),(1854,572013783632502857),(1856,1026904284635766837),(1857,3837359658831538552840),(1858,69826370871355),(1859,1842033274382549031),(1860,68010268698602296885641361),(1861,68726725271643),(1862,1153061707239252167),(1863,15053106176229332729888),(1864,68726724976693),(1865,27203708975711765798461486),(1866,963883583378350231),(1867,37783396483986388941447241),(1868,508942496182009901),(1869,4169459613797343174701),(1870,508967238012370989),(1871,4612122903329531928601),(1872,436895898468458528),(1873,5030592243528567573505199693348956),(1874,391843405828792327),(1875,42540326459839134726127979782523256977),(1876,3763397025106856566790),(1879,4612235519711716900941),(1880,468426593351049284),(1881,12080291865),(1882,1010196855158192875277879296077),(1883,1819524072808636460),(1885,563017029469773901),(1886,990910679572619397),(1887,91813382119446),(1888,270245118056210477),(1889,554003234286264358),(1890,106115691372716),(1891,4169432579004298559535),(1892,15052980065543490486348),(1893,14647106637931078631428),(1894,14610114074992051601452),(1895,468430992672546863),(1896,7969898772232433369169),(1897,4169432579004164341805),(1898,968384431541919894),(1899,972883632921452694),(1901,1787975784867184646),(1902,508963938873499696),(1903,508942496181723153),(1906,1148557008301703358),(1907,140200014872742),(1908,123616465476733266517180420),(1909,2535529008627396288674104045092910),(1910,441403896880578610),(1911,572025878461669447),(1912,572025877991931983),(1913,807167736690847856388574085126),(1914,68725584339004),(1916,1148544912062865561),(1917,563017030409134125),(1918,819738700769837109),(1920,12080840789),(1921,1013431426824650909),(1922,123709890871453),(1924,68726725025851),(1925,106113677393948),(1926,572024230267854903),(1927,118757994471569),(1928,125356473286756),(1929,4169450606598088564753),(1930,562996688169050163),(1932,17531416866987303042596868),(1933,15053115190025522962517),(1934,436899746759057433),(1936,864774697043623989),(1938,106115154411670),(1940,1837538475210555468),(1941,15053115172981817532478),(1942,2576081446922965011248275169624070),(1944,69825297096763),(1946,140203907670214),(1949,13429788191944442880044),(1950,1783494178157273166),(1952,123709890199580),(1953,1876092),(1955,106115691372721),(1957,2072676),(1959,27204041057644087159070738),(1961,1010193228048634083570570797104),(1962,1153027620096893088),(1964,391858252256043027),(1967,51131653275677),(1968,563003834994483255),(1970,243207575561093124),(1972,106113677393944),(1973,106115557105821),(1974,869283249036984348),(1975,680100174420918345),(1976,869299194304921649),(1980,14905261980171605827628),(1981,815220259279306789),(1982,6678284366765666115676),(1983,1153061705292882080),(1985,3837283095438648598535),(1988,237713202851774116047855476780),(1990,255046176864339887379362463769),(1991,869298644213735591),(1992,1153061705292939424),(1993,309515236361306589134762164230),(1995,58337312349436052207476800),(1996,2072628),(1999,1148557006153654357),(2000,819754098429173814),(2001,125905893957768),(2002,88859885128367218314625047),(2003,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe042be8d5d1f19 0x119c3398c2d1e22 0xe406c8f65106e 0x119c244801908f2) (w 0x6478c800511de 0x122401c8b83014e 0x1418e88ef08ce 0xd4c05d80cd01a6)) (q (w 0x2ee41a831d0176 0x33648d8a831601 0x123455b837314b9 0x119c4f681cf01a7) (w 0x2ea06ec1070176 0x37441b41bb93ea 0x260438b40dd8376 0x37429d80bb019e))) (q (q (w 0x260408a40dd800a 0x37442041cf819e 0x9ba06ec0050a76 0x18cc18f431d83ce) (w 0x1a545218eb70d52 0x24a2287c67d056a 0x385c18f459f9d6e 0x3740dd468f8d52)) (q (w 0x1b64225857681bb 0x1c4e37289bc8377 0x1c5e37286d91115 0xc7a069c0d901a5) (w 0x11e406e473d969e 0x211c2c08d8e8e83 0x355438988511076 0x34433088391d76)))) (q (q (q (w 0xad44c08819017a 0x19f44ce82bf04d2 0x9a605d800508ce 0x10f42bb86d9108d) (w 0x1d41d987e3084a 0x73c7a78f41009e 0x212c05d80bd019e 0x26046aa883b01a6)) (q (w 0x119c3a08269019e 0x14fc29d85330176 0x14ec42080dd000a 0x97c17140d3800a) (w 0x20da06ec34b1e9e 0x182c31e40d381a6 0x2ec06989f484d3 0x34437a8f3c81a7))) (q (q (w 0x2772171c47b017a 0x355a3a0c0bd01a2 0x264405d478782d6 0x79c32040d381a6) (w 0x1cec3b182fc8f7b 0x2146335880c8ec7 0x264600f819b0381 0x20844dec6db1931)) (q (w 0x27b643d889d1132 0x37252ec4490c59 0x19f475d82e309e6 0x383a06ec4671c16) (w 0x33fc330878b1c12 0x82435182f90e76 0x9fc13e87330e72 0x119c243837b0f2a))))) (q (q (q (q (w 0xeb239cc54104b6 0x2aec1e88b5387be 0x123449f80e50dfa 0x34c2338d470e72) (w 0x142a0853f0176 0x19842d183868e73 0x9f439b86a30efa 0x1504243879504fe)) (q (w 0x82c0b183228d47 0x132a0b1c2f5166a 0xb1c265c79b0562 0x1ccc0308163034e) (w 0xf7c1f587230e02 0x1bd437786f30df6 0x26ec17180d10eae 0x11e412d80cf05ea))) (q (q (w 0x123407285410a7e 0x96c6a387390d46 0x34c23380bb000a 0x19f47028d18858f) (w 0x33bc41d42e384b6 0x1e562ac80cf1302 0x1ce4351848d01b2 0x142338d4704b6)) (q (w 0x165249fc0d30176 0x1cfc3c585d9030e 0xbec17c86610c26 0x1d5c79586831b96) (w 0x1ab23abc7d304b6 0x3b025b2c9b31c52 0x23439f809703be 0x17c5b282fb05f2)))) (q (q (q (w 0x1d5c1ef83eb076a 0x1c8c380873302ca 0x1bd437786f30e12 0xd4c12d80d106aa) (w 0x1406e837b1c16 0x119c6a389b70e0a 0x34c05d88ef01ca 0x2aec37e8584811b)) (q (w 0xdec046834d0696 0x351c12d80051c16 0x23bc07289b708ce 0x1e54046c0d30176) (w 0x41c49f88ef01b2 0x35fa04bc5590176 0x20542398db10cd6 0x39440182e301bb))) (q (q (w 0x1a8c510848d058e 0x120429985410e72 0x96c13380050cee 0x2ec06984671a8e) (w 0x34c04b8df10ab2 0x36403d81ce812f 0x1a8c510848d1016 0x96c29d87391126)) (q (w 0x2ec00284671a8e 0x35d20b2c09701a6 0x119c705808d06aa 0x34c05d8d03000a) (w 0x7a40ef8094811b 0x7a468f826e83d3 0xbe42b4873f02c2 0x3cac201841105f6)))))) (q (q (q (q (q (w 0x26dc12d84f91aea 0x213c1d342c78e46 0x1bbc3808061058e 0x33c06883550dea) (w 0x23bc06c80e5011a 0x25c0b28d0306a6 0x99c33b848108e6 0x2ec00284671a8e)) (q (w 0x58c265408d81a6 0x18ea04bc25b05ea 0x33bc4f641638e2a 0x200a0b2c981109e) (w 0x58c0b2880b01ba 0xf9424680d9012e 0x1841a883e707ba 0x3c6c55d83d10d46))) (q (q (w 0x14cc29d853f0a82 0x99c33b848108e6 0x11ec064800504b6 0x1c8c37d8355019e) (w 0x34437787010dea 0x119c04680bd1a8e 0x1ff204bc0bb01a6 0x357206ec4731612)) (q (w 0x34a41ab83d10afa 0x3742b1840307ba 0x26dc4778f2d01b2 0xd543ba877f012e) (w 0x32423d80cf01a2 0x96c33b8481011a 0x2ec00284671a8e 0x3dac547400581a6)))) (q (q (q (w 0x25e0b5808d9eaa 0x16d205dcc650b71 0x26fc42440d39506 0x4620b1c00501bb) (w 0xa20b2c16d098a 0x7c44b142c78bfa 0x2122171c287037e 0x64c4c54353800a)) (q (w 0x5cc371808c87bf 0x10460f58b4087d7 0x34b44fe44cb8422 0x1a8e2998ad28b0b) (w 0x23ba382c4fb145d 0xe7c1e147099b5e 0x1d5e03c89928e73 0x16d23cac53b11dd))) (q (q (w 0xf2c6cb484f8c3a 0x24fe0af8d448797 0xeb24f6c15b0fe9 0x5bc19b4abb87c2) (w 0x2d9612983369613 0x9da5b3c9f913e1 0x2e16420827789f6 0x360a5dac6251861)) (q (w 0x28041384bc980de 0x31960ce81c4985b 0x35da64cc6031a81 0x2d3c1344cef89f6) (w 0x34b601d8dce9a3f 0x34aa6a2c2811426 0x1b4c33d4d4981c6 0x35763018d849aaf))))) (q (q (q (q (w 0x35fe44286cb11b1 0x23b26c1c0310221 0x6842d44d8f8a76 0x176c7164df18c0e) (w 0x2ec003819a9c0b 0x38260e281c703de 0x1aa23e7c7cf038d 0x370c6ed4e0d841a)) (q (w 0x1904203863c9c1f 0x385e11182d29c27 0x2a8a70dc159195d 0x5cc0464e1d898a) (w 0x17ac1ae85969c53 0x38fe31089e09c5b 0x39fe0ec89eb109d 0x164e330826b0b25))) (q (q (w 0x2a7239ec2f70e79 0x3aae2ea834b13f2 0x175462584791f4d 0x3ae61a5858e9d5b) (w 0x3240b14ec18baa 0x9a611582689db3 0x58c15a8a9d108d 0x19f475688dc9dc3)) (q (w 0x2172770c1631dc2 0xad454e485d84ce 0x1b7c3648ee09dc7 0xf2420a839e9dc3) (w 0x3b844254ef7878a 0x18042db4ee186a6 0x3c1e63783d09dff 0xe62770cee11085)))) (q (q (q (w 0xd942cb4f118c46 0x65c1b282c7032e 0x3c5e0d780ba858f 0x3b861a986651dc1) (w 0x3e9a78cc34b1a25 0xad4689826f0b1a 0x110a78dc25b09f6 0x1024696444382be)) (q (w 0x119c24688ef04fe 0x26dc69485629a5b 0x13ec51f4d299c2a 0x267443c4f1f9082) (w 0x9dc78c88d29e47 0x3c8e27d82b51e46 0x58c15a86c71e3d 0x210c62888469e3f))) (q (q (w 0x3cae27d81631e4f 0x3cb645f8ead1185 0x3cb2797c25b1a59 0xd4c7708f1f1e56) (w 0x161c34a4ee182c6 0x96c33e866104de 0x119c43688bf1192 0x3b844254f1f856a)) (q (w 0x3cb601785aa9dc3 0x19947704f338762 0x8540db4ee186a6 0x3cba10ac1c9038a) (w 0x3e4a797c0d1017a 0x21146958f3781ce 0xad405e825b1076 0x20e279cc16309f6))))))) (q (q (q (q (q (q (w 0x3b841a988410dc6 0x141427989449e7f 0x29e615f8a789e83 0x2d1a58bc2a5162d) (w 0x38847a2c27f0412 0x2e065c085e29e93 0x211a7a6cee11071 0x3643844f4f8dc2)) (q (w 0x1b2c4ff47098902 0x119c47287e493ff 0x292e525883a8fcb 0x1f94525832d0511) (w 0x203a3f2c3531e9a 0x205c4bc867d14ce 0x3d3c38489ff0fca 0x3cfc1a98f4d0d96))) (q (q (w 0x1f9627d8e608e13 0x1f9406789331495 0x3d343658163109a 0x2f723f2cf3f06a6) (w 0x158c29d843f02c2 0x1e5407386f30e42 0x14ec06780bd01a2 0x211c3f28801102e)) (q (w 0x3b840b184fb0e12 0x3d3437086cb1e7e 0x58c064884b06a6 0x1a36346858e8e13) (w 0x116c14c897b15f1 0x1f9677985628f2b 0x5644bdc2330649 0x292e22a857a93ff)))) (q (q (q (w 0x1ff2770c4530ca5 0x34ac4224ef39c3a 0x3d361b88c789e7f 0x1ff41a987090a59) (w 0x1047044f4f9db2 0x20da020c1af1e2e 0x19940204e0981c6 0x15f434685928083)) (q (w 0xd2c02088451aee 0x99c23384810742 0x1ff2020c35302c6 0x1a3641d85939472) (w 0x210c38483530082 0x10676c83530cca 0xdec06c8c95039d 0x224c460834b1a56))) (q (q (w 0x3c620e7c1631016 0x219a76cc163056a 0x73c76cced91e36 0x3c6c40041cf82c6) (w 0x73c78dca391016 0x73e0b183530e12 0x3c7c6a88eab1185 0x16040b182b51126)) (q (w 0x73c78d81631db2 0x73e0b183530e12 0x21ba76cc665117d 0x19944214f1b8cca) (w 0x3b6479c8f1a9e3f 0x1c242c98353039e 0x3544795459386a6 0x3b642c986651e46))))) (q (q (q (q (w 0x3c8e0b18353039e 0x3cba795c6651129 0x96c05e8f231e6e 0x166476c84fb1e36) (w 0xad41a981cf0b26 0x3d3c0b180c902c6 0x33bc44040418082 0x200c51c887b1e9e)) (q (w 0x73e020870906a6 0xd4c0e786651105 0x212c0b180c90082 0x73e2848d768083) (w 0x164e65383eb0ff6 0x73c7b6808d104d 0x19ea2c9c5931016 0x142c98d779026))) (q (q (w 0x3b6665387fc8b27 0xb6c165822313c1 0x3e5c413833f0682 0x94c18b8267019e) (w 0xb2c7c84f1b8b02 0x3cbe18b896b1e47 0x2ed479780cf104d 0x202c4368b851192)) (q (w 0x35dc42285931db2 0x325408e4593800a 0xd2c3fe84c502f2 0x164c69580d906f6) (w 0x175478d88c2970b 0x15f45c2880b1d72 0x1c2433d45938b26 0x142c9881306a6)))) (q (q (q (w 0xd4c020870902c6 0x5ac16583408083 0x204e0b58f228b27 0x3852020ccef0081) (w 0x28e441d4b858e6a 0xc2c11d833e992b 0x10434648139026 0x71a020c3530e12)) (q (w 0x1a360d7891b0776 0x1060b180c90081 0x722384cef31081 0x10478f4cef80ea) (w 0x204a020c84b06a6 0xe0c6ca481382d6 0x35de0d189dc9a57 0x1f726cac3731dfd))) (q (q (w 0x1cac38147dd82be 0x3b661778f789d73 0x112c779c45507b1 0x17c476283389dff) (w 0x198c0204f1b84a6 0x3fc0cd404186a6 0xd4e331835281ff 0x21026fcc0691bf1)) (q (w 0x329c4204f239c3a 0x122c06c8950994f 0x1adc21086b892a3 0x3cde2f888f29e5f) (w 0x212279cc61b0ca1 0x3cdc3254f4f8cc6 0x35be5e386191ade 0x119c3f28d110efd)))))) (q (q (q (q (q (w 0xcf432285b28fcb 0x37942b482ed0296 0x1a74713840b0806 0x1f9427584f909da) (w 0x26b447783730072 0xd047b484670a76 0x17a40cd44ed84a6 0x18740e0801f0c96)) (q (w 0xb74166810313d6 0xb36133825309da 0x13b642385c91e95 0xb361a98f4f059a) (w 0x21122f4c939038d 0x189462a42cd859a 0x1f966b7884c8c8b 0x211c6f2c5c91085))) (q (q (w 0x230c2e488be9e6f 0x13b63f284ec9ea3 0x21123f2c6250b69 0x3d3c1a982cd09da) (w 0x19ac57742cd9f32 0xd4c16683a109db 0x11cc6ac42cd9e9e 0x20a40b5853b0902)) (q (w 0x211c2e488bf019e 0x1b7436d86630cd6 0x1b144264d59906a 0x27ac2f44d599ab2) (w 0x1ff43378d589eaf 0xb361a982cd1e9e 0x3d2a1a9c07b1ead 0xb347a780050b7e)))) (q (q (q (w 0x34e06985b8859b 0x40c16e88f30c89 0x356622583d88c8b 0xb327a5ce0911dd) (w 0x211a166c66f1d66 0x232a7abc0050b92 0x20e27adc8cd0b86 0x27ac3f242cd859a)) (q (w 0x112479c47e583b2 0x3ce609484e893d7 0x345a7aec5ef07b1 0xb9e16982e70c42) (w 0x2a1268bc19d1b29 0x3d8e35586a705e2 0x3ada7b3c6290d6d 0x3cbc7b34f6b8f02))) (q (q (w 0x7642fc869c9e5f 0x8ac56a45f985a6 0x39463028e509ecf 0x1282535c4ab14d5) (w 0x12a46294f738aa6 0x24d609889349eeb 0x3662679c6c319e5 0x1b646b34d998b96)) (q (w 0x38e62548e389acf 0x1c4a568c5c315a1 0x1b3c4c2471382e6 0x1e562618794930b) (w 0xb9a6b7c6cf1add 0x1b4453842e78d82 0x3c6e36d8f1a94e3 0x7b24d8c1a11361))))) (q (q (q (q (w 0xbe45d441ed8006 0x12e636a84b89eef 0x90236ac5c11b0d 0x17247be424182ea) (w 0x3de62e580409b0f 0x246c4bc841d1d29 0x7ac31e4e959602 0x185e4f286169efb)) (q (w 0x35124f2c0cf1055 0x2c8c23380c701c6 0xdc1c185ae9a8b 0x1d43f145af987a) (w 0x122c4b689ac987b 0x1ab24b6c4670a76 0x14ec4d68a0f1a2e 0x14cc42b85b29f03))) (q (q (w 0x25b417a8f8090af 0x15046a24f8588ce 0x215c5ae4d459a06 0x119c42686c10c32) (w 0x234c2df88d890af 0x21642df885a9f0f 0x142df884490b3 0x3d3c42b88431f17)) (q (w 0x24c649888c090af 0x3e364d683730b71 0x215c41a8f851081 0x14cc5444f85859a) (w 0xdcc1a1848908f6 0x1ff4261829915f2 0x2bbc233845b0192 0x3d3c41a8a89800a)))) (q (q (q (w 0x26ea7c2cf850db2 0x22fc4b689ad0b3a 0x3e2c00284671196 0x215c0028f8510b2) (w 0x3d3a166cf4f059a 0x216416686d91512 0xb367a780051f0a 0xb3242bc98b12f1)) (q (w 0x166c24442cd8cd6 0xb3633782cc90b3 0x2a2640685bf101d 0x225a7c2c5bf1051) (w 0x232a7c5c5cd0b7e 0x3e2e7c588950b8e 0x210a57bcaf71eb5 0xb367a782cd1eae))) (q (q (w 0x3d5e41485c91059 0x332773c1af1dcd 0x32440740cd8446 0xb3633582cc9eb7) (w 0x225a7c9c5c3108d 0x122a7cac8990b86 0xbb41444f9781c2 0x357c2b44f9b8642)) (q (w 0xc847b383229abf 0x19027ceceb71ecf 0x246a7d4c1e703ba 0x20e27d5cf170096) (w 0x7443b34fad9a1a 0x3ebe10b81d88ecf 0x3ec61298f1b0ca5 0x16da7d9c2311d6d)))))))) (q (q (q (q (q (q (q (w 0x1a9c1768601051a 0x14ec7c6865711ea 0x3e36336883c851b 0x3e32066c0cd1601) (w 0xadc3a14fb5859a 0x3ecc19242a98552 0x1a0c27042b78642 0xdba7d9c53f08da)) (q (w 0x72c56a436f87da 0x38f20e5cf9d056e 0x38c6e686011c62 0xf2215bc0e31d7e) (w 0x373625b836108ba 0x248a718c46f1bb5 0xbec7184d179a2e 0x38c4818c070916))) (q (q (w 0x3afe54983d89c63 0x3e0629d88f51f01 0x9fc7cec03b091d 0x173c31d4fb781ce) (w 0x32f625b8cbc9f73 0x2c041b986011249 0x5c464649259236 0xa360d7828c991b)) (q (w 0x2e927ddc15d0641 0x123c49187db0816 0x2e9614688368fb7 0xd627dec10f0769) (w 0x364566476f8ede 0x3efe1ee83b0959b 0x248c245821111e9 0xbd415b47db8fb6)))) (q (q (q (w 0x3f0e17a8f809f83 0x38c6038f9d1c61 0x3e763d9847e9c63 0x14a173c2e712b5) (w 0x11b42454053887a 0x3527e3c53f1f8b 0x9ba7e4c6ef0e16 0x38da7e5cfc9002e)) (q (w 0x11bc2454e3788de 0x25e27b2cfc91eca 0x1ec4c74fcd81de 0x334e66983d89f9f) (w 0xc527e8c2d91069 0x23927e9c1d303aa 0x74c5054fd58cbe 0x112622483c69417))) (q (q (w 0x273a7ebc14d195d 0x70c1d84d3d9a7a 0x345668a8f948387 0x38f44e782ed0d11) (w 0x14cc247468981c6 0x1e52344c0e30d12 0xbe43a1479582f2 0x10bc280856a9f2b)) (q (w 0x3f662be8b788a03 0x3f227edc1571031 0x195c4a84fdd9c6e 0x195c472495194ce) (w 0x8c476c4fdf94ce 0x14427f0c3250642 0xe044844ddf9bbe 0x14ec6af4fe38c0a))))) (q (q (q (q (w 0x1a9c10886129abf 0x3f9e32b88f51fcb 0x122424580391c4d 0x3fae37a87229fd3) (w 0x13c629a84f10ac9 0x21127f6c6031b95 0x1f4154428d851a 0x46a7f7c7811fc2)) (q (w 0x324441a4ff19316 0x3fce33a88349923 0x3b2a082c0af0209 0xbbc7544ecb81ca) (w 0x3fd6482827f05e6 0x2b6c3aa820d00d9 0x541ac406d8daa 0x38527fbc3b3075a))) (q (q (w 0x3d627fccff70ee2 0x17c38186f308de 0x2aa41d683b3002a 0x2b547f04f5986f6) (w 0xacc1904ffb8f02 0x1a261bd86889ffb 0x3ffe06280b50df9 0x1cda7e5c25b1f95)) (q (w 0xb7c7b847378efa 0x400633888429ee3 0x173c44f50038b92 0x401e2df8842a00b) (w 0x402643985cf10cd 0x2bda805c5cf1075 0x16fc441500d8ce2 0x171c41d500f910a)))) (q (q (q (w 0x404e2e68828a023 0x211a802d00511b9 0x173c416500ba016 0x171c44f50159042) (w 0x171c429501791b2 0x171c402485390b6 0xc0c1435019901e 0x172444145e98bd2)) (q (w 0x31bc3ba501b910e 0x407e05982a8a03b 0x3082596cb2d156d 0x3b6439f86fb1d96) (w 0x774568502185de 0x408e0a78ffc95a3 0x40960708383091d 0x3a226c8c46f1b21))) (q (q (w 0x53c40c4e8982e2 0x3841c189cea04f 0x273c352848ea053 0x20d2815c0e31c7a) (w 0x89c662502d832a 0x16d40268398a05f 0x29c7e450318b66 0x1a1417c86aaa067)) (q (w 0x172c1a58beea06b 0x8f452381bea06f 0x5a40408193185a 0x3dc48f423d80ea) (w 0x153c2558498923f 0x1c6038811a948f 0x126281cc4fb0d2d 0x14cc356503b8946)))))) (q (q (q (q (q (w 0x40fe30d85b2a07b 0x32654c6e51951 0x31437a504197f6 0x3cf427b8fc8a087) (w 0x178a7e4c6f50f0a 0x1014489504587ca 0x57c2b44913984a 0x125453e8398a08f)) (q (w 0x16d42dc828b0c36 0x41260d08a7694fb 0x2ffa10dc21b1549 0x4fc0954aa58d86) (w 0xa214fc0af053e 0xee400681fd03f2 0x126465585fb076e 0x2bc14f869d0cd6))) (q (q (w 0x116c1ea8907093a 0x20fc28a85750ae2 0xb3441f43b7859a 0x4136655839aa097) (w 0x413e41b8ccd1069 0x413c43d89c10759 0x2bcc5128afe9383 0x2bfc4e0884c95ff)) (q (w 0x19bc32185b5033a 0xa7c07b83730d3a 0x2d7424e849901b2 0x32cc21289071c92) (w 0x15d40bb84650cd6 0xf5428a83d70ae2 0x190e166883f076e 0x7624e0ca1f1011)))) (q (q (q (w 0x32ac07e839b0366 0x1a742f8849d0932 0xf5c4838129027e 0x4fe28a897d0aea) (w 0x19bc09f82cd1381 0x190c1db857502fa 0x6ce28a857108c2 0xa7c07e8f1b0d39)) (q (w 0x241c24e8cab015e 0x6cc16688091383 0x287e32185150aea 0x270628a89c10ae9) (w 0x1742e6834b0769 0x27043f688b31122 0x19ac23081b3143e 0xb3428a8571084a))) (q (q (w 0x17ea0d9c3b70c86 0x1a740ea86438cd6 0x1274057829f0256 0x11940b8904b120e) (w 0xf541eb83b70366 0x6ce28a85750ae2 0x17ec23089c102f9 0x4ac34e81d50cd6)) (q (w 0xf5424e80af053e 0x241c28a85710aea 0x5c409f84648257 0x15d41ea83d70256) (w 0xb3441f85150ae2 0x4ac56f88488257 0x387445c412b8366 0x23846668874827f))))) (q (q (q (q (w 0x3dc551885f1112 0x39245ae849d01b2 0x5dc1db8465027e 0xb340d9812b1966) (w 0x15c42ba83d507ae 0xeca095cf8d0a2a 0x1f8a09fc11117d2 0xb7434e417d82b2)) (q (w 0x1b7458341b38be2 0xb767da883e853f 0x223a1dbc54b16bd 0x12622fdc7eb00ba) (w 0x217e2a684ab0716 0x276245cc0f91e49 0x2dfa4e0c6dd1c52 0x19bc4e049d98696))) (q (q (w 0x41024e0c7fd1f1a 0x111c1c58c051bee 0x3112223c54d0956 0xa7a50fc4ab0a9a) (w 0x113214fc9c102f2 0x319c4c3444d8a9a 0x32140bc84af0232 0x4aa4e0c4af02f2)) (q (w 0x1c07e4aff8a92 0x14f430486ac81fb 0xd861b0859696bf 0x16ca5f4c5c51b4d) (w 0x23f2602c623072a 0x1222622c5dd0baa 0x442659c9211b2a 0xaac6e84d958022)))) (q (q (q (w 0x2db439f4da78572 0x153c7724f1b98fe 0x20ec03b87e29dcb 0x1345db4077823e) (w 0x3f747b250419e6a 0x3f7627783d09ecb 0x44401780310b55 0x2d8c1914b8d971a)) (q (w 0x98401789dca09f 0x9f41408d950222 0x21a26cac0db209e 0x21fa828c86b059a) (w 0x1f242f35053800a 0x10d458d45e78e8a 0x415629d8fde9637 0xcea82bc18f037d))) (q (q (w 0x248282cc1730596 0x12b4551505b8a66 0x7146c98a36a0bb 0x228a6c9cfcd035e) (w 0x9ba82fc2cd0cda 0x15545955061856a 0x418e3638a389657 0x15ca832c4af0af1)) (q (w 0xf8c5a950678a42 0x175431c8ff696a7 0x41a61f48e008c73 0x35e244dc89b0a85) (w 0x13ac34d506b8a9e 0x317424f506d88fe 0x317625480f71eea 0x41b61a1858d20d9))))))) (q (q (q (q (q (q (w 0x41be61283770759 0x96c05e80d101d5 0x41ce2048944a0e3 0x3b6a3a5c74b0471) (w 0xdfc2d64edb817a 0xe6c25050758346 0x41e620a839aa0ef 0x28e2548c51d1521)) (q (w 0x153c832507b8dc2 0x1d2411a50658da2 0x24411a507d8e76 0x176c478507f8766) (w 0xe142d348f1868a 0x13bc5fa43858b52 0x42063718ade97eb 0x2aba841c52108fd))) (q (q (w 0x174c4dc4aaf8a9e 0x421e23c869aa10b 0x3312844c7a30a19 0x275633e82f513aa) (w 0x1bec236853f1f2d 0x32406080b50a1a 0x1aea7cbc7a3018a 0xe6c641841d0612)) (q (w 0x23c2641c6d10a9e 0x31c37d48f18a0a 0x87c315508b816e 0xe1210fc5b90b66) (w 0x255c1a0508d8ef6 0x13ec2b149578676 0xaf40c38262a11f 0x347c4a250919486)))) (q (q (q (w 0x142c27b82af0582 0x11b474584889a3f 0x10e429a8562a127 0x420e25d9082a12b) (w 0x32aa84bc54d1955 0x5e448650998a92 0x426e3668b5c921b 0x4aa84ec6570919)) (q (w 0xb0434a412b8d86 0x275a84fc7451c0a 0x347c54e50a18cae 0x175433e89b91c0e) (w 0x428685086929a3f 0x1bca851c0f3128d 0x3b3c60950a5816a 0xe345fe4c138afa))) (q (q (w 0x7b45c28e36a14f 0x42a627d88e2970b 0x15aa48bc91708f5 0x42b621790ab89fe) (w 0x11fa81fc395207d 0x106404d50af804e 0x42ce0b790b18146 0x126285ac539091d)) (q (w 0x44285bc5b30842 0x410a85cc055006e 0xe5453450bb816a 0x42f661c90ae94d3) (w 0xc92525c51d1495 0x44285fc1eb03c2 0x2412860c05501be 0x2bc0a050c385da))))) (q (q (q (q (w 0x1396272812ea18b 0x4182764cec90ac9 0x14411c50c784b6 0x1cec37d874901c2) (w 0xc9419082050e86 0x432e25b8572a193 0xba60a182e90291 0xd627a2cf4504f9)) (q (w 0xaec66050cd87ba 0x433e2a4849c9983 0x852868c2530381 0x432a869c1c5195a) (w 0xaec62150cb8a42 0x435e3668b7ca1ab 0x436627d8bad0ad5 0x127a2f9c5f31dc1))) (q (q (w 0xf5c29750db81e2 0x105c85350dd87a6 0x429e2d9821f07a6 0x89c1a082a50d29) (w 0x437e33e85d51892 0x2261ea85250111 0xc52112c225011d 0x1a0c53350e1853a)) (q (w 0x1de43bd875517b2 0x15ec2a48efea1c7 0x217c1ec50e58aea 0x2a5c5258c36a1cf) (w 0x2dfa61bc4a321ca 0xcf2872c5d50b7a 0x2c142c9433d8596 0x12c433d50e982d6)))) (q (q (q (w 0xbe417d8b40a1d7 0x26460e98990a1db 0x2482871d0e30709 0x1b8c6b050ef8c02) (w 0x43ce2298ab8a1e3 0x30aa87ac54f2135 0x108c112504da09a 0x16c02a86f4844b)) (q (w 0x43de25484988847 0xe6287cc4b318a5 0x204a820cf352082 0x1ccc0f250fb8d9e) (w 0x2d7287ec27f04fa 0xbd487650ff8d9e 0x23de20a88f6a1db 0x159a0f7c1ef1dcd))) (q (q (w 0x2dc46104567887e 0x2fc422483d89843 0x11ec00c8ae48893 0x440601d8de29dcf) (w 0x1aaa552c54f1549 0x95c6f949f993f2 0x187c2aa8b5a9be7 0x28461a28a1096b7)) (q (w 0xc927f2cfe50d55 0xc41c4510382ba 0x158a882c3ad076a 0x442629e9107884e) (w 0xa4434984cb1241 0x132e33e88ed133a 0x11ea885c0f51da9 0x127a586c0c7161a)))))) (q (q (q (q (q (w 0x574621510d872e 0x443e07c828a9887 0x44460ba82570145 0x1652725ce431c95) (w 0x3b3c354511383c6 0x251415c82fca22b 0x1aac49082111e62 0x1da63c087690cfa)) (q (w 0xc8a798c6e51495 0x56c657511783be 0x44661658336995f 0x15ca88dc1df1b29) (w 0x108c3c2511d82e2 0x4486111862aa23f 0x448e1b18a6f1745 0x222667c5cb199d))) (q (q (w 0x2772044c16d0012 0x27762be8b73171a 0x9601283f906d9 0x244a1fcc0c52149) (w 0x7c47d749138806 0x153c24c41f1853a 0x264e03a89929f5f 0x2ec00380650f9d)) (q (w 0x2ee26384b50cd2 0x123c244865b1f49 0xe4e1c981b48f9f 0x2b0a0dac3970369) (w 0xb34404439781e6 0x19e44454ac3900e 0x33c4104fa58f6a 0xd2c37f50a5911e)))) (q (q (q (w 0x203c0d78cb28dff 0x119c24489210b36 0x78418f459b800a 0x24a420786aaa24b) (w 0x44942f187c10ea6 0x141427982b50cfa 0x19f434b82b51ca6 0x134c4d15125856a)) (q (w 0x1aa41038633081e 0x30cc1f4831f0d56 0x449e15a899d0cfa 0x1c2894c2b51731) (w 0x114c1e44071897e 0x2512896c35b2257 0xc8434d820507c2 0x44be63f8b6d064a))) (q (q (w 0x28a2208c2910821 0x792514c031005e 0x268239bc3870e6e 0x267434a868f07d2) (w 0x19f434b84d30cfa 0x1a3e49488ed081e 0x268656c8ce51211 0xa02645c1711915)) (q (w 0x33960718e3d0b3a 0x15942b484ef1bad 0x79413f4dd79baa 0x328c35e4e3d84fa) (w 0xd2455d4ca38caa 0x1d0c5a986fb1372 0x1a521a4c60f150a 0x2aee15c831f03c2))))) (q (q (q (q (w 0x9847b085a104f5 0x2cb429f8349090a 0x2aa41bd88ed1646 0x23942368348890b) (w 0x121417c86a51c6e 0xeb21a4c37b1552 0x31cc20385e3069e 0xf8469b434f8f02)) (q (w 0x1bd2242cb531372 0x25141a784071f06 0x123c244846d08de 0x1cfc6e887c91242) (w 0x24821a7c7430e8a 0x2cb647685a18422 0x902095c54b0255 0x149c646424183aa))) (q (q (w 0x1e563728794991b 0x17e269bc17920c9 0x1734626452b8a56 0x31361ca90b68bf3) (w 0x1cda6aec5c51ab9 0xdd485a47378076 0x245e1a589169f07 0x413a7d8c6db1f61)) (q (w 0x172468f504f85e6 0x18de31b86389a3f 0x2e321cecc830739 0x16fc4ee46398b7e) (w 0x22742e388d693bb 0x320e1ae83c8971b 0x2342803d0071089 0x34ea832c8d70b7e)))) (q (q (q (w 0x29341818ec51272 0x171c43850b5835e 0x5e46aa50b790ce 0x143398f36a263) (w 0x3e4e7c988449e6f 0x3c0679b91311e01 0x3360d780cd050d 0x31a279bc18f1d89)) (q (w 0x174c66b513187ca 0xd0c23c8fa70c22 0x37fc1744cd7856a 0x19cc40d45fd8bfa) (w 0x218633988609037 0x13726ffc0cf1061 0xdcc24684dd81b2 0x142423d8343078a))) (q (q (w 0x123603d84c308ce 0x206c4f187b512f5 0x52c40f8f57105a 0x37fc430481b82da) (w 0x5b440d848d15ea 0xb3478080051aaa 0x206e166884a891b 0x2b3a430c48d13e9)) (q (w 0x2bdc06c80e312f2 0x365c34f86e892f7 0x13ac57ac4f31d4e 0x11741e1834308f6) (w 0x172460e87f300f2 0x14cc33b84730ab2 0x13ac2828af49aab 0x11741e1834308f6))))))))) (q (q (q (q (q (q (q (q (w 0x5646aa87ef00f2 0x373c01881110296 0x14cc20480c7016e 0x25ec67d88ef06e6) (w 0x406c4af8af70b32 0x1423984810ab2 0x19dc16683a108ce 0x19cc780848d1036)) (q (w 0x212a22ec861106a 0x11ec24485411e7a 0xa6457c83730686 0x123622e8467059a) (w 0x20043ff867d1969 0x119c166848d102a 0x25ee2a0875490c3 0xf642cd8ebb09a2))) (q (q (w 0x246c40a838d0cfa 0x1ec416688611b26 0x18bc2e887bb0f2e 0xe8433985990b02) (w 0x134622e8e2d000a 0x205c84d8c8f1b89 0x323e2a5909a95eb 0x323c431835510f1)) (q (w 0xa646c9838d07b2 0x1efc71684d115ea 0x160422e862f0ba2 0x141d086730b32) (w 0x21e4863888c89a3 0x3f34246886311c6 0x123622e82cd0f2a 0x21842cd8ebb12f5)))) (q (q (q (w 0xb3440a88170cfa 0x1eb63d6800c92f7 0x205c006839310c1 0x166a1c9c45d0f5a) (w 0x205c4bd88610a7e 0xb341c9848d102a 0x435c0dc8bb68727 0x13440c181970726)) (q (w 0x1eec3cb87b108b6 0x1422e862f0ba2 0x19cc2cc85810742 0x12367628a4c8727) (w 0xe4c268c6731d65 0x1b9478585768727 0x13ac284859b8ab2 0x119c299853f1dce))) (q (q (w 0x130c4c085728f2f 0x306c5e047ad8ab2 0xf342798ef51c9a 0x1964693892c8f77) (w 0x365c2a28d9d0f5e 0x15646818cfb0812 0x38c16688e308ce 0x1424425454590f2)) (q (w 0x12c08b847b1302 0xa6457c839f0686 0x12042ac84c300f6 0xf5c22e8467059a) (w 0x24b2430c3930ffa 0x25ee44283d10706 0x1417a8ce51a89 0x25ec78a827e95eb))))) (q (q (q (q (w 0x119c00288850b3a 0x340c0718cfb0812 0x366c06387a692f7 0x340c002859d0706) (w 0x32a23d3c0e319f6 0x1bd41934c1b8a2e 0x17b41258c78864f 0x355635c896319cb)) (q (w 0x1eb627585090f59 0x1d4c5428da71a85 0x167e3c0859f0c1e 0x21826a1c6731069) (w 0x2164490486189a2 0x1ffc863880290b3 0xf0c1b98fa11442 0x60c1ae8253037a))) (q (q (w 0x205a1e1ce2d032a 0xe8436687bb0a8a 0x206c2c0845d0c5e 0x22343b088628a8b) (w 0x236441987a70192 0x1eec1c9855910f2 0xe8422e862f0b02 0x334c3b0c81b0186)) (q (w 0x288622e90f310c2 0x43cc5108cd3102d 0x28862a2886108ba 0x3c6a4bdc97b10c9) (w 0x5643d8904f1e7a 0x1e9c20487f10ba2 0x140718d031426 0x1aea3d3c7bb08ce)))) (q (q (q (w 0x187c2a881591282 0x25ec3d383d90fce 0x21841c985590ec2 0x18bc2c0881b0f76) (w 0xf0c3fe83a108ba 0x2884113825304aa 0x151440d845d08b6 0x1e5c8778ac08787)) (q (w 0x116c1d086e504a6 0x25ec57a88368a8b 0x16043dd83930a8a 0x3aec1d0845d0c5e) (w 0x119c40d8ef10cfa 0xbd455d859e8ec3 0x203c2a28803125e 0x3aec77887611002))) (q (q (w 0x119c1e1867d0f76 0x160422e862f0742 0x218a1e1c81b0726 0x151640b80c90ce6) (w 0x38b487981b9050d 0x33944b18d550eda 0xf0c430845d0a8a 0x1d8436685448ec3)) (q (w 0x19742d7454588ba 0x79c1c1906119f6 0x1a9468880d1017a 0x1ffc2cf91251866) (w 0x21641e884d11006 0x1eec75d8ef104e6 0xe842c0845d0c5e 0x119c00283c30ce6)))))) (q (q (q (q (q (w 0xf0e40d85450cfa 0xf0c40780c910b5 0x3fa21c9c3930ce6 0x3bc41c9879710b2) (w 0x151433e87bb1d76 0x18bc1d08467000a 0x206c2c0845d08b6 0x12241b982988727)) (q (w 0xf0e1c9845d08ce 0x206c22e845b0f59 0x2be2268c5330726 0xf0c268847b0686) (w 0xe4e1c9845d08ce 0xa641b984dd19f5 0xe4c421429988ba 0x1442285bf0787))) (q (q (w 0x1eec2c58bc089a3 0x137600284f31c9a 0x3b9a14cc2990ff9 0x155c654454597aa) (w 0xf5632983fb07aa 0x21da2cfc0c30531 0x7cc17682b71252 0x20c20f9c1fb1eaa)) (q (w 0xfec1ea859b20b6 0xb3424081f30bfe 0x116c329869f0726 0x167c78584d113d6) (w 0x1b941298ac10c02 0x7ce2ac829908ba 0x394c61982ab04c9 0x32414b41fb8cfa)))) (q (q (q (w 0x2ac0fd85e303c2 0x1e043c487c10cc2 0x220c57a8f3d0ea6 0x3bc433e8ebb0a8a) (w 0x2ae002846709ba 0x33ec1b9891b106d 0x307477880c71e0e 0xe8426e8fc108ce)) (q (w 0x17840f48e5283f7 0x246c4328d451a02 0xc401a811102ce 0x3a467d83731c4e) (w 0x1d54393878f0882 0x3bc460e81fb07a2 0x119c2ac84dd0186 0x166422e862f0742))) (q (q (w 0x212c0f9829909a2 0x2ac4684035859a 0xe8416681f3006a 0x16641c9845d0c5e) (w 0x3d2a01ac29909a2 0x2d7435b853312c6 0xa6422e86190d9a 0x2ae01a884d09a2)) (q (w 0x156443c83cb1a05 0x18bc26e829908ce 0x238c60e83a108ba 0x3a61e182cd006a) (w 0x6bc0648d3b10c5 0x134422e80e90496 0xd605580350532 0xd430c86cd1391))))) (q (q (q (q (w 0x117422d84d10156 0x323c77f89c8806b 0x722055c6cd0c32 0x194c22a836d0042) (w 0x92c2f68b690322 0x2ae36680ab1f16 0x12074d0111089 0x410442280352022)) (q (w 0x7a601a84810aa2 0x7ce0f486cd0d69 0x7ee41085c71055 0xa5e0028265819e) (w 0x214a14cc5171e71 0x3e2c14c82970ce6 0x7a484d861f07b2 0x2ac0f9862103b2))) (q (q (w 0x7ce002803508e6 0x19cc0b6829710a5 0x19dc2bb8571099a 0x3e2c36684550902) (w 0x11cc0f4909b03e6 0x214a14bc035000a 0x7ec2cb8195019e 0x17ac14b852507ea)) (q (w 0x7a484d8f8b03e6 0x236a0cac035000a 0x20ea0f4c89d0b9e 0x65442341f3806a) (w 0x65600281f30b9e 0x120f9c1211f65 0x34441e841fba016 0x32cc75d8ef10a7e)))) (q (q (q (w 0x21da14bc65908ce 0xb3424082971d2a 0x21e2015c1b10056 0x3a5214bc4811d2a) (w 0x14fc3c042998902 0x1e647058cb3056f 0x21dc33e8ebb0cc2 0xa5c015829910ce)) (q (w 0x16042cc8467059a 0x3bc415b402b8362 0x3aec33087991966 0x206c2cc84670cfa) (w 0xac12d81b10b02 0x6544268035032a 0x145778673106a 0x2bbc002402b806a))) (q (q (w 0x178a14cc035052f 0x3f243e489b91a3a 0x19f406880bd1a22 0xf4429f8fe4856f) (w 0x3c5c41b436d8fa6 0x240401580350902 0xe4e01a883b08ce 0x3bc475d892d07a1)) (q (w 0x119c44f87bb0cfa 0x16040ca81fb0c5e 0xf0e01a83930532 0x3bc42cc892d06d9) (w 0x18bc33e8ebb08ce 0xf2e01a839303f6 0xe9406380b7064d 0x3c5c43c8a1306ea))))))) (q (q (q (q (q (q (w 0x119c24083c30796 0xac0ca8035000a 0x654426402b8726 0x19cc15b8834832b) (w 0x119c77885810c5e 0xe4c015867d1d76 0x65401a81fb0532 0x656794836c8057)) (q (w 0x2114166802b1095 0xd441d80050b8e 0x394c0f389a68057 0x14344dc4035857a) (w 0xf4433e8e05213e 0x1a5a14cc7530f3a 0x229215bc67f09a6 0x37c4964327859a))) (q (q (w 0x10bc750436d8222 0xdb402a892c8727 0x2c07c90768787 0x21f4015887e8017) (w 0x1b9449e43cb9112 0x18c42038a3c87ab 0x24842b18a850422 0x23cc4a4444191da)) (q (w 0x3d4006445d8d9e 0xa4c148827c899b 0x13462a78caa8527 0x9122a2c59d1a59) (w 0x115c2bd424588c2 0x229a226ca99089a 0x3bba22bc2cd0cda 0x4ec4ce459f8812)))) (q (q (q (w 0x24823b0c1390b5f 0x3e2a203c407080a 0x8442d6476d8cd6 0x43341d8478f8412) (w 0x1b246b047978766 0x1e9e0a788308f3b 0xefe1df83f517f9 0x353a3d6c5a51245)) (q (w 0x1a3453e47b180e6 0x94458447bb835e 0x1cdc5088b848fff 0x366c5918cfb0b3a) (w 0x1676002846701ca 0x40820cbc1970391 0xb45144737983e 0x216e3678b7c90a7))) (q (q (w 0x391a430c45117f5 0x218e1bd853b150e 0x240608c8c851311 0x24be25780f11595) (w 0x250627985050f19 0x275a4bdc92d1819 0x284660a85050cb6 0x42aa2f4c1af0bd1)) (q (w 0x14e429a83d11632 0xffc2ff4a219d1e 0x390c72941fd83fa 0x4d42654a298bc2) (w 0x13bc7d98565133a 0x14ec59641358a76 0x2bd674387d2950f 0x2be62b186a30c7d))))) (q (q (q (q (w 0x1d542118fbf0765 0x1f3630a87cb0f9a 0x3302584c6cd1b15 0x57459e4b5d8466) (w 0x17545fa8b1896d3 0xd1c5b783b496fb 0xda61b4847e970b 0x2fca5e0d08b0e85)) (q (w 0x18a435e4bd580e6 0xf442f18e4c8c53 0x42fc72947c98f92 0x26e4208869697e7) (w 0x6d400644118cfa 0x6bc129910f003e 0x2fee75e8da4836b 0x15a20ffc02503fd))) (q (q (w 0x44bc2b54c0d884e 0x2c241fb8c389953 0x32ce037811a9873 0x13fc2b183e10d25) (w 0x3306039819687c3 0x334e67d81571b79 0xd5a672c2f30df1 0x2a6c4c44d2d8032)) (q (w 0x282254dc4b31daa 0x94c42d4be797ce 0x351657e8dc49a77 0x2ffa6aac5212239) (w 0x78483e4d9387ae 0x11a6cdc63b0c7e 0x154454a4047883e 0x15465468834883f)))) (q (q (q (w 0x20d2546c54b1219 0xf8c4f449fd93fa 0x2a56336884a93d3 0x369e84c909707b1) (w 0x1a1413082f90535 0x389e27e88ac9bff 0x3b324b8c6d912e1 0x1c3c06a8b2305e6)) (q (w 0x5c0c5872f0e5a 0x38b67db8f648e1f 0xf12193c66d064d 0x44340064e47a246) (w 0x3a3e28e83689d0f 0x3fa274ac0f52219 0x20ea750c53b1de2 0x24f2753c84720f6))) (q (q (w 0x16944e842d985b2 0x3ace2a98d92927b 0x192a75ec0c91079 0x3af2325c65314ba) (w 0x12f641d86e1097a 0x1ff252ec0c9115d 0x211c4df8ea7097a 0x23b41f08d00897b)) (q (w 0x84a766c67d006a 0x82c30781a11362 0x2cd41094eef85f6 0x82c30781a11de3) (w 0xb344544eff85f6 0x25f44a54f018cda 0xab45a5497d8aa6 0x3c1e1f28c189697)))))) (q (q (q (q (q (w 0x348c308869b0b1a 0x40e432b80d108f6 0x35da78ac25b09f6 0x96c482827f0412) (w 0x3c5e2a9849c9aef 0x15aa49dc51d1275 0x140c4164f29880a 0x3d2e0788b1e9e7b)) (q (w 0x2bda7aac0f71da9 0x3c0446d4f57a16a 0x97e12f8e349e03 0x33045ea87b10bfd) (w 0x1b9414f825318f2 0x153c5de4bd588b6 0xfee1fd85fe9c6b 0x394a5eac4ab17a9))) (q (q (w 0x93c2f94fa1857e 0x1cc2f48738849f 0x116c1af83d3000e 0x324c1ec45f397aa) (w 0x1b941dbc309076e 0x2ac655888348e73 0x138e2bc84e30af5 0x2f5645e802b115d)) (q (w 0x17fa649c02b1079 0x94c63c87b11982 0x211c2f986e5053e 0x209401588228be7) (w 0x31e428490848f63 0x1ec464982531142 0xa7c4258bd50dca 0xedc3728e291983)))) (q (q (q (w 0x11f46c543b78dca 0x2b044f5842119fa 0x12dc22d86e504a6 0x434223ec3b707b2) (w 0x74c0fc862d035e 0x94c5608c790bfe 0xf5c33886e5053e 0x211c1db847d0e72)) (q (w 0x29bc86783d883f3 0x17cc0fc84ab088e 0x93c5378f2483f3 0x12dc49d43b78dca) (w 0x22d401588a688fb 0x1ce4127848c8e73 0x263a49dc6e508fa 0x330201fc049007e))) (q (q (w 0x26163728e29130a 0x2f141528e5317a9 0xdc4762856d0672 0x261463c824f0ba6) (w 0xfc1cf82531572 0x116c372893b0b32 0xa7c23e884b07a6 0x93c56b862c807f)) (q (w 0x94c4bc89611582 0xedc01f83d30dca 0x20ec42385f303f2 0x7e62cf8a3c807f) (w 0x2f62046c16f0119 0xb041578a85211a 0x16fc2b5899d1796 0x19f445a88b30afa))))) (q (q (q (q (w 0xdc629e85370a76 0xa2407c88eb0019 0x2a1435443b79a62 0x2f2c16082af05da) (w 0x210c2b5899d076e 0x19cc1b88bbb108a 0x14dc0a8867d216a 0x12821b8c835142e)) (q (w 0x37dc07c89830776 0x23ac1db800d1d8a 0x36bc40c8d3105ae 0xede34f883b0a66) (w 0xdc41db83170995 0x19d441e4371906a 0x132e0348d52876f 0x20d41b884fb076d))) (q (q (w 0xf8422043719096 0xb0415781351372 0x4d6281867d133a 0x2c7a0ccc19904e1) (w 0x326c3fe42c181ee 0x140c3c38822876f 0x2c5c4ce444189f6 0x1104751456d91da)) (q (w 0x1a7c6d783b7097e 0x20ec25e87fd0582 0xf7c0e443b7807e 0x208a1efc25300f6) (w 0xeda220c4fb0a06 0xdc442587fd07be 0x210441a883b108e 0x144514371807e)))) (q (q (q (w 0x21321efc8b1076f 0x25222f9cf8f155a 0x17cc42683090d9e 0x19bc41a884706e2) (w 0xee42dc4371906a 0x3ec432585e9035e 0x20ec7628be30be2 0xc1c18188470db6)) (q (w 0x22d2181c3070206 0x417c45843b988ae 0x1b6c181894888af 0x90c19c4303908e) (w 0x3f3c3ab817e8bd3 0xb7c0818b070352 0x1b6c41d803f0606 0x13fc72d4103908e))) (q (q (w 0x17ce0628e6c8607 0x118a316c0b511f9 0x7bc6714463882e 0x1a3420e83bb19f2) (w 0x7be0d7891b0b6a 0x107433d86b12241 0xa1c48d85b503de 0x1ac433d41ef835e)) (q (w 0x10747d59121092a 0xa1c48d85b512f2 0x3de44414495835e 0x192e443887b10fe) (w 0x7be41b81ef0929 0x72a24ac5d52141 0xfcc231466f97ae 0x118e15c874487e7)))))))) (q (q (q (q (q (q (q (w 0x429a339ca6f1d0d 0x19ec35784b1071e 0x12c41c780990932 0x3bc035800c8ceb) (w 0x1a3608c811f18ce 0x502358c5d51355 0x358408044e589ca 0x387442081ef0dbe)) (q (w 0x3eaa080c84103de 0x40455189b5095a 0x20dc4bc884103de 0x92c07f8ce28203) (w 0x29f44bc838f0776 0x19ec05d85b90f76 0x20dc3348665035e 0xdd41a740bb83de))) (q (q (w 0x27ec05d40ff9446 0x40e441e43bb83de 0x1b7e33e84ad856a 0x19a441a89db0775) (w 0x212c0808667107a 0x21340f780bb0da6 0x2ee05d81ef0d8e 0x3f12080c1ab109d)) (q (w 0x187404c41ef8a6a 0x18762ea8b668777 0xda61ec895306d1 0x204c85284951051) (w 0x33c27d87fd1472 0x1994333883d0d96 0x35444238669106a 0x23344eb8898892b)))) (q (q (q (w 0x13ec2338a391aa2 0x211a369c7fd0cca 0x22a2369c6d30d8e 0x1b4e3698d510cce) (w 0x1d5e073837d091d 0x158a3c3c1ed01a9 0x18d472f47bb89de 0x213433e86930082)) (q (w 0x20fc4e584fb092a 0x212a49dc6631096 0x209224ac663092a 0x20d41dd85931a36) (w 0x22dc33486e104a6 0x12f424a884d04ee 0x212c05d87fd1276 0x265a1ddc9cb0cc6))) (q (q (w 0x329c3fe44958a12 0x387442343bb8776 0x19f42338cb48b27 0x24ec2c189a69277) (w 0x164c3fe4583856a 0x14b43fe493b9082 0x160c02049618d92 0x2ec4e58961109a)) (q (w 0x2cfc4264583906a 0xad4404852d0d92 0x20d449d88410b06 0x192a2c1c6691e3e) (w 0x19f424a8d651492 0x1b243328835109a 0x200c29684c50cd2 0x24ec31788410b06))))) (q (q (q (q (w 0x125637883bb1396 0x14b615a899b1085 0x62c3968e150ac5 0x13ec15a80d10c22) (w 0x17742ea85db0c6a 0xad427d869b0082 0xad44ce884d0da6 0x12544df89cb09f6)) (q (w 0x10641f83bb1072 0x26ec1ddc03720e1 0x212a24ac2f5199a 0x272c0208583a096) (w 0xbd481e84988083 0x9f41dd827a8c6b 0x364250427b84b6 0x2407e43bb999a))) (q (q (w 0x5a43da826e81fb 0x60c0c78259023e 0x34037801f038a 0x126424e849101e2) (w 0x35446188bb50d5e 0x2ec12d8317109a 0x384425a867b0cc6 0x33e42d8899084b3)) (q (w 0x6744dd44919506 0x87c248864b8b6a 0x2ec34f8665106a 0x2ec32582588d5f) (w 0x3c481e849c8c97 0x18d42d8801f001a 0x1abc32586010c8e 0x3844626825905ea)))) (q (q (q (w 0x20d43fe84b50cf6 0x7e02080bb0cd2 0x1ff425a8c3f1071 0x87a05dc01f0082) (w 0x40dc35f42598922 0x1b2c441888710f6 0x26405d867504b2 0x19ec33489cb08e6)) (q (w 0x12d4626801f0cca 0x127204cc0410ffa 0x7c41c40bb81e2 0x33c7b68900803f) (w 0x19a441a8099003e 0x272c02087fd096a 0x2ec266849c803f 0x29846008a5a8083))) (q (q (w 0x96627d8a1c8133 0x17545cc906d0d61 0x17547bd8b428923 0xa9468945b189f6) (w 0x16da31ac4fb1622 0x142434945b7a242 0x192e071883e8c8f 0x19d643f82bb1049)) (q (w 0x21fa226c1710899 0x2a7a357c87d059a 0x172c1a58eab14fe 0x188c2aa86b48d63) (w 0x211c12c884a8c47 0x20966dd87f28da7 0x34a480c6091c09 0x16640ce8ea90402)))))) (q (q (q (q (q (w 0x26fc75e801e9277 0x2cfc421401f8cce 0x260e58a890492c3 0x4424c2c25117c9) (w 0x1d4c3b749918846 0x265e37188408edf 0xc7615e831d0d29 0x266e3648adf1075)) (q (w 0x26ae24c8e8d1c91 0x105c54049b58a9e 0x364c5ff86b507a6 0xaec2d790d493d7) (w 0xec1018de28b5f 0x420441c49fb8c7a 0x288e8438b98942f 0x15c42bc816d0a61))) (q (q (w 0x437a1e9c3d707a6 0x163a524c6e302f2 0xf1603d83c50686 0x199441a8ee31019) (w 0x198c425867d0cd2 0x2ccc1b983c48b1f 0x3c7c2be85d50b7a 0xf1641d884b0982)) (q (w 0xf14334c01f1089 0x20ea1e2c6630b1e 0x20421e2c3c5142e 0x13041e285931546) (w 0xf164cd884d1076 0xf12260c5d51445 0x163e41e89bf0192 0x164e43989ff0fcd)))) (q (q (q (w 0x12f22c7c6670b1d 0x210436b884b04b2 0x266e41c867b0b1e 0x39cc50e84ff21c5) (w 0x288e33e85bd0afa 0x7c453858f1146 0x2acc45188ad1a82 0x12f42c7801f1336)) (q (w 0x20e433d86d7187e 0x288a25ec6651086 0x119c66f458f8c06 0x266e1778ce48daf) (w 0x1a72511c3631ded 0xb5c41a46438c86 0x26604c883485af 0x29862ea85db1fed))) (q (q (w 0x7253ec2271bcd 0x177c3c2401d8432 0x32c69386f511fa 0x1a6c32b867f0172) (w 0x96c15f8d230d2e 0x29fe29c85628433 0x100c5274a818856 0x293e15f82190d2e)) (q (w 0x3aec349858b1dcd 0x151413f4a8388ce 0x33ec00c8a830cb2 0x13ec00286d70b3a) (w 0x16765b18ec68a8b 0x2a0e0d081a31781 0x2a7e4768d010ed1 0x2a8e68f8e011439))))) (q (q (q (q (w 0x3abc2a082fb0531 0x372c49089291eee 0x2d4431f4ab98cfa 0x10c83c4adf8c16) (w 0x11c0428a2d0136 0x40e45d889b8945b 0x14dc33e84fb090a 0x2fcc75b4b078a7a)) (q (w 0x25c622a89709623 0x2c5e3108cc30d6d 0x41325b1cd7d223d 0x15925b3c3d70aa6) (w 0x12ec7474bb189de 0x123c6bd8e76976b 0x2d3c31f4bbb890a 0x2cfc3164bcb8c16))) (q (q (w 0x19f452182ad04ba 0x1cfc05a86f497cb 0x2eec1d48bcb17ca 0x31cc02a867d1486) (w 0x147c64bbb8b9e 0x6ce36d81b297e7 0x30061bd85c72055 0x37a447a85a51359)) (q (w 0x30cc0ee826291eb 0x98e15890bf064a 0x26b64f484310769 0x20d247bc8f71a6d) (w 0x63441a42e185c2 0x23a64748834831b 0x20d2164c2c91069 0x9c441a42d585aa)))) (q (q (q (w 0x23ae475883484e3 0xbaa0c9c1931069 0xb3c41a42eb84ce 0x66e133819a859f) (w 0x20d2172c2e51069 0xb4441a4a019402 0x296e52d883485a3 0x20d20ebc26703ad)) (q (w 0x298c41a4b87970e 0x30c6640883494c7 0x20d2626ccdd1069 0x39a441a4bed97da) (w 0x29c6538883498f3 0xe9a640cd871069 0x161441a43a784ce 0x33061338db08b0b))) (q (q (w 0x20d2661cf7f1069 0x30b441a494d929a 0x8f611e8834985b 0x17f2174c26705d1) (w 0xb6441a426784ce 0x17f67ab883485b3 0x20d20ccc1991069 0x18d441a45b18b62)) (q (w 0x1ac635888348c6b 0x26bc59a82a9196d 0x2d9a154c14f05ea 0x103c44d4835895e) (w 0x32de33e86a911da 0x4be09784e71b25 0x17ac32983ed0b2d 0x139e7228cfe87db))))))) (q (q (q (q (q (q (w 0x3a2c1488b4f1d25 0x24a47298e070c7a 0x17ae33e8eaf1242 0x158a10cc5030431) (w 0x140c10c8539149e 0x194e825883c8433 0x12ac552841d1f5d 0x35340064a4fa0d6)) (q (w 0x337e5ae87ee99bb 0x3d044a283510c39 0x293230ec5d51c9a 0x1240064ce3929a) (w 0xa2414388eb015e 0x12ac5e84049929a 0xad42de84c097a3 0x118e155846299cb))) (q (q (w 0x152e2a585171915 0x17aa598c4a51661 0x29547d04cfd8baa 0x433c5f8849e9a9b) (w 0x11f46d38f9c9aa3 0x2bc2744d538956 0x354c1ec8549093a 0x13a6255847d10be)) (q (w 0x13a428e851321cd 0x232c50e88d489d3 0x2fc26a9c8d711b2 0x123a6b0c5150a46) (w 0x2ae268bcc071a2e 0xcb435e4ab99a82 0x3404494432d8d6a 0x361e0ba85509af7)))) (q (q (q (w 0x3a226c5c5530d69 0x37543c24d9389d6 0x369e06281090dea 0x210441b829f1071) (w 0xa7e17b82fb1096 0x5226d8c7b1105d 0xfbc48644e589ca 0x245a486c54f1a6e)) (q (w 0x15aa5cec34b173a 0x20e4420843f1a16 0x30cc1f485e29b77 0x25126e5c2b50d2e) (w 0x30647264dd59722 0x1b3c2f44c19879a 0x17142be8ec08bd3 0x17062e089d89bd3))) (q (q (w 0x269c708c99b11f5 0x163a724c0d104f6 0x55459e4e5ba06e 0xad466b8d1282ab) (w 0x83410889b299af 0x1a042ea8d208423 0x39a634b8d230d36 0x23ca6f0cde10ad5)) (q (w 0xafc43b4e6d831a 0xfbc2974e77903a 0x14be15f869a87df 0x192e704864b10d5) (w 0x38cc4e887ad1c61 0x3143d6c53b01c6 0x30a661485969c13 0x1222711ce231099))))) (q (q (q (q (w 0x14e430283811386 0x248e29d89229387 0x432a09ac53b0269 0x2c441904e3388b6) (w 0x122c07182fc9623 0x268c0ca846d0ed6 0xbf601886fc832b 0x37523b5c43b208d)) (q (w 0x13fc27781e1172a 0x30cc0ae873d064a 0x78633e82b5133a 0x25ba6eac5371761) (w 0x2ebc37c8bd70b42 0x178c88487c10f8e 0x14a460445a18d22 0x1f0622885708bc7))) (q (q (w 0x8c413781e70c79 0x7ac2d0463d8562 0x13ec4dc83e10522 0x168633e88ed2072) (w 0x423a3e3c0810291 0x7744d34c098872 0x3a3621c8fb89d0f 0x314a747c4290c75)) (q (w 0x2cc1544c53895e 0xaa6064827a8167 0x180c5e58dc31d85 0x3a8e88b83209d27) (w 0x43c37d8e2f1b3d 0xed423581390022 0xd142178d9d0726 0x26e41bf81eb175e)))) (q (q (q (w 0x14f427d9039160e 0x11ae33e85c70a6e 0x80e5a782031d85 0x2c1e2028e9b1db9) (w 0x2d026cec0f90941 0x37c1498281033e 0x26cc01b8904833f 0x96c6918e48806f)) (q (w 0x19646914d9f856a 0x3e9c34c8d129c5f 0xb4a34cc4fb056a 0x114c2f7895b162e) (w 0xe1630a838488a7 0x3c241348e070c39 0x17be2ea867d13a6 0x17a30ac2d704e1))) (q (q (w 0x1e143818eb10ed6 0x1c0e05e8edb0de6 0x175c2e58b250192 0x3b9470b869c8baf) (w 0x2c5e29386c320d6 0x10e41d680310bad 0xc438145d78b96 0x2c9458784f9075a)) (q (w 0x60c58e40318872 0x385e75891068e07 0x1792724c1eb2225 0x3a6e23484771406) (w 0x2e5c33084d70bc9 0x9b41358e9b08f6 0xe242fc426b83ce 0x1de473580010026)))))) (q (q (q (q (q (w 0x11a41e887550e62 0x17e21c4c65b18ea 0x1512201c3b50806 0x206c6de88ef0a72) (w 0x14240678bec89af 0x1b0c09587c08a8b 0x2562095c4ab0a9e 0x287c75f47c18a46)) (q (w 0xb747b484ab15fe 0x3e62477c6dd0ab2 0x5cc27488ef1bf6 0x23be36e84ab1526) (w 0x1b742558aff07b1 0x19b432988ef10be 0x23be4e0865290bf 0x6ec05f49598cda))) (q (q (w 0x149c0b98c9705be 0x201c42885811982 0x19b44ac8ac30a9a 0x13b20ddcf8d0192) (w 0x13b6331884910be 0x35a46fd8cc1100d 0x277c427880e90a3 0x4a42e981d913b2)) (q (w 0x33040b98c9705be 0x241c0d9866b101a 0x32440283d90a2a 0x13b40dd885f0dba) (w 0x23bc428883d2096 0x33c3fd41298cda 0x5cc05f41b385be 0x1a742fa80bf9982)))) (q (q (q (w 0x6cc09486dd0a46 0x2fa276c66d100e 0x145434e86430bee 0x201c0d984ed07b2) (w 0x19b409481bb0dba 0x2564336883d0192 0x64c00640bf9f32 0x2ce86080b28367)) (q (w 0x3fd20ddc0371d51 0xe12d8003014e 0x9e4276c46f156d 0x38344d942798e6e) (w 0x9dc40d451585f6 0x236c0ae885484ef 0x148e44388111186 0x3abc74282f71ba1))) (q (q (w 0x274c3018cbb188e 0x150420945f58cfa 0x3ada209c4070c1a 0x173440245f79df6) (w 0x12ac7444643901a 0xeb400882fc909f 0x34447d42fd876a 0x214612d90611336)) (q (w 0x1f964798cf50fc9 0x32c09b8dff1a41 0x267401a8515134e 0x449a42fc2bf0cfa) (w 0xd47ca48ef85ea 0x2fac43448fb85f6 0x256627d883c920f 0x389c41849d99096))))) (q (q (q (q (w 0x3a443a149df8882 0x2a4e067881e943f 0x2b0e45782cd1179 0x2fae2da8f110b71) (w 0x21aa64bc43f1b51 0x33d643688690056 0x18f26d4c38f148d 0x1af480588470c02)) (q (w 0xe8413e82ed10a2 0x5e4642485184b6 0x10f47894e0d895e 0x39ae037898a9c4f) (w 0x2c442318b4f1771 0x2f7c6ea878107a2 0xf02588c67d02be 0x36b435b4b4f97a6))) (q (q (w 0x20fc70688409773 0x5e46d1800c97a7 0x20fc5e98841095e 0x1c0e1a5870297a7) (w 0x90e37282430681 0x21040bc84af1bd5 0x2f4e41f8bd301ea 0x234a0ccc2d50331)) (q (w 0x28344124dd5933a 0x219c21c8872904b 0x20940ba811501ee 0xb6636d82d8941b) (w 0xa8c08a80af0999 0x23cc19b8939037a 0x5ac30a88eb031a 0x36b435e40af85ae)))) (q (q (q (w 0x23cc24989fd0662 0x64c0378c8511d6 0x3c407a800d0332 0x189c1cd42a39986) (w 0xcc635e84a10c4a 0x124e2998db90ac9 0x2a6c4fe832b0662 0x6f447983368657)) (q (w 0x1d41958271031a 0x1104151811500ca 0x330c7cc884b015e 0x20942b541bd9fe6) (w 0x9c2195c14b0547 0x23cc1948331831a 0xcbc5dc4329837a 0x64c47589fd0666))) (q (q (w 0xca458f80f5001a 0x5d41958f4b00f6 0x212c0578441037a 0x2fe2057cff31f32) (w 0x25a46a181931296 0x6f67a584b300f6 0x43ec5e284410925 0x212c0c683299b0e)) (w 0x25a47f980af1f32 0xcae5e9883f015e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3763428555252654506003),(2,66527433515093),(5,69521425950597087592112275),(14,72240992355726661814173829),(15,2040039),(18,116561655931021),(21,123703179010133),(24,153824911779833403485679381631101391011844),(26,572025875844210733),(27,34088551882759),(31,8301904128510815764552),(32,999917878961709188),(34,13825794191),(35,126457260597391),(36,9408686254937668280372),(40,144128933447737351),(41,4169432575156477370375),(49,9799082121),(51,8449622213886123122823),(54,2555860939762476901350322098241609),(56,959377231817392261),(59,972865490710495248),(62,508942495712141344),(68,1013422626637553797),(70,1153027619761135761),(75,1153027619761135769),(76,9445881489757880590388),(78,7674552683927042113669),(85,631422266118165427859403776105),(86,1270064574820999191),(87,77077876405968023497482292),(89,38386088290163452388024345),(93,999917878961709203),(95,16980385985),(102,139654084747447),(105,1144046262251012262),(109,34088551653395),(110,983092),(116,126457259958377),(117,212944427136656475319624056836),(118,3173083187703512612868),(126,100065759912069),(127,778601282009859692592451802333586330252427369107312459820),(128,16175128751),(129,76776124467325591144497224),(130,963870386218524806),(147,120407060562067),(148,1139543211976958005),(149,9408979012007419896009),(151,77380661375804225942151314),(154,38388006895679900590964765),(159,549710361042796223809450090504),(170,4612122914325855969297),(177,57180443811892),(178,1121520012810723478),(190,79169199546393),(198,11611185204),(201,11074052148),(202,11601918239147480104742537701976965884848447537177),(203,125905893654661),(204,106114483003444),(205,1026915284114505781),(207,1298227737636726419469286296985607),(210,123152013983796),(217,90719508283444),(218,1085494518219284663),(221,252558508504491642501588156455),(222,72845713686606737757642804),(225,53198861120723673651134532),(229,14905541230836763238432),(231,4612140929824212983837),(232,220455974060076),(235,1135011021691519029),(240,4686035998006323879961),(242,1324114369768120326),(244,9298239987019668201577),(246,1324114371378864147),(247,53332421566486),(248,12819341489),(249,698236568946338024480699547666),(252,2576175538527602074710204653879340),(253,1080973869852581973),(254,138554371768461),(255,584371778990724007074964283556),(257,4685968447862754123823),(261,30239925592079),(263,563000536124137532),(264,61026586763311),(266,1035927980860309638),(268,4612122915423690072093),(269,1153027619224346784),(271,1144046262251274438),(274,16040190086),(278,8032113996839893140672429026410520),(286,707149263868567604),(287,16174760113),(288,7121222419309793493125),(289,8892344059559652221088),(290,72846082454832482526281868),(295,9445818445962919026861),(300,4686036006804833181781),(303,549493036447866899),(305,562985691106353184),(306,69520614028098730736656437),(307,623994324093756124719844925493),(308,4685981960860726730799),(309,18611402973729130007254698126282760229),(312,12617809972),(315,4685909891720541708343),(316,17115575196125202663735135928985116676),(317,3173222820734921252888),(326,824228557643063383),(329,33539064520726),(331,1026930674324136021),(332,21104030014089462360109902238228889646),(335,572025328839942191),(337,8855337954477406388256),(340,387356301359243317),(347,68725852823612),(352,118210990366873),(355,9298240002967754309765),(356,106115557187636),(357,106115557081245),(358,16979255381),(359,103916399468596),(360,139100905914420),(361,139100905914525),(362,106115557072948),(363,106115556941876),(364,1139543209829204020),(366,2072790),(368,103915459944500),(369,9408690758537899704456),(370,139100905775156),(371,77380661434357069687218333),(372,623988277804234894565610455093),(373,9298010295745312423989),(382,15089905070641024368658),(384,118478567708927282362368006),(385,314474553005990655443782287404),(390,140203236188296),(391,76774759444280291420520502),(398,563017027187785773),(403,139103522553943),(404,5172611200110301168890105538814004),(405,9408708756441720864820),(406,1148548761762930849),(408,12617883700),(414,77378373754329416970010781),(420,2576175538225112369901912153579564),(423,172884213794311043373052668386732539232300),(425,8523301091694270054553),(426,1842020082055045173),(432,1062975420436652196),(436,8043753310768690602117),(437,1031445275444158597),(438,15089819488501457166344),(439,1026935627428962436),(440,7121267437711665987636),(450,498227553768943085896983434676336578854958),(452,1349336658925447493042737410831333123315761204),(457,436895898267099168),(459,127005875183751),(462,42373807876991340385280623517013000326),(465,631425893485956101556803969174),(467,1008889885857849397),(475,8265096174670315257943),(476,139103657705574),(477,67103315980346163873636405),(479,68916926151808524284928198),(481,15089819498398605377561),(482,136904297742360),(485,9150598488138068787264),(488,224306412503116),(489,5192920848324896140774745310879897),(490,1085491218207965344),(495,8265105231898489978976),(496,563017030140936269),(501,1121520015226888349),(502,9445818459157326856356),(503,9298167940976811319452),(505,8855513638850856026253),(507,9408974517204422500559),(508,216057591832582),(509,1135037413527888044),(513,299612925304997159177395142664),(515,69827377635407),(518,454899300049502253),(520,314474552304838721562902642716),(521,4686036001306335371334),(525,118761685901462),(527,77380661380305078804144288),(529,1787969185918369801),(544,954848891298914397),(545,6815166954715201037145109479039009),(547,1013428127551529143),(548,72845824385093275844419720),(550,77379554481080116186423441),(552,123709689569481),(553,77380661434357069687365789),(555,139103255052384),(558,1148550409084174508),(561,1842040971433844782),(565,172884214037719770494090109832689462353966),(568,14351972260597132320786),(574,123709353992393),(578,4686036001855420047430),(582,127006546518188),(584,65289853135177458511552572),(586,38386567995586860485615640),(589,8191327264454791602311),(598,7821982504282990583861),(604,139104932864213),(606,9187451442783624691776),(608,4612194982366664106044),(613,1085478024068391047),(614,968358042658816132),(616,1148541614534877319),(619,20106541052833911133917054280361279492),(620,29017651143494064922656795),(621,14757823148216879308818),(622,37783396479476191304785992),(625,9445746396066469249184),(626,6936813529216949829772),(627,269899643983874461590041829422),(628,123709488275657),(630,463918595274096659),(632,436899197472735261),(634,123705863905296),(640,436891499951816733),(643,508966138500735047),(647,14905541237437054328885),(650,572024226576769071),(657,623994323614014656020375576624),(661,9445872489157440684189),(662,8412278309693558366261),(663,563009333223661597),(674,4612231009513341788189),(675,12913288357382778961998),(677,9408924968811823866001),(680,1148550409083945012),(691,4169401061505434361873),(694,58337164770965571198763100),(703,213861857525859),(705,14362312789),(706,106115557154868),(711,314474553079777633937912414280),(713,72542264440274665255387161),(717,72846082666534654589804572),(718,34155991687203214269472790),(719,69827377619015),(720,314474553042870632792386609225),(727,572025876515315741),(728,37783101295547713162223668),(731,76775645023129110087983270),(733,819740904289640502),(736,486445391383535689),(747,153825742628470310993020911248502264242180),(753,7859236316688711655569),(754,37480832969667857997201452),(755,37480722248663321169739820),(756,9408924951217691918511),(757,4686036006805437251688),(759,38388006967746842961027137),(761,3320765255823653019654),(762,38388006967746843095261249),(763,122106193817089299280568383),(764,4464566976134219612168),(765,7822320286348798533641),(766,72543961761470703555387444),(776,563000534983155748),(778,106113879220276),(779,38085258954455229361668140),(782,2535581006341135234067634657280044),(785,1153061707843297487),(788,77077876473537964384174254),(790,30225359338372845508173830),(794,37782769240641387679481908),(795,6571810230749138735093132105924657),(796,36573806527539157284364295),(798,34156213156219589218418733),(801,8412616101108034379800),(802,1148557008704118973),(803,563017030879059997),(805,117659958190103),(809,16980295892),(820,2039910),(823,314470925711986937148620578848),(825,8523368657783106977924),(826,7896071240446439505981),(828,7084252354570109820981),(835,1015860),(836,633902372972501819285100224537),(838,972878135564640401),(839,38388006963242141405921340),(844,4612140935321771057205),(849,140200484135007),(855,1139528367697559616),(856,4612194980716322824244),(863,1157565308677881920),(873,9298239946885950087253),(874,495452590638293065),(875,563003285574426692),(879,7821991513131512766517),(887,213856219611140),(888,2039932),(889,216055242866692),(890,218254266122244),(891,508960090381033489),(892,213858904293420),(893,222652312633348),(894,224851335888900),(895,3984965149814021595209),(897,6087893975317026086985),(898,4686035998007800537120),(899,3285261),(900,136905371680792),(902,3252501),(903,2028456387321843234921523731202072),(904,3350805),(905,1085491218207924381),(906,1000293939306824141793743487026),(907,1157557610485874752),(908,3219739),(910,3318043),(911,3350811),(914,3318049),(915,3350817),(917,3219749),(918,3252517),(920,3350821),(922,3252519),(923,2089303610390326816050881071562756),(924,8486515701484524347494),(925,216057927548972),(926,572024227247915055),(927,217707194990636),(928,3136207730449156767750),(929,222105241501740),(930,224854020571180),(933,14610325736477352624144),(934,3285297),(936,167681563672652),(937,213861052039244),(938,216060075294796),(939,423386198628032519),(942,37479061866046405432672284),(944,69827377242141),(945,2361467000100808409132),(947,4648863265240792809516),(948,314474552378742799696000426038),(949,436900845800923153),(950,1139537162984693865),(951,30226466282644251840389124),(952,3252549),(953,3318085),(955,3187015),(957,3252551),(958,3318087),(960,222657145061452),(961,14647120165776485146642),(962,217709342736460),(963,5963711797206095146526712759779332),(964,218259904036963),(965,224307217989731),(966,33853465129440271045066768),(967,468430990793498671),(968,119687788577355255106830352),(969,3318097),(970,1085491218744877209),(971,802216581217963555740656402436),(972,222108194734179),(973,247607655189311302961954177030),(974,140204444491991),(977,3318109),(979,9297861642865567080473),(980,572024230469156911),(981,3318111),(982,4685909891718528049156),(984,8301998720048258031644),(985,959377234770149510),(986,1134992872366907445),(987,8892362091551219982469),(988,140202833862860),(989,563003286044237904),(990,4169432579003291901989),(992,9445872508951267483836),(994,3285357),(995,8117414157133615865989),(996,1010196855121254340687550840876),(998,171520924371698959144977193805692927156242),(999,88859885128365020432351286),(1002,9445881516151260635312),(1003,9445881505702947012790),(1004,14647106647829904506884),(1005,314470623664994976676645617668),(1006,508960088569397265),(1010,77077544265492757419892883),(1023,869299194304897169),(1033,1153061705292685465),(1037,8322211925),(1042,1080973871396167761),(1050,77077507516136843392909465),(1063,68010268698601747129802897),(1064,2843671720773511035314316640097123214882676758),(1065,47832446869511),(1066,562985691106377760),(1067,127005875183748),(1068,38388006931717495716503634),(1069,9408924972109620846768),(1070,1080947480969519157),(1071,4686035999654920232989),(1072,8302016736648811298949),(1073,55313042188794999574552649),(1101,3542202753600629358668),(1116,968380035039068307),(1122,106113677860960),(1138,463922444504809545),(1139,463924093772251215),(1140,95118292983860),(1141,12617556020),(1142,69827377741886),(1143,4686036000755102965813),(1144,563012081533165641),(1145,140200686117036),(1146,38387195238944507204976679),(1147,77077323008161510090875033),(1148,138544975421525),(1149,14905541237433698803765),(1150,30225359338372845508116486),(1151,8117549265122436989068),(1152,314474553079813667132507897902),(1153,423386197889835033),(1154,34088551882774),(1155,9298113876332685008950),(1156,495453140528439366),(1157,7969682573058013659200),(1158,77077323008161509956657305),(1159,4464621033075656753200),(1160,977365238222078024),(1161,468430991934496847),(1162,1153040264077443126),(1163,3837377681477190885412),(1164,8006751703236677795904),(1165,15503769783),(1166,127008023060646),(1167,1040449724912951449),(1168,69827377872990),(1169,572017632325853206),(1170,1040432127760121943),(1171,119307280056392),(1172,69827377872958),(1173,77380661308244735987212496),(1174,224855832338438),(1175,1148541614467260563),(1176,8486529217774857560160),(1177,106113677860892),(1178,88521223381056),(1179,7969682573058013397020),(1181,76775645023047735891517446),(1182,314470321470447071964445335577),(1183,436899746289295377),(1184,309518863286488021993932832784),(1185,9445872508951536042172),(1186,3320765255823988736044),(1187,12282151047),(1188,1153054008711561404),(1189,968384434159108228),(1190,1148522920622137396),(1191,140200686051478),(1192,55313042229327946379411543),(1193,121510330744989),(1194,972890232944377992),(1195,9445602263833949544608),(1196,116556621946973),(1197,9445872508949925167261),(1198,972894631259349149),(1199,8855464059666629992472),(1200,1026890542418370620),(1201,140200551833772),(1202,9297843613625530097688),(1203,105015239254048),(1204,132504104501384),(1205,725165861937872960),(1206,4685909891720541552693),(1207,69825498669118),(1208,9335137992517187469517),(1209,1139532215585702045),(1210,1144019321397624999),(1211,8892402623948336406704),(1212,15503646870),(1213,30830781623002576042795014),(1214,631415919036265033522105000068),(1215,8523287566048020906046),(1216,88520954478620),(1217,14646994047942407692292),(1218,1153027620096680081),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1222,572010484829126688),(1223,132504104517768),(1224,14647043574892045975570),(1225,132502292471953),(1226,8892371088852520714312),(1227,141303955857504),(1228,563017030140600349),(1229,1751935993403334700),(1230,69827377725500),(1231,571992890495352870),(1232,7423673912400549873440004898406470),(1233,33854018585810625662386222),(1234,1153054011731583152),(1235,32989040255012),(1236,178676679950412),(1237,77380661330763833635692744),(1238,37783433377475084505653256),(1239,571992890495336480),(1240,468430989786751023),(1241,34088551882790),(1242,77380661330765482903134408),(1243,51682885673030),(1244,69827377856604),(1245,571992890495377446),(1246,1139543209829179545),(1247,2039860),(1248,123709488111769),(1249,4169432591650964299855),(1250,8855464076159572877366),(1251,508960090381426720),(1252,1153054011731607725),(1253,2039892),(1254,77380550699847784177729740),(1255,4058752127208035762198),(1256,4685909891719534927897),(1257,563017031214440493),(1258,4686036006802416959543),(1259,454914145604223049),(1260,138552692973661),(1261,4686035998007666155573),(1262,20106662774517447867734071207283277828),(1263,1135023664799686749),(1264,77380550699847784177467564),(1265,1013398437112283152),(1266,1035913683047981109),(1267,8412616117598292582454),(1268,68727664648261),(1269,42540468503560562944404174660529979548),(1270,9150233644883486449689),(1271,1026930671908069381),(1272,563017031214735452),(1273,4169432588350818664516),(1274,10201243701),(1275,37783101264013718066831385),(1276,38387379737914290452594750),(1277,2292184664666115913716299511201831),(1278,106115557081140),(1279,508942496047505425),(1280,103915527053364),(1281,68725651431484),(1282,563000536661000252),(1283,4169401060404647960601),(1284,4169419070955336572998),(1285,105565935550637),(1286,4868310679546705728334973842890806),(1287,572008833883758630),(1288,4612154448319676522569),(1289,391858252256043033),(1290,436900846606229533),(1291,136904298799168),(1292,572010484829167686),(1293,3210048751038498021398),(1294,572025879736918108),(1295,14905532220887924064300),(1296,15053106176229332672544),(1297,569517707961699957207395778693),(1298,30240126844950),(1299,123708548292761),(1300,4686036001857030864941),(1301,391851654179504153),(1302,569512871704852527901645709457),(1303,572010485164728352),(1304,1040437078246555702),(1305,563009333223759901),(1306,76773873955536453938364563),(1307,84122438541446),(1308,140754200109209),(1309,118757524570145),(1310,33854018585804027250196524),(1311,139646366089276),(1312,1143983031003390005),(1313,563017031214342189),(1314,4649007398023202455628),(1315,1148541614467653830),(1316,5050877122663260428804862715420773),(1317,77380144799408472895103136),(1318,15503704247),(1319,77078356133924276428005577),(1320,10469679157),(1321,572025878663045180),(1322,125352715100269),(1323,508960090515800137),(1324,1144000075715485749),(1325,9445602264931716177972),(1326,1144030862040801305),(1327,563003286043729937),(1328,6571810230749138825169523169632326),(1329,77378373619193932169838608),(1330,4169432575156477435921),(1331,572024230469492830),(1332,1040455223477985487),(1333,1040455223679312073),(1334,972895730301067411),(1335,118209782145156),(1336,9408852893623519486004),(1337,1153061707440644286),(1338,9445881507353758015671),(1339,495453140528439334),(1340,572025877857476637),(1341,9445746381770133455005),(1342,6530656369331193782345),(1343,436899747228942415),(1344,508960090381541455),(1345,31132976062808249782820889),(1346,38387490413869084560539692),(1347,572025878663061551),(1348,8486529178192438960152),(1349,572019281996062758),(1350,77077323026178108227592345),(1351,9445602261084499345565),(1352,77379554463064067738771616),(1353,864776896066879541),(1354,1745020),(1355,77380144799408473029337248),(1356,77379554476576516559077533),(1357,118210990178457),(1358,563017031214735420),(1359,314474552378742799696000426028),(1360,118761551593565),(1361,21104030033901641329291768225352761420),(1362,77078356133924276428005582),(1363,127006345191599),(1364,468430991934283783),(1365,463922444504735766),(1366,140200686051494),(1367,1148541614467752086),(1368,103363288014900),(1369,8855473099851636269140),(1370,1035945576267300947),(1371,463918595878494230),(1372,314474553079809160783900344375),(1373,563017027993190445),(1374,9372026978707803414633),(1375,140202833617053),(1376,9445818464106471563440),(1377,1144053407936053374),(1378,563009332753956893),(1379,16040517807),(1380,12282355862),(1381,1148541614534877334),(1382,100609542119447),(1383,8855464076159304409142),(1384,38387859393796452441759781),(1385,140202632265839),(1386,1819489987679658030),(1387,140200014872726),(1388,544992186539229222),(1389,463926292795432998),(1390,8892344072204908544136),(1391,4685981958661032509487),(1392,72846304040972138493051015),(1393,9297978754048064987190),(1394,30226466255621554296102916),(1395,309519165997544756919897989124),(1396,38085295888482371839295534),(1397,972888033719779481),(1398,9371972920119112179817),(1399,125357748330601),(1400,1026930674324349033),(1401,8412616117600708796470),(1402,1652882090032988199),(1403,1080990369707925609),(1404,631406848181408223436445712432),(1405,77380144799411771899838671),(1406,9408924968811891458255),(1407,9445872500154771898583),(1408,15973802167),(1409,140203907670199),(1410,9445881489758954578080),(1411,4169459613798350053421),(1412,77077913344508114606137545),(1413,4612172464368527310901),(1414,27808430148951558582378502),(1415,4169432588350818648072),(1416,4686035998007196393489),(1417,118210788769887),(1418,1787959290313760772),(1419,9408979018055069393053),(1420,1837530776884428881),(1421,4169459613798752854093),(1422,468430992873914404),(1423,118210990121110),(1424,37480722248671019093499948),(1425,47832917008403),(1426,53332421550148),(1427,572010485097603104),(1428,106115690905654),(1429,140202699579596),(1430,69827377741871),(1431,37478951172067865758367772),(1432,1148536116775346377),(1433,572019281996062790),(1434,69822679752751),(1435,508960089911697440),(1436,4685981960860727042128),(1437,106113677893648),(1438,563003285440167968),(1439,572025879736918076),(1440,19345063877848428137775132),(1441,37783101295547713162223652),(1442,4648867771589467684908),(1443,4648867771589669011500),(1444,125357748953229),(1445,68725651234869),(1446,68725651234845),(1447,72845824385085578860331144),(1448,69825296998447),(1449,468425493705203782),(1450,33853243727977340482420752),(1451,1040453574210543817),(1452,999917329072070806),(1453,1148557009375387855),(1454,563012080190595089),(1455,572019281593229374),(1456,1148550411030372535),(1457,255042852133814457168388366345),(1458,1085473625820594336),(1459,9408875425917187055816),(1460,4612122914325856264217),(1461,563007134804648013),(1462,68725651284027),(1463,563007134804615245),(1464,468430992672219143),(1465,468430992873758767),(1466,544994935452770340),(1467,3837386691975651647561),(1468,3837386691975785865248),(1469,2271810629665761341908344792809481),(1470,15053106176229601189969),(1471,486445941273698372),(1472,33853944789819433645621292),(1473,69825297129531),(1474,4612154448319139618824),(1475,8322187316),(1476,130857387614409),(1477,1148550411634532553),(1478,9298194951023394496617),(1479,83018967064646),(1480,572024229395554336),(1481,563007134804353069),(1482,572025876515348512),(1483,37782953708079925550268453),(1484,4612172464368527114300),(1485,108312969494662),(1486,37782769240634789804351524),(1487,1769964133459124242),(1488,631425591512805177070622081214),(1489,1040449725718405270),(1490,1040401339421220918),(1491,572024229395554366),(1492,69826370846779),(1493,1153061708514443471),(1494,68725181653069),(1495,33853944789827131569438764),(1496,563003286044237856),(1497,1153054009718079597),(1498,1013427027905290373),(1499,140203907670182),(1501,172884214037722241537469079757871506333700),(1502,1153061707239055532),(1503,314465183056012789434441646124),(1504,3136207726600731697158),(1505,1153061707239137452),(1506,1148550411030372524),(1507,1148550411634352305),(1508,10268852361),(1509,4686022496006152257583),(1510,1040453574143418569),(1511,999917878961684551),(1512,8523409190181431484552),(1513,106113140523094),(1514,9371959417022582866041),(1515,1824027674583752780),(1516,1783495277937418316),(1517,4612194982366664065072),(1518,563003286044188704),(1519,563003284902903825),(1520,563003286043754525),(1521,132504104681649),(1522,38388006967722100727685126),(1523,549710362740045312775152074825),(1524,4169428079254102941764),(1525,9408879926766961213574),(1526,37783396429937145025208372),(1527,37783101295547713162223684),(1528,981902929958609095),(1529,139096341938263),(1530,68726725288027),(1531,563012080190726176),(1532,68916741666347340694356100),(1533,68010194893609953733582981),(1534,68916741666351189388239046),(1535,9445881515601102094542),(1536,38387859348748909282779161),(1537,126452360945775),(1538,140203236450511),(1539,423386197419933718),(1540,4612194978517903646793),(1541,1144046262788169902),(1542,436900846203641888),(1543,277325772508900886745327173648),(1544,3837359659931050475552),(1545,3837386693622905561120),(1546,4612154448320548937801),(1547,3837386693624919089225),(1548,2535578529251761908807683696590852),(1549,72846082666534104833990813),(1550,68726255427661),(1551,463906499438460975),(1552,3837386691972967055367),(1553,2089231806845254059076751080964100),(1554,468430992672694351),(1555,12752183471),(1556,8449491581454282096700),(1557,1148538315999994054),(1558,95668518756404),(1559,5172564151737207253092909745405990),(1560,9445602263832204632116),(1561,563017030878896181),(1562,1076486768202145926),(1563,9445818456958974992544),(1564,631425591254537249789562233033),(1565,563003286043729945),(1566,10268778512),(1567,136905372664001),(1568,436900845800595473),(1569,4685909879624235933721),(1570,309519165997409635185704714246),(1571,572025879736934494),(1572,4686036006804967432240),(1573,37783101295547711215902773),(1574,8117436673482284015668),(1575,69521536635570077278847113),(1576,4612194980716792520757),(1577,1013431976378949785),(1578,1148557009173881022),(1579,508960090515644448),(1580,972865490711093381),(1581,140204444623064),(1582,69521167687169556727668870),(1583,8486475169636828758150),(1584,508963389319012425),(1585,9445881489759759859872),(1586,11006967847),(1587,118757994471559),(1588,30225949719762040749342724),(1589,453124442385452955703035224137),(1590,37480832969667857997201445),(1591,1842020078028251140),(1592,232759931426677612220204130308),(1593,572019280922140745),(1594,3837377684775725768740),(1595,4169432575156343218193),(1596,37783396429939893804277812),(1597,508966138433806372),(1598,563003285842878496),(1599,563000535318634528),(1600,4612231016111485452340),(1601,8449581677641454919816),(1603,77380144799411771899830473),(1604,990910679573143685),(1605,77077913344508114605678737),(1606,9335137992517186986129),(1607,1148550411634614491),(1608,15369470004),(1609,123709286195287),(1610,140754199715912),(1611,508960090381066257),(1612,4686036006804967399511),(1613,118760745934998),(1614,1787984030600568836),(1615,87971199107217),(1616,562985691710398496),(1617,77077212210552893074104390),(1618,1153061707239088283),(1619,136902150922336),(1620,309514329667076999896604573728),(1621,122060287959175),(1622,118761685573767),(1623,436889297707253777),(1624,4686035998007800373303),(1625,118757524684933),(1626,549493036112338997),(1627,38388006891177951707627582),(1628,972865490711134217),(1629,572025879736934462),(1630,1031448024491663561),(1631,118207836004499),(1632,85772108210229),(1633,1153061705292709940),(1634,571992890830938160),(1635,1148541614803345562),(1636,972891882211819673),(1637,571992890495352854),(1638,571992890495377430),(1639,4169459612147606102033),(1640,72845344589573134576918664),(1641,1967609158813304191036120960868356),(1642,6936696433977169420421),(1643,8449171789044414685237),(1644,9445881516149381390512),(1645,69521425955105635424600198),(1646,127007083085956),(1647,68914084943339173848817693),(1648,8892344072204908527752),(1649,1148544910854692916),(1650,37783101291044112729382965),(1651,1148524020133838998),(1652,9445872506202152755387),(1653,8302025743848535490655),(1654,972888031169290390),(1655,96768030351505),(1656,103915460001928),(1657,1148557009375469775),(1658,7896161326732369723446),(1659,255035295166724126634533765124),(1660,1144046262788145329),(1661,47834460635158),(1662,4686036006805437218917),(1663,1837528577726980174),(1664,38386715538020300621275180),(1665,423386199433338905),(1666,4612231016111485501508),(1667,37783433377475084505653318),(1668,34155954870293305093595161),(1669,79171347292193),(1670,83569393803297),(1671,9335137998564367016093),(1672,224855832567814),(1673,563003285440069692),(1674,1080990367828877417),(1675,8522967770889374326806),(1676,2535603286540910613948541442342918),(1677,572025878662783005),(1678,563017029805056045),(1679,4686036011203685031965),(1680,3689610048812018343940),(1681,563000534513369133),(1682,131957436235919),(1683,391858251249369095),(1684,65803398109453214013232656589188038662),(1685,31133160660864922755940356),(1686,1459221259950293061),(1687,121504558719036),(1688,14429905031),(1689,562985691710201881),(1690,1153061708514517182),(1691,9408852905719489896601),(1692,27204004159657838140555282),(1693,1148550411634475201),(1694,5192928265382676990855906528378902),(1695,9445746381771072995481),(1696,572025879535558743),(1697,1876020),(1698,77077913344508664361976012),(1699,391858251249393671),(1700,3800421139085892444185),(1701,423386198426525721),(1702,8412287323491292061725),(1703,96768634192005),(1704,8302007728900002095254),(1705,76776087785532471915626588),(1706,68010268680586249578455185),(1707,139104932995288),(1708,1085491219885859020),(1709,9445602264932789985425),(1710,4685981958111545188425),(1711,572010484829118496),(1712,9335065932723656401095),(1713,1040449724912705683),(1714,1013398437112578076),(1715,1139543211977056432),(1716,1139543210634780829),(1717,990910679573135501),(1718,66498890031621131545608349),(1719,1148557009375518913),(1720,8486475169636828758163),(1721,4685936918815998361673),(1722,1837521980522930254),(1723,255033179546553311831286497284),(1724,1148557009174143198),(1725,314474552969038610054706028588),(1726,463918595274121235),(1727,9482747976646218530880),(1728,33539064520742),(1729,319773167407251463),(1730,4058752127208774099017),(1732,139103322218702),(1733,1153061708313092311),(1734,88520953921552),(1735,572025878663061566),(1736,51682885181459),(1737,68010268680579649086038109),(1738,19647332212725034982252566),(1739,4649011904371877331020),(1740,508962288800735305),(1741,279807698175818434919547650064),(1742,999917328065290387),(1743,2535548816272782953007241442533400),(1744,65289078529574342987677760),(1745,972895727750684819),(1746,1013427027099984008),(1747,1967626491485306554723745220673542),(1748,1148544913673740489),(1749,563003284634443793),(1751,139652338819167),(1752,9150598488138068492316),(1753,563009333559263261),(1754,1080989268317249641),(1755,1080917243191697440),(1756,85771571437601),(1757,8265006115322755514385),(1758,3209981195394148917252),(1759,77380144799411770892746909),(1760,53332421533776),(1761,508963937866604583),(1762,1148541615004565708),(1763,140203236270263),(1764,2515298598550983041090666382344268),(1765,901258132033129809411611992108),(1766,8449622212786611429512),(1767,30830486416546749686530052),(1768,38386900045993434027507756),(1769,4464566973385440542788),(1770,9371972878885681070140),(1771,309514329740787404001386004512),(1772,572025878327337013),(1773,3763342978061292322820),(1774,8486529194685113376822),(1775,37480131907821365579317276),(1776,64684910555972235048960032),(1777,2140065532221906542598),(1778,125352446664809),(1779,4169459613798484222000),(1780,4612194981816908292169),(1782,7969817686545534173316),(1783,563003286044024861),(1784,4169432591651031146543),(1785,77380144655278989489971345),(1786,572013781216305199),(1787,999917878961954963),(1788,13490077833),(1789,116558701961241),(1790,77379554481079565961142425),(1791,571990141984759834),(1792,29017651170518961356374044),(1793,631421661064923781390836826246),(1794,37783101318059662709833774),(1795,4686022496006420889679),(1796,4685909891718528278553),(1797,572004986935435337),(1799,279805884713302022934367354884),(1800,30225543850852327656562692),(1801,508966138500735024),(1802,1783478785128718412),(1803,3837359667078278750276),(1804,1148548761762848940),(1805,328798508603850769),(1806,136905372737689),(1807,990909029500002437),(1808,391847256133115929),(1809,1144031961485680702),(1810,963883583378350217),(1811,4169450606597618802705),(1812,1153045212618481821),(1813,118209782268057),(1814,232759024621528839717965201412),(1815,563017579560869933),(1816,38387158331941710465277956),(1817,72846082666530805829075101),(1818,9445881507353757933740),(1819,51682885427219),(1820,968391028141875336),(1821,7969961814378463568008),(1822,10847144912743133528070),(1823,633902378433359639374187585708),(1824,160532187676709),(1825,468429893160902701),(1826,1842007985816510510),(1827,571993588077164205908774281352),(1828,468429891147636781),(1829,2109620692288642715478819879559172),(1830,68726725238869),(1831,1035941177416278183),(1832,34156250045217882449068076),(1833,69827377856572),(1834,563012082741321764),(1835,9482774990553374711958),(1836,4686036006804967137335),(1837,314474553079777633937912414293),(1838,4058752127208505663561),(1839,572010485164728400),(1840,4685981954812607651913),(1841,4169450606597887303728),(1842,2089231806845364757556692634509316),(1843,255033179546553315131432206361),(1844,2535581002712844998079120905904132),(1845,100615582834825),(1846,1148524020670701620),(1847,68723436593188),(1848,572024229798330447),(1849,572024229798355023),(1850,122408203811973330150506500),(1851,9297978754047796494389),(1852,68725584339012),(1853,563005484866117705),(1854,572013783632502857),(1855,132506654818476),(1856,1026904284635766837),(1857,3837359658831538552840),(1858,69826370871355),(1859,270246217769164845),(1861,68726725271643),(1862,4464621033075992436809),(1863,4169459615997977288777),(1864,68726724976693),(1865,4685981958661636489263),(1866,1040450275608043655),(1867,37783396483986388941447241),(1868,508942496182009901),(1870,508967238012370989),(1871,4612122903329531928601),(1872,2576175535504770962805170025103432),(1873,35738289020960),(1874,391843405828792327),(1875,1121502420355907656),(1876,3763397025106856566790),(1877,37783101295547712356819004),(1878,37783101295547712356753461),(1879,4612235519711716900941),(1881,9445881515601102069975),(1882,1010196855158192875277879296077),(1883,1819524072808636460),(1884,2400521),(1885,563017029469773901),(1886,14227513369),(1890,106115691372716),(1892,123314012683421475182051360),(1893,1787976884513071108),(1894,314474552489441285133971152949),(1895,468430992672546863),(1896,7969898772232433369169),(1897,4169432579004164341805),(1898,968384431541919894),(1899,972883632921452694),(1900,1819489987813892140),(1901,218258762801158),(1902,508963938873499696),(1903,508942496181723153),(1904,9445818463005617758384),(1906,1148557008301646014),(1908,123616465476733266517180420),(1909,2535529008627396288674104045092910),(1910,441403896880578610),(1911,4685941425712012869679),(1912,38387453335714109019439118),(1913,1085491219885859022),(1914,68725584339004),(1916,1148544912062865561),(1917,563017030409134125),(1918,819738700769837109),(1919,572013781216280623),(1920,131949717749847),(1921,1013431426824650909),(1922,123709890871453),(1923,33853944789817235360546820),(1924,68726725025851),(1925,106113677393948),(1926,572024230267854903),(1927,118757994471569),(1930,309518863323345474196097916981),(1931,1148538315999994006),(1932,4612140935321771122748),(1933,14610384306913283522592),(1934,436899746759057433),(1935,2039908),(1936,864774697043623989),(1937,136905372147808),(1938,106115154411670),(1939,8855464044821276532789),(1940,436901396831920160),(1941,136902620250184),(1942,3837386691973973352455),(1943,9445881515601101832366),(1944,72846082639509208333557920),(1945,31435871780652443064893447),(1946,140203907670214),(1947,869299743725232261),(1948,999920078253678749),(1949,13429788191944442880044),(1950,8855139785649448296541),(1951,1035875748755873814),(1952,37782363340203724858834988),(1953,1876092),(1954,38083524775852071021019158),(1955,106115691372721),(1956,20937105661722705870220209271324483606),(1957,118210990121107),(1958,42540184490400455946929042787837460656),(1959,2072696),(1960,8855464099249048592480),(1961,1010193228048634083570570797104),(1962,968384433085481113),(1964,257522661221307970811783741456),(1965,1035911484024725557),(1966,1139543212782469326),(1967,51131653275677),(1968,563003834994483255),(1969,314473646016437503046470606892),(1970,28412966872730374540148740),(1971,14905478154053499658272),(1973,38386715538020300755558444),(1974,869283249036984348),(1975,680100174420918345),(1976,9334921800489458966577),(1977,1148538315932745878),(1978,999917329071923353),(1979,69826370822199),(1982,4169459613796068098093),(1984,8522967772538641825847),(1985,436896997912944662),(1986,8412417925680926089244),(1987,9371981942711529709673),(1988,237713202851774116047855476780),(1989,1035953272043544681),(1992,1153061705292939424),(1993,131956831363177),(1995,1002769818758124531896023425049),(1996,2072628),(1997,824241199543451680),(1999,1148557006153654357),(2000,572025879400980509),(2001,125905893957768),(2002,1135012669683114037),(2003,563009333223759925),(2004,508963937866588197),(2006,105563317608481),(2007,1148541614534877382),(2010,2072663),(2011,423386197420032007),(2013,436884902144081945),(2014,3837283095438514462745),(2017,8522967772538641850423),(2019,69825095983126),(2020,309513120224685471118810726404),(2021,207992062516618659903748325382),(2022,127005875183763),(2024,139101174472756),(2025,139650796011693),(2026,463922444504735795),(2027,328778717394550801),(2028,3837386693625053306912),(2029,85768417058849),(2030,15053106167432971141196),(2031,4685981958111276752969),(2032,14905478154053365456928),(2033,4169432591651232735311),(2034,110621398517234025747955790),(2035,110621398472192531379150926),(2037,158880638222340),(2038,572019281995980887),(2039,279801652587471656091822325789),(2040,972878135094739076),(2041,1744948),(2043,802216581217963559589350285382),(2044,17281992426353354334483322461829537862),(2045,2292135137996567806704209902288928),(2046,292768064196575261),(2047,224853684854790),(2048,1744996),(2049,117106109456489),(2050,9372026963314640625769),(2051,126459139006569),(2052,8855337975369738035254),(2053,131954818097257),(2054,1080990368701292649),(2055,8486529200182671515712),(2056,109959283810407),(2057,8412417925680925843484),(2058,8855337961076086874140),(2059,9371981927318366920809),(2060,8486403077402872586264),(2061,8855464081656862548032),(2062,1463717709329129476),(2063,2398351474450225111046),(2065,292768064196550681),(2066,463922444504342535),(2067,85766269313049),(2068,4058752127208035393543),(2070,15369281588),(2071,797206957395509303),(2072,1071983719270170824),(2073,3099179118368454131716),(2074,69825297080375),(2075,4612194980717128228937),(2076,563017030140862524),(2077,1013431976379195590),(2079,132506655056079),(2080,9408924972110023606472),(2081,1787958190802092038),(2082,13429734148748914237484),(2084,4058752127208975163439),(2088,1139528367697477686),(2089,7896071221203576725568),(2090,4685981958111478079561),(2091,792728653314195589),(2092,9445746381771072979101),(2094,136905372737751),(2095,139103254085719),(2097,1148554810352017561),(2098,9298194966416557285481),(2099,68010268680586249578479773),(2100,32946770778245046251143196),(2101,1148557009174143191),(2102,65289853135170859092639781),(2103,3837386691974577856580),(2104,25995041347460474903658502),(2105,28715308972093318854197292),(2106,4058752127207096115207),(2107,69521425950597087591841926),(2108,1035942826683719814),(2111,50512773408518054708769997407696289825),(2112,136904298799297),(2113,1013427027301343385),(2116,122407281429727605179383836),(2117,222656809082886),(2119,563003286044188752),(2120,563012082606710829),(2121,563009333156831302),(2122,4169401060405856100425),(2126,67625804152854),(2129,12282175623),(2130,954873082634895413),(2132,9372080965826292457557),(2134,563003284903239712),(2135,990910679572848773),(2136,7637744768020833730696),(2137,62569032400989367489888392),(2139,8486403093895547002934),(2140,328784215422476295),(2141,218256615088134),(2142,8302007727800624390277),(2143,59927746158624),(2144,328793011515498503),(2145,105007051874326),(2146,6936696433976968110220),(2147,562985691240636452),(2148,18610956671574681050394325957069651972),(2149,68010268667072701447536797),(2151,1013430327178879126),(2153,8486475169635620913288),(2156,563003285440143392),(2157,972895730300821651),(2158,1135030266232430748),(2160,1144019321397625006),(2162,563012082741321796),(2164,9445881489758954430617),(2165,140754200223945),(2166,38385719337267581029810204),(2168,136904298913985),(2170,1148550411634614487),(2171,999917329072046233),(2172,999917328266616985),(2173,1148550409083920537),(2174,14462706751190205644806),(2175,1148550411634589889),(2176,2619698896935045136423),(2177,436884902009765913),(2178,807168341448901064183173947460),(2180,572010485164662857),(2181,968384431541919879),(2183,118209782268051),(2184,72845455346594921403482248),(2186,38387896273771601955930159),(2188,7121298993149788815517),(2189,160950945708053964401347338262),(2195,4686036000755103023157),(2196,37782916828106974120386613),(2197,8892303533760948240520),(2198,8892303538159263228040),(2200,32946918257610494450909188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b41cd83051a69 0x44c86d8f170836 0x3c465f855121f6 0x1b3c1958065001a) (w 0x2f4c7f980af037a 0x6641944113907e 0x2bc7cc884b0226 0x2be5e98ff3107e)) (q (w 0x234c45789d7113d 0x25a2089c99d1406 0x2fb442141998326 0x110441d883d060b) (w 0x6f44b4902d0653 0xcae5e9883f1fe6 0x452199d0131041 0xcac0b5841b9312))) (q (q (w 0x666343883f0332 0x20ec40c8dab0fc5 0x6f40b58f991096 0xca2195c0751fe6) (w 0xca66a18ff3037a 0xfec2ff83ff0291 0x88c2b584250c9a 0x49419b818d03b2)) (q (w 0x350c19482d70c2a 0x194129800d197e 0x20fc0cc832b00de 0x210a111c84b17a6) (w 0x3e2c41d883d122e 0x4940c1818d1cfe 0x36e465f8d430c2a 0x3fcc0de8223001a)))) (q (q (q (w 0x66403a806f00ca 0xcac16c883f17a6 0x6660cc8bd3107e 0x3fcc0cc8f9913b1) (w 0x30c4626419997a6 0x1b9c4ef82d702d6 0x3fcc7cc84eb0ab2 0x133458f41bd8cee)) (q (w 0x5d4151422391d6 0x2acc6f342a38296 0xb6618288af1152 0x36e430a81b901a5) (w 0x8ec12881bd0ad6 0x20946da883b05b2 0x6f411382511a86 0x6e67f98f991096))) (q (q (w 0x28fa151c2a30681 0x6f40dc82a3054a 0x212c33b85590dce 0x32046ea41b99f32) (w 0x350c4238223054a 0x3e6442581b91e96 0x20fc0578199037a 0x2b22057c0dd17a6)) (q (w 0x30d435e419981ee 0x6f636b881a8373 0x229445489df1901 0x320442142239146) (w 0x3d444ef88470547 0x3202111c223000a 0x1f9466e42d992b2 0x2bdc6da818d11d6))))) (q (q (q (q (w 0xeda182c8a5000a 0x211c05785c905b2 0x29c40b58551060a 0x3e644258ff304e2) (w 0x117216cc0af1a86 0x88a182c847031a 0x2bc16c83050c5e 0x212c7f9827114e2)) (q (w 0xb6606e8d431f32 0xc164258fb5015d 0x88a194c6691091 0xc1434580dd1fe6) (w 0x22a182cc91015e 0x50401183fd130a 0x255c61881d5189a 0x1b9a011c16b04e2))) (q (q (w 0xc1401182d9137e 0x324c42440239f32 0x26fc7f980af0117 0x21ba011c023060b) (w 0x22fc469889504ee 0xede7f988a28657 0xcdc057814b0e09 0x3fcc41e88ed05da)) (q (w 0x2bc2408daf04a6 0x213416c80231082 0xf5216cc68705b2 0x8e01182d902f2) (w 0x36d216ccff30115 0x2bc0028d431c7e 0x212401182d51fa2 0x8c661832f13fa)))) (q (q (q (w 0x2bdc002432f937e 0x2bc6a183531092 0xd4e4df82c905aa 0x27f43108d4313c1) (w 0xd4c5f182d51fa2 0xcbe01182c9065e 0xcbc1a9cff31079 0xf566dc8840865f)) (q (w 0x1fac220853b0acd 0x2bc7f98823115e 0xedc7e8884b05ae 0xffe1828840876f) (w 0x294c4198c970ff1 0xa941db83ff09f6 0xc147e8884b05ae 0x388a1dbc023065e))) (q (q (w 0x296c17688410902 0x212c05783b702ea 0xcbc18280231fa2 0xc5410d8992876f) (w 0xb244238257067e 0x5d41db832f0046 0x28bc7f984408437 0x2bc7e8884b05ae)) (q (w 0xf541978841109a 0x8c16b83050436 0x3fcc6a182228437 0x3f4442582d7015e) (w 0x8c10d86cf060a 0x2be10d86cb1092 0xa947f98441147d 0x8c7e8884b05ae)))))) (q (q (q (q (q (w 0x8a057c3ff015e 0x12011c0af0b0a 0x405c00240af8b86 0x33c011421b91c2) (w 0x199440988288447 0x204c40c42c98d96 0x20da111c2230d96 0x20ca04bc819012e)) (q (w 0x5ac7b689df145e 0xc1634584730296 0x1fc444b84c70d19 0x397c00f843f0872) (w 0x13ec00f8c9910e2 0xc3e263830e862b 0xc3c44f8daf11c9 0x120418b83151afe))) (q (q (w 0x88c04b830508ce 0x35cc46a4305803e 0x7c1828ea711ba 0x25c370822308ce) (w 0x8c0678097132e 0x88c64c884c812f 0x2132182c01f108a 0x88c1828ea704ee)) (q (w 0x12f204bcca7012e 0x204c852422388e6 0x8c239889f0d96 0x25c41f84b50446) (w 0x60c72a4305862e 0x1b2c6bf88d321a6 0x88c1828a3900f6 0x12d400f83170cca)))) (q (q (q (w 0x9cc7538097107e 0x227c7aa88788447 0x12d4365867a860b 0x21b2187c097107e) (w 0x21c44378a491cb6 0xc1400f86651eaa 0x20fc7538223061e 0x3dc08c4305812e)) (q (w 0x20fc25a830510ce 0x12f2182c223012e 0x20fc25a8473062e 0x13ec297430f812e) (w 0x234c46488330baa 0x8c07b894f061e 0x5e40b586651d4e 0xc3e04b883f060a))) (q (q (w 0x396c43c86cb1229 0xc3c438886f10da 0x88c18281790cca 0x20fc25a801f1d4e) (w 0x20a2111c677012e 0x55633287ef02aa 0xb2481b866511a5 0x40dc21c81550262)) (q (w 0x12d461f41558446 0x211c164c097107e 0x12d408c415582aa 0x31644c4430582ea) (w 0x25c41f84b5060a 0x23a0aac15502ea 0x93412080a30832 0x906035817503a6))))) (q (q (q (q (w 0x93637186cb1191 0x236446e8de911a5 0xc161118665003e 0x230445f8de91185) (w 0x12d400f8305136a 0x93433282230742 0x30fc04b883f02aa 0x25e04b883f096a)) (q (w 0x55629284551bf9 0xb2404b868b0da5 0x7c0788d708447 0x2924423424d896a) (w 0x88c00f88451082 0x1bc478f82c9012e 0x19c44374097907a 0x25e33380968447))) (q (q (w 0x6fa164c2bf1b65 0x3d408d43058322 0x12cc71c800d061f 0xcbe6b1800c862b) (w 0x34ec1f88c0507b1 0x1b3c6c58bc70faa 0x11dc5cb43b78c32 0xdcc0ce8a1a87ff)) (q (w 0x186407185b30b6a 0x3f345e4830c8833 0x1adc4b389a4861b 0xa461488ba888bb) (w 0x2b5a23bc95507b1 0x12bc47b449381ee 0x13362078a3c897b 0x2ce2297c29f0f51)))) (q (q (q (w 0x159e2e284390baa 0x40ca2c2c5db1671 0x185601b85b3802e 0x6a45004625920a) (w 0x141465b464d850e 0x212c015899d09e6 0x1da346c841109a 0x31e441f883b0966)) (q (w 0x20f44219007000a 0x212c06e8ff31a86 0x52c0af8d0d1f32 0x21486284e480ef) (w 0x722170c1d505c2 0x139603a8249031a 0x210c49381cf1079 0x350c62c8ff31096))) (q (q (w 0x52c41f800d1f32 0x2b5c07784932146 0x73e3fe807709ca 0x1ade40c823d0019) (w 0x8f441389bf1b61 0x3bc0e7800d1fe6 0x1dc272849315ae 0xf520e7c7fd2146)) (q (w 0x3dc141864d1b62 0x9c408a89bf05c6 0x52c0c98ff300de 0x3fcc6d884c8847b) (w 0x46403d894d137e 0xf52141c289022a 0x4644a68283095e 0x8f400680ef0512))))))) (q (q (q (q (q (q (w 0x1f8a11ed0a30296 0x1ff40e7823d02a6 0x22e045883e839f 0xa2211ed027039d) (w 0xb6211ec23d129a 0x72141c83f137e 0x2d9c35e856f044a 0x23fc50082cf025e)) (q (w 0x1f1c4278c8b0286 0x386200ec0810a9e 0x502097c54f0c4e 0x3c140978a010092) (w 0x2041708963003a 0xa0c07c80fb001a 0x57411e884102fa 0x53c40c814b039e))) (q (q (w 0x126671801d839e 0x4be40c814f0ff9 0x1f8c41e84bb18b1 0x20fc00681530056) (w 0x4bc0a588191092 0x124097839701de 0x4ba0a0c01d003e 0x740a080f719c6)) (q (w 0x50e68688408283 0x1240a08fdb1081 0x20fa00ec01d12f2 0x12bc04540498056) (w 0x1f8a0a0c4bb098a 0x2064006815300d6 0x464633811f01de 0x1faa035c1410296)))) (q (q (q (w 0x5063f687f50056 0x20f441f8aef02c5 0x12ec0b28d431092 0x1ac08c84af0986) (w 0x3dc141406b8296 0x342c420406b80d6 0x21040ab86b682c7 0x1ac07980ef02c6)) (q (w 0x52c64f816282cb 0x32035c16500d6 0x320b2c8eb0162 0xa840b280f919aa) (w 0x5f40a583170626 0x1a34152802b107e 0x1a1c176868b0ab2 0x59600e806b0ffa))) (q (q (w 0x340408ab10135 0x2b24110821701f2 0xbb434682a502ca 0x1a2c0be85590296) (w 0x1a1c015883f1a62 0x59600e806b0ffa 0x401c12285ef108d 0x73e4218aa7043a)) (q (w 0x2040e78a0111d5 0xa1c07c800d1a86 0x20fc69881650512 0x1a1c0be814b0056) (w 0x74426806b0ffa 0x374035814306a6 0xf6200ec06b025e 0x1b642a4854d12b6))))) (q (q (q (q (w 0x13a441e406b991a 0x4be36c87c081bb 0x2eea0b2c66d20a1 0x85e24381cf80b6) (w 0x144c25d8a8d1fa5 0x88678e8800843b 0x59a112c6cd1255 0xadc5d8423d8e4a)) (q (w 0x16541368320848b 0x30443c085e51db2 0x10341a58b250726 0x8c3fe428384b6) (w 0xb862de8fe285b3 0x2a42171c7051035 0x15545ab4353896e 0x130e257890c872f))) (q (q (w 0x206a185c30b0bd1 0x3aec40d44c597ba 0x15be3668e3489cb 0x90212cc2591035) (w 0x7c5d04241800e 0x179630790488b2b 0x206a2f4c5cd0dfd 0x172c75544dd89ba)) (q (w 0x80e10382028b97 0x2682103c60b1201 0x13ec4a045ef8b7e 0x193633e873c8c4f) (w 0x104a201c5cd0805 0x170c4a843818702 0x18de2ed86368827 0x2e121a4c5c70691)))) (q (q (q (w 0x324838468d8b9a 0x18e62be86388d6f 0xc82369c0051571 0x2baa36bc3232236) (w 0x3240c446e18966 0x2e7472480c70e62 0x39e45b58d1307a2 0x183c88a46ff8b9a)) (q (w 0x5ac76291188e7b 0x1f1e367884c8f83 0xeca3eac3091291 0x9b468947e58876) (w 0x9b61a584fb122e 0xb2a3fac1af0509 0xe7481d48138352 0xe7625184e90a9e))) (q (q (w 0x15ac20282b71951 0x2fd44dc8a44909f 0x23de37a8f1a91c3 0x1592480c6391826) (w 0x102c0ca490d909e 0x35044e883e1206a 0x14ec6588d8f150e 0x95c3fb49158cfa)) (q (w 0x112c30d8fd70ca2 0x144c29083d91062 0x1e9c44587170a3a 0x1c840b342578a42) (w 0x240c1bd81e48a3b 0x1cd43ab8c07091e 0x7960718fc70f0a 0x17345148bf31095)))))) (q (q (q (q (q (w 0x231c12b859a8e43 0x236c41e88d71116 0x3f5c06b80351f6a 0x173c1d784250f1a) (w 0x4390879706b2 0x340460081111c7a 0x120c13e842305ea 0x197c32d846f08ce)) (q (w 0x1e143b887350e1a 0x14ec29980e31f8e 0x3146ed40d783ca 0xc1212bc03b06f6) (w 0x443c00643058496 0x9540c0435980de 0x71c670811f12a6 0x263c1b184bf1c3e))) (q (q (w 0x120e03d81c48303 0x2f422cdc07314dd 0x63c0e2472188b6 0xa1a0c7c07312c6) (w 0x24223d3c1c51e6e 0x25c44249038c1a 0x3e9a493c01f101e 0x12fc511492b89f6)) (q (w 0x1b041734007800e 0x24e63ba879685cf 0x3fda4a0c6051d1d 0x1bf43c287750852) (w 0x253602d80550846 0xf6051803d013d 0x38c50985a31449 0x1b8c04545a38cb6)))) (q (q (q (w 0x182c6e881e48117 0x1b4c2ed85dd055e 0x206441d899d1372 0x20dc805884b108e) (w 0x8d42ed8e62855f 0x1be43d287470a1a 0x1b4442649518e8a 0x1e04130871492af)) (q (w 0x347c0f280d70532 0x20ec15788190a16 0x212c369860b0c12 0x35e8058fc7108e) (w 0xa4c0ef81cf1681 0x10c44d68e530c82 0x182433e8e010bb6 0x73e7e386d30c16))) (q (q (w 0x26744dc8293040d 0x3f1c06b8131039e 0x212c423883b0da6 0xc5c4ab88372016) (w 0x11cc36e86e50ab2 0x2124045864b107e 0x1b8c424408b8dc6 0x211c68f885e81af)) (q (w 0x8c42681cf9096 0x35c37286dd0ffa 0x234a103c6d10116 0x1b9446e84910ce2) (w 0x12ec36886dd11c6 0xabe1528d6c8527 0x20cc25d85210526 0x1ff40bc900517aa))))) (q (q (q (q (w 0x35c368808b0dca 0x2cfc8004293840e 0x206425d8521055e 0xac4258847107a) (w 0x81c149883f055f 0x1b7437287fd02f2 0x22e41b80d70116 0x267427b850b0531)) (q (w 0x81e0378da481af 0x37b2149c0ef0231 0x5e425d829317f6 0xafc34b84eb107a) (w 0x262a14cc67d0056 0x420c76b811f0042 0x324c40c84bb02f2 0x86045883f0532))) (q (q (w 0xa4e14982071bd9 0x8442542998976 0xa645ea40218dba 0x1b4404581790042) (w 0x19741568d188043 0x17ac8148eaf069e 0x311c1bd8d5d1486 0x35f433e83810c06)) (q (w 0x1ff442588471076 0x211a14cc5991a2a 0x1e3a1a7c9291806 0xa64494883b06f6) (w 0x20fc285c6dd0dca 0x255c4258d150c06 0x211437286dd0042 0xa64307850a8e2b)))) (q (q (q (w 0x212c38a88b711aa 0x8436e86e51a2a 0x45f2402192ae 0x1e6423686608533) (w 0x3042ed8f971c02 0x974748899d167e 0x2cb44768763055a 0x26b2285c67d1486)) (q (w 0x85e33e8485042e 0x374473782990315 0x36bc551867d1486 0x1cc434f81fb0902) (w 0x3ed4425821707a2 0x31cc317900b0ffa 0x8236ec53f1076 0x5ec128833f149a))) (q (q (w 0x20dc176843d0fc6 0x1b7428a87a91796 0x21043c0850f1072 0x120429f8daf042e) (w 0x1ff4317900b0d3e 0x31cc7da884b0cfa 0xa644a240219076 0x85e33e8a4318e2)) (q (w 0x3a44619805d12a1 0xf844d686931f42 0x290c63982170bb6 0x1cfa10bcb2d0cfa) (w 0x1eea14cca432086 0x2e0c748850b0c62 0x3f1c0f280e10532 0x2cb46c88217079a)))))))) (q (q (q (q (q (q (q (w 0x31cc0108fdf1242 0x1ff4425883b0cfa 0x18bc0fd8fb52016 0x12ec46282928043) (w 0xbc406b906883cb 0x26748938c330c9a 0x19f40f28839056a 0x3ed4425883d1082)) (q (w 0x1a7c492853f1b5e 0x3b3206bcc730902 0x210429d8e6109de 0x23bc40c8935055e) (w 0x3ed44258837039e 0x35c63980210c5e 0x20ec31781fb0042 0x2b341a74021908a))) (q (q (w 0x20ec1bd89cf0b5a 0x16643178fb51096 0x35e01085c30c06 0x3ed442586d3106d) (w 0x35c01085c30c06 0x35e00b818a8043 0x73e395873b1cde 0x3dc1428cad18bd)) (q (w 0x196032830e83cb 0x3ee0d680fb0509 0x11fa10bc2b11d31 0xc2419f4299894a) (w 0xc3e4a98c88855f 0xc3c615851912f9 0x25ac0a2434f9662 0x326a0a2c2a5056a)))) (q (q (q (w 0x30ac23b43cd81ee 0x4940584397872e 0x4960d78e2a8163 0xd9e294836708fd) (w 0xafc23bc66d118d 0x146617685948a17 0x339a294c671117d 0x6da0d6c0f3035a)) (q (w 0x3d442484595995a 0x19b44638671117e 0x228a285c8c30a16 0x16b60118827019e) (w 0xf02318c38f1c8d 0x1e9c0cd46dd87de 0x6bc0e381c5048e 0x1cae12a81628e2b))) (q (q (w 0xd621aec35d2255 0x25043c24359835e 0xf761ee878c8f33 0x1e3617a89d50d1d) (w 0x9023d3c1af038d 0x3a445a240838106 0x3e22120c5d52122 0x3bc4a747a99a0e)) (q (w 0x9d613a827881df 0x7c614381f10381 0x9e617b860f1251 0x41ca42fcd7d0845) (w 0x1aa448489211d9e 0x1aa633e857d150a 0x16462f081870b21 0x24c2462c53b2049))))) (q (q (q (q (w 0x3ce43eb49318ce2 0x1ae228dc5530a36 0x415a4a7c0d92186 0x25460398bc504a6) (w 0x170458e906f18d9 0xe6c7b949578afa 0x25662a990f901ee 0x66a07dc30901f5)) (q (w 0x1554196419b83ea 0x9c24adc5510c3e 0xc2a4b3c3391cda 0x364512496983ae) (w 0x6fc006819d1966 0x2bea4bec4a91c72 0x2fc43e49858a9a 0x1f5c1f88ce89327))) (q (q (w 0x314c57f857107b2 0x362477284af1382 0x291a1f8c54f0c46 0x3bca095c12b1ac2) (w 0x12bc41a822515fa 0x15c622583d2844b 0x188e2a784d119b5 0xd7c29889590429)) (q (w 0xe444a58ce11736 0x116c2558cc900f6 0x291a1afc16d125e 0x321c292851717e2) (w 0x242457a85ee8a4b 0x130c1ec453195b2 0x20c5e145ef9d66 0x34dc261804108ca)))) (q (q (q (w 0x20e2a784bd095e 0x17ba04cc17b0131 0x5e41a04465897a 0x1f5e0b98dbe8bdf) (w 0x12f625e883507b1 0x10c48483051019 0x3dcc701860106e6 0x153c2a58c1b1b16)) (q (w 0xc1677e88688087 0xf6225ec4c30979 0xa74175821d083e 0x43a42f78d3f1496) (w 0x94c25d802302f2 0xcf60b9833c843b 0x94c42d89a51ab1 0xa4a20fc619191e))) (q (q (w 0x20c2149c4bb02f2 0x152e38984c38182 0xf624cbc3ed07b1 0x5e454b8a9902aa) (w 0x7044ba8d3e82ab 0x25d612985ef0526 0x15e42ba851308a1 0xd4e1a987b9096e)) (q (w 0x138c4e684210aad 0x26a210cf310af2 0x243c11380a107e6 0x26a050c6011a4a) (w 0x71c0fb90b1008a 0x26e03a82490392 0x12841b98ad91085 0x38ac144819d0d66)))))) (q (q (q (q (q (w 0x19dc37680f70cd6 0x1bb43298837108a 0x1bec7b341f78cee 0x138e4fa883c87e7) (w 0x19dc3768f9903ee 0xf64200854683ef 0x3d9c295856b0f56 0x211c40c843918ae)) (q (w 0x75475984810d3e 0x74c79782ed019e 0x42c41ec45479076 0x14ac03a8249010a) (w 0x74c0a58fdb02c6 0x214858424983aa 0x1fac1ec807502d2 0x22a441187dd0a56))) (q (q (w 0xc8c2a382b3044e 0xbb441c82490642 0x2b5c0e981d51e5e 0x7dc759883701ee) (w 0x21ba042c6531082 0x21dc439903719ae 0x926432886710d2 0x211c21c88f90ad5)) (q (w 0x26c0b1452b9076 0x3dc56b852b0296 0x2141248839107a 0x335c459409b9082) (w 0x20f40b1c0050d32 0x414c43e42499a2a 0x14ac124884a8a57 0x21404d88411a2a)))) (q (q (q (w 0x23aa04dcf99010b 0x32fc006806f19e2 0x7540c68c2d025a 0x20dc24981991a62) (w 0x4b604281f71d66 0x756434800510d5 0x1427d8de1116d 0x744208249907a)) (q (w 0x212c096852b03aa 0x21668a80850136 0x14cc4d5409b89c6 0x7442584fb0aca) (w 0x4b641c8f99107a 0x230c4638e970349 0x4b445188c11126 0x26c7cc8677099e))) (q (q (w 0x2160fb8085106e 0x741ef8d150491 0x3e64042884b0a56 0x21668a88370136) (w 0x134c7fd84791821 0xe4c21c8c570ad6 0x211c04dc25b183e 0x4b668a883b108a)) (q (w 0xc20d2c3190551 0xbb418d8af908f2 0x20ec21c80d10552 0x3454240812d108e) (w 0xbf2096c83d020e 0x3b4a0fbc0bd08f2 0x4b441c424983be 0x13ec6cf412d810a))))) (q (q (q (q (w 0x41c42582fd8d32 0x21021efc4810633 0x1ef46bb412d825a 0x2f406c82ef0636) (w 0x6944d381190552 0x26c06884390296 0x1445a88b71122 0xc920d2cd150a56)) (q (w 0x1dac713893f09ce 0x10e47ac815f0466 0x22a445089c3183e 0x41c0d2888f114e) (w 0x210468a852b04b6 0x21433b812d0992 0x1d405086b4825b 0x14cc0a588450fc6))) (q (q (w 0x24fc21c8c090ad6 0x1a2c376884709f6 0x20f441d86770d0e 0x4b64208839025a) (w 0x50c42e809b1eb5 0x324402409b9a2a 0xfca04dc09b034b 0x26c41e431b81b6)) (q (w 0x26c790887c8137 0x228a04dc085025a 0x4b404d84e7874e 0x1ff22a3c6870137) (w 0xd2c3e4455793ee 0xe4c63f8405161a 0xf0c8608bdd16d2 0x13ec2ab881102ba)))) (q (q (q (w 0xf0e042812d0a8e 0xd5e06383571cf1 0x24221e1c3c31075 0xfa42f389450812) (w 0x1af4300863b1d3a 0x14cc17682ef05e6 0x1dcc7f0454789a6 0x10244a086370d22)) (q (w 0x1bb43448a451dba 0x134c5c3868b09fe 0x22a4503815d18ae 0xf0c4478807114e) (w 0x4b40428d150d3e 0x210441c809b0cee 0x40b412a8cee810b 0x255a04dc86f0fce))) (q (q (w 0x19ac43789e7164a 0x4b6345862f10e2 0x38ac2b28e4f1625 0xc84152869d09d6) (w 0x2b5c2f8828905da 0xf0e5ad86c101ee 0xf0c43383930259 0x31d45bc826a8787)) (q (w 0x22cc2be85c10696 0x22d444883930cd6 0x9ae002862f0786 0xf0e66b869910dd) (w 0x13ec486440990ee 0x15d64258557856a 0x30b4414426b84d6 0x124c0cc8d43031a))))))) (q (q (q (q (q (q (w 0xd2c31a409b8136 0x26e27d893f0136 0x19d403a8169023d 0x24fc04d87ed0992) (w 0x159442782bb1076 0x9ac7cc884b09f6 0x26e00280850cee 0x3f6c17389730745)) (q (w 0x2d6c41b80f715ae 0x1cb43e1426b907e 0x344c82283a38316 0x1a6427d80d10c22) (w 0x76c42582b51256 0x124e31780f715ae 0x102424981631095 0x1404d826b00ee))) (q (q (w 0x335c5c64077810a 0x26e7c58d430eda 0xbb4154407780ee 0x1dac29986b902c7) (w 0xf62135c6c1000a 0x1d40b4840999a2 0x20a43f7851b04aa 0x1a2c139862f0506)) (q (w 0x19ac1358b5b0d82 0x22ca135c83b019e 0x18bc13588910506 0x3e64335868b000a) (w 0x95403a840884d7 0x232c8168c2c8927 0xbcc19189b11056 0x13263e487450402)))) (q (q (q (w 0x13242e0cc791075 0x2db4202884f0576 0x436463f856b0aca 0x9ac2ba884b09f6) (w 0x9ae03b80850c5e 0x13c28d82550811 0x255c1da882b0fe2 0x52c31784f90ac2)) (q (w 0xd2c5ad86c10d16 0x1bec61088448813 0xaa405e85871db2 0x2c9420485e9122e) (w 0x210c1a580d1081a 0x96c0ab815f04e6 0x20fc204c0050cd6 0x1dc1358005010a))) (q (q (w 0x2d6c28d84928993 0x1b0444888210fd2 0x124c2648f988927 0x1403b8273010a) (w 0x9ac0ab815f0296 0x1dc002831884d7 0x350c421407784d6 0x22ca249c5c10633)) (q (w 0x124c42544c997da 0x26c13580770b0f 0x4b4173881880ef 0xb9c410412d87b6) (w 0x2d9c1ec812d10ce 0x4b6002883f16b6 0x18bc33582831d01 0x9ae0d284090d16))))) (q (q (q (q (w 0x9ac141c0c91011 0x133c04280cf025a 0x3e6403b80050cee 0x1dc0a18574810b) (w 0x24047834077810a 0x39e472680b7018e 0x21403b8586825b 0x135477640778136)) (q (w 0x377c1778f5e810b 0x96c2068085128a 0x375c60b8944810b 0x42b412282ef1c22) (w 0x307c15a8ca104c6 0x171c863801704b6 0x1de03b883c8137 0x14cc06c8bcf0fc9))) (q (q (w 0x9ae6208caf00ba 0x1d243aa8fd9039d 0x98c12282050472 0x57415a8e9f10aa) (w 0x102632a8c2085cf 0x35da03bc0771071 0xbbc76c8e111cea 0x431c15a82630642)) (q (w 0x1de03b88408aeb 0x161e2a78c5310ed 0x12bc2a786c31355 0x1dc015883f1096) (w 0x5b471d88368b83 0x179e4978bc9095e 0x17c62a78c531039 0x130643984c110dd)))) (q (q (q (w 0x179e06785e70be1 0xbbc6bb840d10a1 0x52c08b80d9120a 0x211405e825b0aea) (w 0x24bc2578bc90bce 0x1dc02480d10a9e 0x3f2473445e78b82 0xf6410481a30802)) (q (w 0x3640448a25120a 0x2f424d8117001a 0x12bc08380d1134e 0x2b2a044c25b1792) (w 0x68c3a04117895e 0x36451289050412 0xaf415681170be3 0x33c40f8d650112))) (q (q (w 0x20d44788c5310ca 0x2214443854f125e 0x19dc2e085e70796 0x105c2bb411780ee) (w 0x1b0c552906b0a4e 0x130c40a44178a9e 0x45e08b89f48987 0x10742ac89111f5d)) (q (w 0x224444e8aa520d6 0x5c420b45778056 0x408c76f88210fd2 0x226443d8577100a) (w 0x224444e8ee505da 0x141473444178056 0x96c8638089183e 0x5b45e48e3b10ce)))))) (q (q (q (q (q (w 0x1564488892f106a 0xac448854f1132 0x225c06880cf1042 0x21ec20b81a5056a) (w 0x1a1c044c077022e 0x211c2e58318822f 0x5c60b887e2834b 0x105e6a186b11195)) (q (w 0xc6620b8e970631 0x350c466870304e1 0xa9468a831911aa 0x42454182808633) (w 0xc8c4d88bc0882f 0xc640d24577a182 0x22641d81170112 0x20f208bc5a51945))) (q (q (w 0x153c62940898112 0x26aa18cc9f5034b 0x17062a786cd095e 0x33cc58b851b1eb9) (w 0x3242e088150ff6 0x2243668319019e 0x1dc015883f00ee 0x8942b88f028b83)) (q (w 0x153c36684af106a 0x22403b881d1dfa 0x8962e080cf0d16 0x1da1d1c3a31b95) (w 0x58c53943198632 0x2243668319044a 0xac41f80770056 0xc66343822580ee)))) (q (q (q (w 0x1b3425785710c45 0x1a2c03b854f0112 0x1b3435c45718632 0x329418845c18a9e) (w 0x145c6c58cc70c42 0x3362188c54f0d9a 0x40b41f683d90896 0xbb42e043ed8d9a)) (q (w 0xa94138444b8642 0x15bc0c6801d0896 0x8940448077106e 0x17fc30f864e8897) (w 0x15be2b887fc8a2f 0x11841f6851707b1 0x52c0be82271b7e 0xbb41888321063e))) (q (q (w 0xfb62a786cd0d72 0x20641f68a0b0b81 0x1dc11280890186 0xc6422582730d16) (w 0x2eac1ec42258ade 0x1b340a58dbf07db 0x11842bb884488c3 0x9cc2a782ed0622)) (q (w 0x20642a786cd0d72 0x89415c82bb0556 0x112c03b80890ade 0x124074883b0632) (w 0x1de41c883d00ee 0x8a044c24718c5 0x3e7c03b40e994a2 0x2f2408a42259096))))) (q (q (q (q (w 0x20dc0b580ef01ee 0xc4601180cf1032 0x2f476d8c450f31 0x40e218cc25b1dea) (w 0xc6612d83190812 0x58c19b822715f1 0x13ec21c8319054a 0x210442388f10902)) (q (w 0x345401180cf1266 0x89441d88450622 0x324343422580ee 0x1262188c2250ffa) (w 0x14cc08783b306e6 0x13ec21c8c09138e 0x20ec42087fd108e 0x8941888677099e))) (q (q (w 0x43a407442259a2a 0x1dc11286cf04a6 0xf646b48cc081d3 0x1a1c064881516b6) (w 0x309c165431196ce 0x20043fd83090faa 0x350c40643198d9e 0x112e07489f48813)) (q (w 0x20344ad902d132d 0x11865b386cf04a6 0x30c40c8b3b14c5 0x118442285c704d6) (w 0x1b3c34f844b18f2 0x3a433b84cf0622 0x210441d8077044a 0x5cc16b8f9081d3)))) (q (q (q (w 0x2fc42542258da2 0x203c74b840884d7 0x119413589f51022 0xc4603b80e90da2) (w 0xc44204c0c31031 0x1b4423289f5044a 0xc4641d807701d2 0xc12225c54b10ed)) (q (w 0x3a425e86d114ea 0x10c1f6430580ee 0x24144d980d9033a 0x1fec3eb833d05da) (w 0x94c368880f019e 0x12f42a78bc503a6 0x2f1405583050192 0x1dc07483110a9e))) (q (q (w 0x2ae16a89668087 0x10c03b82530da2 0x3a42a78311178a 0x379a021c83d00ee) (w 0x3a619b822715a6 0xb5600c8011161d 0x20fa182c16b023d 0x10c68a8311800a)) (q (w 0x94c8748264867b 0x4062132c0050d9e 0x20fc00282650192 0x20f40218077067a) (w 0x146a18f8a84cb 0xcf61328043107e 0x350c0ce8adb1149 0x27a45b143ed955a))))))))) (q (q (q (q (q (q (q (q (w 0x10e44e18be90766 0x103c3e6446186f6 0x4274247884b08c2 0x273c3628d7d03de) (w 0x38c51581a10d12 0xdec2e383ed10d2 0x229c45088a3100e 0x10c34f833d111e)) (q (w 0xcf603b82650046 0x17ec071814d0221 0xfb404c88690282 0xac6d8888f100e) (w 0x1b4441f8739044a 0x10c1328023067a 0x47a021c67700ee 0x114c1ec40778966))) (q (q (w 0x2663608b5b0a36 0x10c25983cd106d 0x10fc2a385688283 0x3644828d8d1b76) (w 0x52c09884b30236 0x155c423807702d2 0x20e442280770296 0x29440a0804300f6)) (q (w 0x24d467640779082 0x2f40688d7701b2 0x13ec78a8d23055a 0x2641ef888b110a) (w 0x96c13984b30742 0x5040218a510c5e 0x35da03bc84100ee 0x17c478b414d81b2)))) (q (q (q (w 0x3c542248d23055a 0x403c445835d09f6 0x1ec1d083df110a 0x996317825b0966) (w 0x9cc132809914a1 0x10c0a080771f26 0x205203bc9f51082 0x30440c40998cd6)) (q (w 0x996163800c8283 0x1ec260806780ce 0x4ac2c382b5034a 0x256440e41a5925e) (w 0xe441c580cf17e2 0x15e466483f502da 0x116c3668ce1190e 0x1ec255854f034a))) (q (q (w 0xb1e095884a834b 0x211c52181170c79 0x289417682ef1aee 0x52c76a80d9120a) (w 0x99208bc25b0aea 0x3ab40b688cb2216 0xb1c08b88d513ca 0x153c09580bd01a2)) (q (w 0x45e0d2892f00f6 0x116c36689810af1 0x153c2ac80cf022e 0x19c57b41178956) (w 0x19e497807b0256 0x33241c58d6106bd 0x116c3668c870af2 0x12ac2a7811700ce))))) (q (q (q (q (w 0x3622033c04300ee 0x19c4fa407796b6 0xf4c1af40679072 0x1dc255845b0af2) (w 0x1de2a786cd190e 0x3992033c0671079 0x3eec88182ef0462 0x574062807d04b6)) (q (w 0x1a041d18e6e822f 0xc8410280c50ece 0xad40ae82632206 0x22dc66b881a8257) (w 0x335c46b41a59186 0x6942e188c10772 0xe120d2c31115ee 0x13ec42742658fa6))) (q (q (w 0x2b92163c81b098a 0x6f449588e707ca 0x20fc40d846709ba 0x16fc1d080d10c5e) (w 0x1a6466b88ca867b 0x210419e83b911ae 0x19c02181a50622 0x19e41c80670092)) (q (w 0x696131855d1a45 0x20f219ec5df1f4d 0x694716406780ce 0x431c00b825b0e1e) (w 0x212c0338f98834b 0x1a6c00c8ae686bb 0x5a45718d131dea 0x15ac202843f0fce)))) (q (q (q (w 0x1a2c43689070aca 0x12cc54d83cd0296 0x350c43741698742 0x57405b80c71202) (w 0x1a2c400886d120e 0x2ef4152833086bf 0x13ec2b28533109e 0x30c4134331803a)) (q (w 0xd7c1988840870b 0xd7434586ed02d2 0x18bc03380430cee 0x235c376833082d3) (w 0x5a446088711f32 0x5a631780670cee 0x3d407881b30429 0x1ec259811b01eb))) (q (q (w 0x31fc0968a448367 0x5745ee8405175a 0x241c0d988010442 0x1a2c00283a110da) (w 0x31c05b88f6825b 0x1ff44218c130c72 0x210400e84fb1a86 0x1a7c1ae812d0582)) (q (w 0x21140b480670086 0x10243fe412d9072 0x10fc15d8d8c82d3 0x52c2b2856b109e) (w 0x39e21afc4fb1536 0x10143b889451a5a 0x15945fb856b1e36 0x13ec5b6807d166e)))))) (q (q (q (q (q (w 0xe8e1af83a10286 0x341400d8df11c95 0x1f478d43cd8afa 0x203c0c4815d0e5a) (w 0xf345f7801b0572 0xe8c5a185d50d36 0x210427d8b6d06be 0x4b4033804306ba)) (q (w 0x1ff413981b286bb 0x39e400c8c188367 0x436463f8405148a 0x6cc0ae8b6917ba) (w 0x13ec00283a10d3e 0x12cc07a849c8367 0x1dec132435f80f6 0x15f46098f1b0e8a))) (q (q (w 0x14cc202835f101e 0xe842b2856b18fe 0x1a7c27d8b6d000a 0x3d408e426584e6) (w 0x52c0a1807b0966 0x3d60d9827304ca 0x31c05b89011089 0x13ec0d980f502ba)) (q (w 0x10c1ae88410d0e 0xc4441c812d00ce 0x3d65278042816f 0x2a6c27a8b5d1301) (w 0x10c42587fd0ab2 0x47605b862f01ea 0x9c470c8ac71401 0x364c34d412d91d2)))) (q (q (q (w 0x16a2132c5930367 0xae472885a713f6 0x15f47268f0904ca 0x21bc2dd89c5183a) (w 0x996083862f10e2 0x340c9812d1031 0x30c1328d311bee 0x12ac2a7884b1a86)) (q (w 0x1f8c2ea81b2825b 0x12ac2a789ff1086 0x17541e68b748367 0x6cc15588451086) (w 0x212c0618d431032 0x3d4021811d025a 0x20e403380b70c5e 0x211c03b87fc823b))) (q (q (w 0x1b3429240778086 0x30c418412d8a9e 0x211c09684088367 0x2dc021811d00ee) (w 0x36c433a8ac480ef 0x5b408f40b78cee 0x1de03b8310823b 0x401a096cd4315ed)) (q (w 0x19e03380771a86 0x1de50283431851 0x13740de801909ad 0x19e033883c84cb) (w 0x8521aec15709e1 0xc12026c1c5009a 0x252a10ac4b300f6 0xf241e383650176))))) (q (q (q (q (w 0x15ac2b284250a66 0x1ec33584b313be 0x8542d68a3b0086 0x10c033807b0966) (w 0x2ee42380af107e 0x121afc21513c9 0x2ec1af88b51f26 0x294205dc0670086)) (q (w 0x20fc0218067042a 0x2ee05d8af7000a 0x1b440158465107d 0x2ee4fa80670176) (w 0x350a1afc66b118d 0x23cc3ff43a38176 0x16c413887ef031a 0xb5c42584fb0dee))) (q (q (w 0x16c441443c785b2 0xb641e381b30186 0x210403380bb108e 0x4b405d83a31f32) (w 0x3d44f5412d8176 0x1b44112854f0956 0x19c05d8043025a 0xe8c57b83108177)) (q (w 0x416205dc83d0176 0x3d60b9833f0476 0x33c3fe90e91031 0x19c05d86cf04a6) (w 0x70403481b6825b 0x1a6129830b0392 0x4b641e80c90259 0x94c19c8e6d00d1)))) (q (q (q (w 0xe8431783710d9e 0x2b0422f817e80d3 0x15444fe86210ca2 0x1a416b80230d9e) (w 0x19c05d812d04a6 0xc42f440438086 0x10e41a583b50bae 0x20e441d884301a2)) (q (w 0x335c7a14031908e 0x36d401840679072 0xc6064884100ce 0x160a033d00903a9) (w 0x173c295406999ae 0x1ff205dc87b110e 0x12c145412d824a 0x12e0d785b917d6))) (q (q (w 0x20720bfc6c307e1 0x24bc5e480cf023a 0x214442541b3895e 0x2b2c06c817f0366) (w 0x10c2c0854f095e 0x70601b88fc8367 0xc44fa81b31075 0x896756884a8367)) (q (w 0x36d43fe817f1086 0x2e641ff8a048617 0x236c86382b5067f 0x233412d817f0696) (w 0xc2c44c88731022 0xc402181b31b6a 0x6ce335889c82ff 0x5fe41c80c902fd))))))) (q (q (q (q (q (q (w 0xba40ed8e110381 0x13ac1338597004a 0x34403b80bd02da 0x431c15a88090306) (w 0x1604335884b0192 0x33c3d8825b0056 0xc403386770796 0xb74112402582fe)) (q (w 0x22dc2e780251166 0x19dc0bf83cb1122 0x4b2012c0310056 0xc601280430192) (w 0x94018804b0085 0x1b841b2832e804b 0xc648e81b1071e 0xe3c03d84b3072d))) (q (q (w 0x19e06487fd0097 0x210203bc043004a 0x44c2034c07700d2 0x351c0bfc0bd01a2) (w 0x206c23381bd1256 0x3c0445b41b19166 0x2b3c0d885c90d32 0xe8442080690622)) (q (w 0x257a0d8c077004a 0x1dc404800500d2 0x10c01281b11df2 0x8b404a40698192) (w 0xf9c030820b02c2 0x1863a18b37086a 0x31a43918701055a 0x3b6c37788fd0df6)))) (q (q (q (w 0x11ec6918019017a 0x219412d82191a8e 0x119c1d088031df2 0x172444580c909f6) (w 0x220429586af10fe 0x9403b8069110e 0x36a402440698086 0x9601280690086)) (q (w 0x19ac4258cd71081 0x2694395845c80d3 0x2d6c3608d8b07b2 0x1de02186191096) (w 0x21b44f389071409 0x173419f41b18d16 0xbf444988bf0696 0x70615a825b218e))) (q (q (w 0xad40e0812d0361 0x10c012806900ee 0x2e2c41c80c90902 0x40c2034c043004a) (w 0x1fb412a8651089e 0x1b0435a85330ed6 0x206c42588b11122 0x1203bc0430c32)) (q (w 0x20244028e810b9a 0x32466b81b1061a 0x4b603b82b50086 0x17343cd8d231c21) (w 0x34400284671a4e 0x96c8638f15017a 0x13ec66b812d0382 0x1dc15a88410192))))) (q (q (q (q (w 0x1de03480250c5e 0xf0c77c86991d01 0xad44208f1519ae 0x10c03b83a10b06) (w 0x1de03480250c5e 0x39469186fd0f91 0x11ec67d834d068a 0x28c4200825b1a8e)) (q (w 0x3cd45db904106e6 0x119c317887b0b9a 0x3be4790412d90fe 0x220427d812d10ca) (w 0x1dc29586af1116 0x6c6021802500d2 0x1efc2e883511a51 0x11ec1aa8edb0efe))) (q (q (w 0x4b41d081b11a8e 0x21fc445846709f6 0x1dc440852b0d5e 0x18bc021859900d2) (w 0x43d40244069804a 0x96021802500d2 0x10c034cdc7106d 0x180453e4077804a)) (q (w 0x1b143228c550672 0x6c60b58336825b 0x70616a84391c1d 0xbb44d98037017a) (w 0x212c2e78599025a 0x211c021802500ee 0x81457c412d9076 0xa944d382a91cd2)))) (q (q (q (w 0xb5412d848101d2 0x15ac0a58c090a66 0xbb427d85cf0872 0x211c24080250552) (w 0x210441d812d00ee 0x160c033c04300ce 0x4b60fd883e81d3 0x2f46e78b8f0229)) (q (w 0x6f454080191266 0x211c41f84671a4e 0x13ec09683a100f6 0x4b6067825b1082) (w 0x31a47b0870100c1 0x1e2c39186ef0df6 0x6405e85cf0b92 0x6f44088d111db6))) (q (q (w 0x1423380c91a4e 0x96c27d8d230506 0x1dc09683a7019e 0x10c2cc806701d2) (w 0x43fa030c025062e 0x212c27d85630a66 0x210442d8d6f084a 0x94021806104a6)) (q (w 0x107c025808280c3 0x3243fe80678da2 0x10c01280610092 0x20442e78804804b) (w 0x1de012868680c3 0x21b44338c7910dd 0x220a041c1251a86 0x3a6198887b206e)))))) (q (q (q (q (q (w 0xe1407480c31059 0x344b187fd11d2 0x350c8878d31050e 0x10c0418837035e) (w 0x1dc34586ed004a 0x23845ee40e98cee 0x27142b5842b086a 0x20040ae89071a86)) (q (w 0x1a2c439886510da 0xa1c0c7800c825b 0x4b40d7910f1a62 0x10c03b80e90096) (w 0x20a074c481004a 0x3a47cc884b1716 0x1bfa041c043004a 0x279c4378221084e))) (q (q (w 0x200443389071a86 0x2c045c5886510da 0x18647cc884b0106 0x20e012804301d2) (w 0x333c0c48eb900bd 0x141c1bc840b0bb2 0x100c21480131412 0x245c6cc83890696)) (q (w 0x4e1a58a0713ae 0x13f450a8f291fdd 0x24c191405f966e 0xf443c0836d1db2) (w 0x24e21b815d085a 0xe22074c4fb0545 0x28444eb834b1c2e 0x36d40748899119a)))) (q (q (q (w 0x384a096c4fb0902 0x1ca43a986f90456 0x393434d8e430312 0x2fbc2ea85890036) (w 0x20344af8b6b1686 0xd5a00dc4fb16da 0x1d144a2877116fa 0x436463f842b1e36)) (q (w 0x6c0ae8b6900fa 0x12c42384fb16da 0x16646a1812d0742 0x220a00dc0250086) (w 0x1d6a03ed0371a86 0x390c72082c30e5a 0x27c42c4869b0d02 0x406c5a18bef0baa))) (q (q (w 0x200c0618d431106 0x221c03e887b0096 0x9402184fb0036 0x6e42080770106) (w 0x943438b8b0925 0x6e42080430036 0x4c459407d8b06 0x36d400288b71122)) (q (w 0x13ec2cc80bb1a86 0x20e56781d48027 0x258c0c681f104e1 0x20a05dc1af050e) (w 0x7bc26b40839a86 0xd7402f412d9b7a 0x6f400c812d02ae 0x320202fc8b3119a))))) (q (q (q (q (w 0xaec163418989f6 0x22dc0c7c26502ae 0xe846a1805f0312 0x14ac6a1901a80bf) (w 0x4c05d808300be 0x6c012804300fa 0x194c42540139082 0x20e57981d480bf)) (q (w 0x9402180bb106d 0x62626488908177 0xeac1d28cd30ad5 0x162c51941f1800a) (w 0x27bc0f88895025a 0x62427d8005037a 0x20fa096c4fb1a86 0x2ec09683a1031e))) (q (q (w 0x4c317801b004a 0x4e420883900fa 0x211c03b8d4301d1 0x2cf200dc841004a) (w 0x216c0a5884b084a 0x94c42085511f32 0x9402180130036 0x20ec35888468027)) (q (w 0x1dc6a18da91086 0x20fc00980250086 0x2da00dc0130056 0xf2c22e814b028e) (w 0x19242e9802b0cee 0xa8414e86cd08aa 0x8fc1fd8d3503fa 0x11544d289c90c92)))) (q (q (q (w 0x212c6a183f707b2 0x323c36690f51f32 0x94021801b0c32 0x91c055401b8026) (w 0x1242a786b911e6 0x94009801b0da2 0x266c3854013907a 0x6e00b80d50c4a)) (q (w 0x3c2473785d501ad 0x98c11587310e8a 0xad40ae91031442 0xe001801a804b) (w 0x14a00dc1a5030e 0x7b437a404986fa 0x385462b40778e6a 0x8647b2407da15a))) (q (q (w 0x1c3439a87868157 0x2ee1248b46816f 0x2f437a8b4b0e7d 0x4b60a18c5681d3) (w 0x195c23783e11a55 0x7bc245848f001e 0x24aa007c0d91316 0xa220a3cd231e0e)) (q (w 0x1b3469a418981ee 0x1a5c0f58692831f 0x220c011880c83d7 0x19dc33686ec83db) (w 0x43dc65581b883e3 0x36486141b98952 0x6e624e81b903f7 0x4a0fec66d0025)))))))) (q (q (q (q (q (q (w 0x7ec24e41f183e2 0xd9c42141fb8d72 0x315c15a8fdb0922 0x7f468a88471096) (w 0x12a40fd8b2b0a66 0x431a110c8410026 0x88441d42258c4a 0x3fcc41b81f11072)) (q (w 0xad424841f18026 0x219411188770443 0x38e44a5422b90e6 0xfbc01483c104ab) (w 0x269c0c1847f07fa 0x25741ad8ff300f6 0x8ac4ae8fa50952 0x1bb475983d91fe6))) (q (q (w 0x2cc43388af70cda 0x4c33b84a903e2 0xbb405a83f28053 0xfa431d86010d7a) (w 0x16e09f805b00aa 0x2dea0f8c7c51e75 0x2d437d422b80ba 0x1aec300863d1db2)) (q (w 0x14cc12d831b05da 0x45a132c15d18ae 0x211c4258845056a 0x2104009866d106e) (w 0xa47f988390ffa 0x3dd43fe40298026 0x792141c01304cf 0x4b440241e58952)))) (q (q (q (w 0xa0c014412d9022 0x317407b89468507 0x14cc096829d8026 0xa7440580290506) (w 0x15f40f8412d8052 0x25043028b070f42 0x3046ef851118c2 0x271c21c84d300b6)) (q (w 0x11cc41d884518ae 0x1a2c68a815d0026 0x16e09688471f32 0x25041bb85d51299) (w 0x212c8568a45016a 0x10e4269813f108a 0x11cc34f8c57138e 0x20ec0ae84810026))) (q (q (w 0x16c42380131fe6 0x20ea02dc12d1a2a 0x211c0ae853318ae 0x2104096805b03e3) (w 0x1bb45ff405b9072 0x4c59886770cda 0x1c412a849e825b 0x95625280f700f6)) (q (w 0xa0e2b284eb0531 0xa0a14ccaa10ac9 0x20e412a814306b6 0x3acc1ec812d0a66) (w 0x19b459886770dda 0x2104009802900b6 0x251417788368053 0x91441d8205215a))))) (q (q (q (q (w 0xad442a82630642 0x3f6c04e8d0a80b7 0x34200884b00b6 0x11c83c80f10736) (w 0x12a487b849d1956 0x50c04d40478026 0x2004402880f102a 0x11e009866d008e)) (q (w 0xaec6f78503109d 0x4c0238ff2813b 0x8aa023c8391082 0x4b6213813f016a) (w 0x20ec41b809b1089 0x19b4420815d1096 0x212a023c0470026 0x3fcc009413f83fa))) (q (q (w 0x88a023c04704ab 0xa0e25188730922 0xa7648282ed0d79 0x2abc06c82b50506) (w 0x212c009903b083a 0x4c81d841d1af2 0x2192141c01304ce 0xa0c4018c5d053a)) (q (w 0x2abc06c84d11a2a 0x40ec2518623083a 0x4c0148ff30026 0x43dc032839a8507) (w 0xa8e00987fd0952 0x3c45e4832d023d 0x12a487b849d083a 0x12a40dc42bb9002)))) (q (q (q (w 0xa8c15d87fd0026 0x1af20dcc2830026 0x99c0dc40a18142 0x107435e41b98026) (w 0x8ec47986288547 0x6e416c423b848e 0xa7441b41b98506 0x40ec20e8aaf01b2)) (q (w 0x4c01484a30c46 0x386c6aa87f68507 0xa76083888b0986 0x35541b584910fdd) (w 0xad470d81410a42 0x364251829d1072 0xa0c53788471076 0x105455781b91a2a))) (q (q (w 0x188c81d841d1af2 0x3fcc01480130946 0x30440e42838026 0x17602e87e4853b) (w 0x68c4d38fa90c59 0x10e442282410176 0x3454512820904b6 0xdcc08583b28347)) (q (w 0xaee21c80d90942 0x1a7c15d81a31209 0xa0c68a81b9062e 0x211c09f88371082) (w 0x7ec59441a39076 0x68c25186d10d72 0x68e14180130d3e 0x2cec3f180630141)))))) (q (q (q (q (w 0x10e40608caf1032 0x41dc06c8841108a 0x3ec18481b90016 0x42ca005c2830346) (w 0x1f8c12880630102 0x128400680d9195e 0x30415188191b3a 0xa0c07d83090372)) (q (w 0x211c420800b0346 0xa2407c839d1076 0x4c0d1830901f6 0x95414181b9020e) (w 0x2714164881c8017 0x4c4008671042a 0xd3c4ae83d880c7 0x2860098b31094a))) (q (q (w 0xc5c34f82411085 0x24145128209108e 0x18c009867101b2 0x50400984e90052) (w 0x4c5ac80a1027e 0x124429440638016 0x231c41381a3857e 0x19b405080631262)) (q (w 0x4c2748847094a 0x6740e340638016 0x1fec15f8503185e 0x19b42618141101e) (w 0x1cc42083090476 0xc3c27480291eea 0x2cc45ac806314de 0x4034009800b094a)))) (w 0x2e0098ff30026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2069013773146144276429606813401112),(2,66527433515093),(3,69521130793681957050974341),(5,9408920467961177366649),(7,453132301362529157024077037655),(9,17114497145),(13,170158133085024647919955050910532459790360),(14,100609676443681),(15,2040039),(16,7379269653164534194229),(17,12953264180),(18,37783101264014817041489945),(20,77077876473539064499798137),(21,123703179010133),(24,1040457422434017433),(26,572025875844210733),(27,34088551882759),(30,7674638256168252833927),(31,8301904128510815764552),(32,999917878961709188),(33,140203169316985),(34,13825794191),(35,42373807874517274248846110174147977281),(36,4169432582853260091399),(37,1148544913002537113),(38,1035937327917334664),(40,144128933447737351),(41,4169432575156477370375),(45,495231026451067486063657656352),(46,3837359656632313913361),(47,14363033724),(48,8855337958877063618584),(50,118761685459079),(51,9408879932815282020505),(52,140203236270134),(53,76473450434696949580144785),(54,2555860939762476901350322098241609),(56,959377231817392261),(59,14647174209519822618628),(62,119688268336826805729697824),(65,68916667879370495026470966),(66,168796837484138685836220244420275793731630),(68,9445881489759759900832),(69,9482639881464035418294),(70,1153027619761135761),(73,1967616586453945731687391428812817),(75,16711688345),(76,125904282943512),(77,2535600813079384717245443517882400),(78,563003284097597469),(85,20771155060629889347681949567219187716),(86,1270064574820999191),(87,544997684231725141),(88,102814874517651),(89,38386088290163452388024345),(91,982955222011103912746469752836),(93,311995045891603033039141576750),(95,16980385985),(102,139654084747447),(105,1144046262251012262),(107,160535408902181),(109,34088551653395),(110,123709488177236),(116,309512818251381413798393987076),(117,212944427136656475319624056836),(118,3173083187703512612868),(119,1148524020133732499),(122,1153045212618539165),(125,1148536115432972423),(126,100065759912069),(127,778601282009859692592451802333586330252427369107312459820),(128,16175128751),(129,76776124467325591144497224),(130,963870386218524806),(137,76775202215699644704063548),(139,279805582297312136092923109401),(142,1013428673951506568),(146,127008022913177),(147,120407060562067),(148,1139543211976958005),(149,2555893128923544553395338852343833),(150,20280732700538902344178825826863214964590309015577),(151,1139543211977056444),(154,38388006895679900590964765),(159,17113776249),(160,10469416985),(161,123155503390753),(162,544741073306273489322171146293),(163,1393949038025862095627276166012075340712001540),(166,373889023844109959390608637956),(170,633898146196754211055391187097),(177,860234813532463157),(178,139102583701558),(180,10470228053),(184,123705863938064),(190,79169199546393),(191,32946918316158942297104390),(192,596751481836411644668101591173),(196,118210252169369),(198,11611185204),(199,1148550411634614462),(201,11074052148),(202,11601918239147480104742537701976965884848447537177),(203,125905893654661),(204,118209782341785),(205,1026924629963341877),(207,1298227737636726419469286296985607),(209,4543794605694857548704310591135773),(210,20771215915286340538450540156099461144),(214,1148524020133732487),(216,7121298999746992775321),(217,125907504169032),(218,1085494518219284663),(221,252558508504491642501588156455),(222,53332153114692),(224,279805884713378602821139709958),(225,53198861120723673651134532),(229,14905541230836763238432),(231,14499703846868267417644),(232,220455974060076),(234,7896161326732369788982),(235,1135011021691519029),(240,4686035998006323879961),(242,69521167687169557197676697),(244,9298239987019668201577),(245,68727664771117),(246,1026875694917255192),(247,53332421566486),(248,8855441568055161266201),(249,698236568946338024480699547666),(251,123616502397244664659386421),(252,2576175538527602074710204653879340),(253,77380661294731738013425717),(254,17114833017),(255,584371778990724007074964283556),(257,572014334193311791),(259,1013427027099984005),(261,30239925592079),(263,563000536124137532),(264,61026586763311),(267,508942496181952557),(268,4612122915423690072093),(269,76775940166527386445865045),(270,5192928284126082152262887993163929),(271,1144046262251274438),(272,534854476883373740126638710837),(273,117110202990646),(274,309510399661912958936715329560),(277,277320633504121257557170995209),(278,8032113996839893140672429026410520),(286,14942295080455551287312),(287,16174760113),(288,311998673001197845845612339246),(289,8892344059559652221088),(290,563003285842657312),(292,508963937866719277),(294,1121514518138265747),(295,9445818445962919026861),(299,215423632351540509353277857810),(300,4685981957011966451797),(303,549493036447866899),(305,562985691106353184),(306,2854842492203634170592453975385132930286272516),(307,999917329071923224),(308,4685981960860726730799),(309,15101075580),(310,37782769240641387679522869),(312,12617809972),(314,2089303612808252278287980057387012),(315,4685909891720541708343),(316,572025879065534511),(317,3173222820734921252888),(326,824228557643063383),(328,69826370838587),(329,1013427027100229785),(331,1026930674324136021),(332,7969952814321806065696),(334,819740897712709657),(335,572025328839942191),(340,387356301359243317),(343,9445881489759424348320),(347,68725852823612),(352,118210990366873),(356,563009333559205917),(357,106115557081245),(358,16979255381),(359,103916399468596),(360,139100905914420),(361,139100905914525),(362,508963939007668229),(363,106115556941876),(364,12952436760),(368,508963389520404559),(369,572010484829167648),(370,139100905775156),(371,20771459321537581091434300898308988944),(372,623988277804234894565610455093),(373,9298010295745312423989),(382,309514329445693545866456375320),(384,118478567708927282362368006),(385,314474553005990655443782287404),(386,972883632921452680),(390,140203236188313),(391,7969952819826344042629),(394,7933059328926924472452),(396,77077913200354432481722392),(398,563017027187785773),(403,139103522553943),(404,983142),(405,628942456993733378521336307797),(409,8412616103307057635356),(414,4612140932572455116853),(420,2576175541247685173355517024067628),(423,77077101647232625978974365),(425,9445881507353623863456),(428,8523364136589280223366),(431,125909114781792),(432,1062975420436652196),(436,8043753310768690602117),(438,15089819488501457166344),(439,1026935627428962436),(440,7121267437711665987636),(448,572025879065714767),(457,436895898267099168),(475,1148550411634532545),(476,139103657705574),(477,67103315980346163873636405),(479,68916926151808524284928198),(482,136904297742360),(485,9150598488138068787264),(488,224306412503116),(490,123155772473377),(494,33853465129440271045009424),(496,563017030140936269),(501,1121520015226888349),(507,9408974517204422500559),(508,216057591832582),(509,1135037413527888044),(513,36573732668494825799581704),(515,69827377635407),(518,454899300049502253),(520,314474552304838721562902642716),(521,55313042265361691200700503),(523,255041340054112651657076809753),(524,9408924972101499543577),(525,968361891083649156),(527,9445881516150925041857),(528,2854841154172281928103448737986290155469152416),(529,1787969185918369801),(544,954848891298914397),(545,6815166954715201037145109479039009),(547,1013428127551529143),(549,623994625882367536027660623897),(550,77379554481080116186423441),(552,123709689569481),(555,139103255052384),(560,20771662167916840768185807199166603289),(561,1842040971433844782),(565,172884214037719770494090109832689462353966),(568,14351972260597132320786),(571,123159597514848),(574,123709353992393),(577,110512060006553),(578,4686036001855420047430),(582,127006546518188),(584,65289853135177458511552572),(586,38386567995586860485615640),(589,8191327264454791602311),(598,7821982504282990583861),(604,139104932864213),(610,436900846740611104),(613,1085478024068391047),(614,33854018585813373099032620),(620,29017651143494064922656795),(621,14757823148216879308818),(622,4464616519029595217992),(625,14228324405),(626,67076048461901),(627,1008922874964869173),(628,123709488275657),(630,463918595274096659),(640,436891499951816733),(643,508966138500735047),(645,594278926672833724275415752733),(647,14905541237437054328885),(650,572024226576769071),(652,77078319199900433626169407),(654,14462679734539102945296),(657,623994323614014656020375576624),(661,7896161332229927927872),(662,8412278309693558366261),(663,4686031508153813434415),(664,20937795382504471522075606384950853676),(674,4612231009513341788189),(691,38388006967746293205311561),(694,58337164770965571198763100),(703,213861857525859),(706,38388006967746843095203917),(711,314474553079777633937912414280),(712,4612154448320548741165),(714,8486475169635620995239),(717,968384433085407369),(718,34155991687203214269472790),(719,69827377619015),(720,314474553042870632792386609225),(721,3800475183379724541977),(727,572025876515315741),(729,3099219652964190969862),(731,76775645023129110087983270),(753,7859236316688711655569),(754,4685941425715099918383),(757,4686036006805437251688),(759,9445746381770938777753),(761,3320765255823653019654),(762,38388006967746843095261249),(763,122106193817089299280568383),(764,4464566976134219612168),(766,72543961761470703555387444),(776,563000534983155748),(778,207992666979528472166406488087),(779,38085258954455229361668140),(782,2535581006341135234067634657280044),(785,77077507516135194125517000),(787,37783064352511172675223568),(790,30225359338372845508173830),(792,69823436044575708728975496),(795,802222928558244474498472001585),(796,4464575992126815543303),(801,8412616101108034379800),(803,563017030879059997),(805,117659958190103),(806,572025876515356719),(809,16980295892),(820,2039910),(823,314470925711986937148620578848),(825,8523368657783106977924),(828,7084252354570109820981),(835,1015860),(838,4612231009512804917256),(839,38388006963242141405921340),(844,4612140935321771057205),(849,140200484135007),(852,2576175536109455283082613892792364),(855,1139528367697559616),(856,4612194980716322824244),(859,3173222820734921252870),(863,1157565308677881920),(873,314474553374970580061811040311),(874,495452590638293065),(875,2398355982997856133142),(878,41875225674211459761850737610986848392),(879,7821991513131512766517),(880,968384434092408985),(888,2039932),(889,216055242866692),(890,218254266122244),(892,213858904293420),(893,222652312633348),(894,224851335888900),(898,4686035998007800537120),(899,3285261),(900,136905371680792),(903,2028456387321843234921523731202072),(904,3350805),(905,1085491218207924381),(906,8523422688884007436341),(907,1157557610485874752),(908,3219739),(910,3318043),(911,3350811),(912,8892371098751414640776),(914,3318049),(915,3350817),(918,3252517),(922,3252519),(923,2089303610390326816050881071562756),(925,216057927548972),(926,4686022491058282971183),(927,217707194990636),(929,222105241501740),(930,224854020571180),(933,14610325736477352624144),(934,3285297),(936,167681563672652),(938,216060075294796),(939,423386198628032519),(942,37479061866046405432672284),(944,69827377242141),(945,2361467000100808409132),(947,4648863265240792809516),(948,314474552378742799696000426038),(949,436900845800923153),(951,30226466282644251840389124),(952,3252549),(953,3318085),(955,3187015),(957,3252551),(958,3318087),(960,222657145061452),(961,14647120165776485146642),(962,217709342736460),(964,218259904036963),(966,4686036000755103006775),(967,468430990793498671),(968,119687788577355255106830352),(969,3318097),(970,1085491218744877209),(971,802216581217963555740656402436),(974,140204444491991),(977,3318109),(979,127005875372168),(980,11419342040929701176033868587937209849138725183532),(982,4685909891718528049156),(985,959377234770149510),(986,1134992872366907445),(987,8892362091551219982469),(988,140202833862860),(989,563003286044237904),(992,58337423097466038848299161),(995,141303418986622),(998,171520924371698959144977193805692927156242),(999,88859885128365020432351286),(1004,14647106647829904506884),(1005,314470623664994976676645617668),(1018,127006345191574),(1023,869299194304897169),(1033,869298644213620893),(1037,8322211925),(1042,1080973871396167761),(1065,47832446869511),(1066,562985691106377760),(1067,127005875183748),(1068,38388006931717495716503634),(1071,14647178713120658104329),(1072,8302016736648811298949),(1073,55313042188794999574552649),(1101,3542202753600629358668),(1116,968380035039068307),(1122,4685936918815997894663),(1138,463922444504809545),(1141,12617556020),(1142,69827377741886),(1143,4686036000755102965813),(1145,140200686117036),(1146,38387195238944507204976679),(1149,14905541237433698803765),(1150,30225359338372845508116486),(1151,8117549265122436989068),(1152,170161290143531123540902925155333061099524),(1153,4685941425715100115014),(1154,34088551882774),(1155,9298113876332685008950),(1157,7969682573058013659200),(1160,977365238222078024),(1161,468430991934496847),(1162,314474553042879639991171342361),(1164,8006751703236677795904),(1165,15503769783),(1166,127008023060646),(1167,1040449724912951449),(1168,69827377872990),(1169,572017632325853206),(1170,1040432127760121943),(1171,136896043286552),(1172,69827377872958),(1174,224855832338438),(1175,1148541614467260563),(1177,106113677860892),(1178,88521223381056),(1179,7969682573058013397020),(1180,1010190507817907441923709272068),(1181,76775645023047735891517446),(1182,314470321470447071964445335577),(1183,436899746289295377),(1185,9445872508951536042172),(1186,3320765255823988736044),(1187,12282151047),(1188,1153054008711561404),(1189,968384434159108228),(1190,153824911840673204354277928702823750582281),(1191,9445881505700194476085),(1192,77077913330985769039609989),(1193,121510330744989),(1194,972890232944377992),(1198,972894631259349149),(1200,1026890542418370620),(1202,9297843613625530097688),(1204,77078319244919384315232309),(1205,725165861937872960),(1206,4685909891720541552693),(1207,69825498669118),(1208,9335137992517187469517),(1210,633902075796004300256049397913),(1211,8892402623948336406704),(1212,15503646870),(1213,30830781623002576042795014),(1214,4361245480440631997371145244827701),(1215,8523287566048020906046),(1216,88520954478620),(1217,14646994047942407692292),(1218,77380144799410672119767247),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1222,572010484829126688),(1223,132504104517768),(1224,14647043574892045975570),(1225,1139534415010627648),(1226,8892371088852520714312),(1228,563017030140600349),(1230,69827377725500),(1231,571992890495352870),(1233,33854018585810625662386222),(1235,32989040255012),(1236,178676679950412),(1237,77380661330763833635692744),(1238,37783433377475084505653256),(1239,571992890495336480),(1240,468430989786751023),(1241,34088551882790),(1242,77380661330765482903134408),(1243,51682885673030),(1244,69827377856604),(1245,571992890495377446),(1246,1139543209829179545),(1247,2039860),(1248,123709488111769),(1249,4169432591650964299855),(1250,8855464076159572877366),(1251,508960090381426720),(1253,2039892),(1255,4058752127208035762198),(1257,563017031214440493),(1259,454914145604223049),(1261,4686035998007666155573),(1262,20106662774517447867734071207283277828),(1263,1135023664799686749),(1265,1013398437112283152),(1266,1035913683047981109),(1267,8412616117598292582454),(1268,68727664648261),(1270,9150233644883486449689),(1273,4169432588350818664516),(1276,38387379737914290452594750),(1279,508942496047505425),(1280,103915527053364),(1281,68725651431484),(1282,563000536661000252),(1283,4169401060404647960601),(1286,4868310679546705728334973842890806),(1287,572008833883758630),(1289,391858252256043033),(1291,136904298799168),(1292,572010484829167686),(1294,572025879736918108),(1295,14905532220887924064300),(1296,15053106176229332672544),(1298,30240126844950),(1299,123708548292761),(1300,4686036001857030864941),(1302,569512871704852527901645709457),(1306,76773873955536453938364563),(1307,84122438541446),(1309,118757524570145),(1310,33854018585804027250196524),(1312,1143983031003390005),(1313,563017031214342189),(1314,4649007398023202455628),(1318,15503704247),(1320,10469679157),(1322,125352715100269),(1323,508960090515800137),(1324,1144000075715485749),(1326,1144030862040801305),(1327,563003286043729937),(1328,6571810230749138825169523169632326),(1330,4169432575156477435921),(1331,572024230469492830),(1332,1040455223477985487),(1333,1040455223679312073),(1334,972895730301067411),(1335,118209782145156),(1339,495453140528439334),(1340,572025877857476637),(1341,9445746381770133455005),(1343,436899747228942415),(1346,38387490413869084560539692),(1347,572025878663061551),(1348,8486529178192438960152),(1349,572019281996062758),(1351,9445602261084499345565),(1353,864776896066879541),(1354,1745020),(1357,118210990178457),(1358,563017031214735420),(1359,314474552378742799696000426028),(1360,118761551593565),(1363,127006345191599),(1364,468430991934283783),(1365,463922444504735766),(1367,1148541614467752086),(1369,8855473099851636269140),(1370,1035945576267300947),(1371,463918595878494230),(1373,563017027993190445),(1374,9372026978707803414633),(1375,140202833617053),(1377,1144053407936053374),(1383,8855464076159304409142),(1384,38387859393796452441759781),(1386,1819489987679658030),(1387,140200014872726),(1389,463926292795432998),(1390,8892344072204908544136),(1391,4685981958661032509487),(1392,72846304040972138493051015),(1396,38085295888482371839295534),(1398,9371972920119112179817),(1399,125357748330601),(1400,1026930674324349033),(1403,1080990369707925609),(1407,9445872500154771898583),(1408,15973802167),(1409,140203907670199),(1410,9445881489758954578080),(1412,77077913344508114606137545),(1413,4612172464368527310901),(1415,4169432588350818648072),(1416,4686035998007196393489),(1418,1787959290313760772),(1420,1837530776884428881),(1421,4169459613798752854093),(1423,118210990121110),(1424,37480722248671019093499948),(1425,47832917008403),(1427,572010485097603104),(1429,140202699579596),(1430,69827377741871),(1431,37478951172067865758367772),(1433,572019281996062790),(1434,69822679752751),(1435,508960089911697440),(1436,4685981960860727042128),(1437,106113677893648),(1439,572025879736918076),(1440,19345063877848428137775132),(1442,4648867771589467684908),(1444,125357748953229),(1445,68725651234869),(1446,68725651234845),(1447,72845824385085578860331144),(1448,69825296998447),(1449,468425493705203782),(1450,33853243727977340482420752),(1451,1040453574210543817),(1452,999917329072070806),(1455,572019281593229374),(1456,1148550411030372535),(1458,1085473625820594336),(1460,4612122914325856264217),(1462,68725651284027),(1463,563007134804615245),(1464,468430992672219143),(1465,468430992873758767),(1466,544994935452770340),(1467,3837386691975651647561),(1468,3837386691975785865248),(1471,486445941273698372),(1472,33853944789819433645621292),(1473,69825297129531),(1476,130857387614409),(1478,9298194951023394496617),(1480,572024229395554336),(1481,563007134804353069),(1482,572025876515348512),(1483,37782953708079925550268453),(1485,108312969494662),(1487,1769964133459124242),(1489,1040449725718405270),(1490,1040401339421220918),(1491,572024229395554366),(1493,1153061708514443471),(1495,33853944789827131569438764),(1496,563003286044237856),(1497,1153054009718079597),(1498,1013427027905290373),(1503,314465183056012789434441646124),(1506,1148550411030372524),(1508,10268852361),(1509,4686022496006152257583),(1510,1040453574143418569),(1512,8523409190181431484552),(1514,9371959417022582866041),(1515,1824027674583752780),(1516,1783495277937418316),(1517,4612194982366664065072),(1518,563003286044188704),(1519,563003284902903825),(1520,563003286043754525),(1522,38388006967722100727685126),(1523,549710362740045312775152074825),(1528,981902929958609095),(1530,68726725288027),(1532,68916741666347340694356100),(1534,68916741666351189388239046),(1536,38387859348748909282779161),(1539,423386197419933718),(1541,1144046262788169902),(1542,436900846203641888),(1543,277325772508900886745327173648),(1546,4612154448320548937801),(1550,68726255427661),(1551,463906499438460975),(1553,2089231806845254059076751080964100),(1554,468430992672694351),(1555,12752183471),(1561,563017030878896181),(1563,9445818456958974992544),(1564,631425591254537249789562233033),(1565,563003286043729945),(1566,10268778512),(1568,436900845800595473),(1569,4685909879624235933721),(1571,572025879736934494),(1572,4686036006804967432240),(1573,37783101295547711215902773),(1575,69521536635570077278847113),(1576,4612194980716792520757),(1579,508960090515644448),(1581,140204444623064),(1582,69521167687169556727668870),(1583,8486475169636828758150),(1584,508963389319012425),(1586,11006967847),(1587,118757994471559),(1589,453124442385452955703035224137),(1591,1842020078028251140),(1592,232759931426677612220204130308),(1595,4169432575156343218193),(1596,37783396429939893804277812),(1597,508966138433806372),(1598,563003285842878496),(1601,8449581677641454919816),(1603,77380144799411771899830473),(1607,1148550411634614491),(1609,123709286195287),(1610,140754199715912),(1612,4686036006804967399511),(1614,1787984030600568836),(1616,562985691710398496),(1617,77077212210552893074104390),(1620,309514329667076999896604573728),(1621,122060287959175),(1623,436889297707253777),(1624,4686035998007800373303),(1625,118757524684933),(1626,549493036112338997),(1627,38388006891177951707627582),(1628,972865490711134217),(1629,572025879736934462),(1630,1031448024491663561),(1631,118207836004499),(1634,571992890830938160),(1636,972891882211819673),(1637,571992890495352854),(1638,571992890495377430),(1643,8449171789044414685237),(1647,68914084943339173848817693),(1648,8892344072204908527752),(1650,37783101291044112729382965),(1653,8302025743848535490655),(1654,972888031169290390),(1658,7896161326732369723446),(1659,255035295166724126634533765124),(1660,1144046262788145329),(1662,4686036006805437218917),(1663,1837528577726980174),(1664,38386715538020300621275180),(1665,423386199433338905),(1667,37783433377475084505653318),(1668,34155954870293305093595161),(1671,9335137998564367016093),(1672,224855832567814),(1674,1080990367828877417),(1675,8522967770889374326806),(1677,572025878662783005),(1678,563017029805056045),(1680,3689610048812018343940),(1681,563000534513369133),(1683,391858251249369095),(1685,31133160660864922755940356),(1687,121504558719036),(1688,14429905031),(1689,562985691710201881),(1692,27204004159657838140555282),(1694,5192928265382676990855906528378902),(1695,9445746381771072995481),(1696,572025879535558743),(1697,1876020),(1698,77077913344508664361976012),(1699,391858251249393671),(1700,3800421139085892444185),(1701,423386198426525721),(1702,8412287323491292061725),(1703,96768634192005),(1704,8302007728900002095254),(1705,76776087785532471915626588),(1707,139104932995288),(1709,9445602264932789985425),(1711,572010484829118496),(1712,9335065932723656401095),(1714,1013398437112578076),(1715,1139543211977056432),(1717,990910679573135501),(1718,66498890031621131545608349),(1722,1837521980522930254),(1723,255033179546553311831286497284),(1725,314474552969038610054706028588),(1726,463918595274121235),(1728,33539064520742),(1729,319773167407251463),(1730,4058752127208774099017),(1734,88520953921552),(1735,572025878663061566),(1736,51682885181459),(1738,19647332212725034982252566),(1739,4649011904371877331020),(1741,279807698175818434919547650064),(1742,999917328065290387),(1744,65289078529574342987677760),(1745,972895727750684819),(1746,1013427027099984008),(1747,1967626491485306554723745220673542),(1749,563003284634443793),(1751,139652338819167),(1753,563009333559263261),(1754,1080989268317249641),(1755,1080917243191697440),(1756,85771571437601),(1760,53332421533776),(1761,508963937866604583),(1762,1148541615004565708),(1763,140203236270263),(1764,2515298598550983041090666382344268),(1766,8449622212786611429512),(1767,30830486416546749686530052),(1768,38386900045993434027507756),(1769,4464566973385440542788),(1771,309514329740787404001386004512),(1772,572025878327337013),(1773,3763342978061292322820),(1774,8486529194685113376822),(1777,2140065532221906542598),(1778,125352446664809),(1779,4169459613798484222000),(1785,77380144655278989489971345),(1786,572013781216305199),(1787,999917878961954963),(1788,13490077833),(1789,116558701961241),(1791,571990141984759834),(1792,29017651170518961356374044),(1794,37783101318059662709833774),(1795,4686022496006420889679),(1796,4685909891718528278553),(1797,572004986935435337),(1802,1783478785128718412),(1806,136905372737689),(1807,990909029500002437),(1808,391847256133115929),(1810,963883583378350217),(1812,1153045212618481821),(1814,232759024621528839717965201412),(1815,563017579560869933),(1816,38387158331941710465277956),(1817,72846082666530805829075101),(1819,51682885427219),(1820,968391028141875336),(1821,7969961814378463568008),(1822,10847144912743133528070),(1826,1842007985816510510),(1833,69827377856572),(1835,9482774990553374711958),(1836,4686036006804967137335),(1837,314474553079777633937912414293),(1838,4058752127208505663561),(1839,572010485164728400),(1840,4685981954812607651913),(1843,255033179546553315131432206361),(1844,2535581002712844998079120905904132),(1845,100615582834825),(1847,68723436593188),(1848,572024229798330447),(1849,572024229798355023),(1851,9297978754047796494389),(1853,563005484866117705),(1854,572013783632502857),(1857,3837359658831538552840),(1858,69826370871355),(1859,270246217769164845),(1861,68726725271643),(1862,4464621033075992436809),(1864,68726724976693),(1865,4685981958661636489263),(1866,1040450275608043655),(1870,508967238012370989),(1871,4612122903329531928601),(1872,2576175535504770962805170025103432),(1873,35738289020960),(1874,391843405828792327),(1876,3763397025106856566790),(1879,4612235519711716900941),(1882,1010196855158192875277879296077),(1883,1819524072808636460),(1886,14227513369),(1892,123314012683421475182051360),(1893,1787976884513071108),(1896,7969898772232433369169),(1899,972883632921452694),(1900,1819489987813892140),(1901,218258762801158),(1902,508963938873499696),(1904,9445818463005617758384),(1908,123616465476733266517180420),(1909,2535529008627396288674104045092910),(1911,4685941425712012869679),(1912,38387453335714109019439118),(1914,68725584339004),(1917,563017030409134125),(1919,572013781216280623),(1922,123709890871453),(1925,106113677393948),(1926,572024230267854903),(1927,118757994471569),(1932,4612140935321771122748),(1935,2039908),(1937,136905372147808),(1938,106115154411670),(1939,8855464044821276532789),(1941,136902620250184),(1942,3837386691973973352455),(1945,31435871780652443064893447),(1950,8855139785649448296541),(1951,1035875748755873814),(1952,37782363340203724858834988),(1953,1876092),(1954,38083524775852071021019158),(1955,106115691372721),(1956,20937105661722705870220209271324483606),(1958,42540184490400455946929042787837460656),(1959,2072696),(1960,8855464099249048592480),(1961,1010193228048634083570570797104),(1964,257522661221307970811783741456),(1967,51131653275677),(1968,563003834994483255),(1969,314473646016437503046470606892),(1973,38386715538020300755558444),(1974,869283249036984348),(1975,680100174420918345),(1976,9334921800489458966577),(1978,999917329071923353),(1979,69826370822199),(1982,4169459613796068098093),(1984,8522967772538641825847),(1985,436896997912944662),(1986,8412417925680926089244),(1987,9371981942711529709673),(1988,237713202851774116047855476780),(1989,1035953272043544681),(1995,1002769818758124531896023425049),(1996,2072628),(1997,824241199543451680),(2001,125905893957768),(2003,563009333223759925),(2004,508963937866588197),(2006,105563317608481),(2010,2072663),(2011,423386197420032007),(2013,436884902144081945),(2014,3837283095438514462745),(2017,8522967772538641850423),(2019,69825095983126),(2020,309513120224685471118810726404),(2021,207992062516618659903748325382),(2026,463922444504735795),(2029,85768417058849),(2030,15053106167432971141196),(2034,110621398517234025747955790),(2035,110621398472192531379150926),(2037,158880638222340),(2038,572019281995980887),(2040,972878135094739076),(2041,1744948),(2044,17281992426353354334483322461829537862),(2046,292768064196575261),(2047,224853684854790),(2048,1744996),(2049,117106109456489),(2050,9372026963314640625769),(2051,126459139006569),(2052,8855337975369738035254),(2053,131954818097257),(2054,1080990368701292649),(2055,8486529200182671515712),(2056,109959283810407),(2058,8855337961076086874140),(2059,9371981927318366920809),(2061,8855464081656862548032),(2062,1463717709329129476),(2063,2398351474450225111046),(2068,4058752127208035393543),(2071,797206957395509303),(2072,1071983719270170824),(2074,69825297080375),(2076,563017030140862524),(2077,1013431976379195590),(2079,132506655056079),(2090,4685981958111478079561),(2094,136905372737751),(2095,139103254085719),(2097,1148554810352017561),(2098,9298194966416557285481),(2099,68010268680586249578479773),(2100,32946770778245046251143196),(2102,65289853135170859092639781),(2106,4058752127207096115207),(2111,50512773408518054708769997407696289825),(2112,136904298799297),(2113,1013427027301343385),(2116,122407281429727605179383836),(2117,222656809082886),(2119,563003286044188752),(2120,563012082606710829),(2121,563009333156831302),(2122,4169401060405856100425),(2126,67625804152854),(2132,9372080965826292457557),(2134,563003284903239712),(2135,990910679572848773),(2139,8486403093895547002934),(2140,328784215422476295),(2141,218256615088134),(2142,8302007727800624390277),(2143,59927746158624),(2144,328793011515498503),(2147,562985691240636452),(2148,18610956671574681050394325957069651972),(2149,68010268667072701447536797),(2151,1013430327178879126),(2156,563003285440143392),(2158,1135030266232430748),(2160,1144019321397625006),(2162,563012082741321796),(2164,9445881489758954430617),(2165,140754200223945),(2166,38385719337267581029810204),(2168,136904298913985),(2170,1148550411634614487),(2172,999917328266616985),(2173,1148550409083920537),(2174,14462706751190205644806),(2176,2619698896935045136423),(2177,436884902009765913),(2178,807168341448901064183173947460),(2180,572010485164662857),(2183,118209782268051),(2184,72845455346594921403482248),(2195,4686036000755103023157),(2196,37782916828106974120386613),(2198,8892303538159263228040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36441b85191209 0x4c00584a9093a 0x55c04e406383fa 0x28628c8e9e813b) (w 0x2c3fe887710ca 0x9920dcc1fd00c6 0x85616a815d2182 0x36c4d980370381)) (q (w 0x1bb410a88388383 0x4b44a242158cee 0x77412290ad05de 0x431c74f82b5040a) (w 0x221c46d852302ba 0x28443d4215842a 0x1ff40dc8215113a 0x18c0058013179a))) (q (q (w 0x4a031c84103fa 0x8566da81b98ce2 0x4c0058bcd00c6 0x207473b8db280c7) (w 0x1ae211dc877138a 0x24144be82ed066a 0x8ec2b584eb215e 0x3a543368bcd104a)) (q (w 0xc14338849d01b2 0x1bc08f81750296 0x4c254800b0082 0x8ec28588268477) (w 0x12a4020806f060a 0x3aa211dc0630026 0x23cc4d9803703b6 0x180410886bd05da)))) (q (q (q (w 0x315a12ace910c76 0x103c283874920fe 0x18ec10886170e76 0x10e42ea8bdb1d22) (w 0x37c657823484cb 0x2ec0e7862d0e92 0x1754300863f040a 0x1a7c12a86bd0bba)) (q (w 0xbb421c825b062e 0x4fc00585990382 0x2c0098bcd1076 0x18c41b87fd108e) (w 0x380477540638476 0x85403188408177 0x18e009800b179a 0x21944e2912910dd))) (q (q (w 0x3194512421590ee 0x144c23f8343042a 0x2ed433890bd07b2 0x24bc33680411792) (w 0x2c2518a6900ce 0x4c0318aaf01b2 0x6e4248880c8083 0x20544088803056a)) (q (w 0x4c03184a30cda 0x3f41b740678082 0x14840dc847f0ae6 0x18c2518aaf179a) (w 0x106020800b0026 0x1040b889ff108d 0x30442582b51032 0x18c33680671072))))) (q (q (q (q (w 0x1b4435c40418026 0x20dc48282ed0082 0x4c0318aaf01b2 0x18e3388db48083) (w 0x4c0058bcd0082 0x19e00982670083 0x2a07ec4230761 0x20e434580670142)) (q (w 0x2c6e3813f1082 0x124442140678082 0x4fc42382b50143 0x128c6e388390ce2) (w 0x4c005804100ce 0x4c0058bcd00c6 0x20e2005c0131fe6 0x25745f84041808e))) (q (q (w 0x2112023c4a5069e 0xc8417686971946 0x18e28182bf1fb6 0x2e46918b4d1aed) (w 0x2194442825b0196 0x210440c850300c6 0x3641b980471096 0x1042528b590932)) (q (w 0x28b2020c0130cda 0x1ff402e87e31676 0xdcc367825321d2 0x1744a784a080bb) (w 0x2f1436788371076 0x5043fe405d8016 0x17441b81fb0952 0x17600586cf0026)))) (q (q (q (w 0xbb4482829d1001 0x25444a586b901e2 0x12642ca80d9008e 0x74c02e84a516b2) (w 0x1043678bc51082 0x16d2020c0130016 0x127406c8a25033a 0x4b202ec0130952)) (q (w 0xc9402d826305e6 0x20ec0ae82b51d3e 0x20dc02e87fd1072 0x1864336862f1096) (w 0x4c5e6800b076e 0xa020c0411082 0xe40190c7013a 0x3fca02ecb151449))) (q (q (w 0x401a020c0130082 0x18e00980410ce2 0x4c033c6711f15 0x3047c2882a82e3) (w 0x19c424c8a89008e 0x2bba0dcc013094a 0x74e0098bcd0ce2 0x431c42a81dd0005)) (q (w 0x74c03140039002 0x1dac17340418082 0x12040968845148a 0x814005862f0d3e) (w 0x91413183250642 0x3dd43fe90ad056a 0x3dd40a1883b0026 0x18e020813f0026)))))) (q (q (q (q (q (w 0x3a42096cb611005 0xce20e6c1cd175e 0x1b3c5e2830905b6 0x30441c881904a6) (w 0x3dd40058063025a 0x18e42080130082 0x10940098aa10ad5 0x74e36782ae825b)) (q (w 0x4b440580c1104d 0x1cc1e4845f07aa 0x37dc006804706c6 0x18c2528cab0932) (w 0x1040098f750016 0x11e020800b1606 0x4c7ba81b902e1 0x2c58180470082))) (q (q (w 0x1060098ff30082 0x128c2748bab0c45 0x2c02090f50d9a 0x16745a2400b8026) (w 0x11e38887748083 0x18e07b87f503c9 0x206408c83691311 0x14cc04e876b1b1a)) (q (w 0x12a400585530aaa 0x2c2a788410026 0xa096c13f1072 0x200c40581430136) (w 0x4fc41b8473025a 0xe009800b0a9e 0x50c4208c0d00b5 0xc41c81070742)))) (q (q (q (w 0x4fc005854f0a66 0x3b5c1b489868007 0x3c3c6dc405b8952 0x3cf204dc4a90296) (w 0x4c04d856518ae 0x4b609f800b0a66 0x230c41385cf0345 0x12a4032805b025a)) (q (w 0x15542a9854f0026 0xc3fe813f0016 0x8047488c22825b 0x2942ea909104ca) (w 0x178c47f88430596 0x96c18b869f0ce2 0x211c16a814b12a6 0x1f8c04383a12016))) (q (q (w 0x310409f80031b6e 0x4b42998013106e 0x2c2aa855307b2 0x210409680c11032) (w 0x23a096c00b0a9e 0xf601e809f160a 0x1b3c12990e90ff9 0x140c04d8564811f)) (q (w 0x4c04787fd1032 0x4b409f800b0a66 0x153c420408f8006 0x21c01e41718016) (w 0x116436782531676 0x30462088190fc6 0xc0968171011e 0x15542a983d90a66))))) (q (q (q (q (w 0x443c33940038016 0x12a407b81af1966 0x153c00987fd0052 0x6a488740298016) (w 0x21c3ff88ff0596 0xc2403187fc807b 0xc1d080130052 0xe840f888388053)) (q (w 0x443a031c00b0052 0x5bc04f88ff008a 0x1fcc2128251010e 0x20b44a98c410ad2) (w 0x154c1ec853318ae 0x116009800b0aaa 0x20643f189530079 0xc24022814b02b6))) (q (q (w 0xf6400980c100c6 0xc00585550aa6 0x2c2a788410052 0xf61868c5c8053) (w 0xe8400987fd1a62 0x109c60740458006 0x98c2b48bb1040a 0xad40a18fbb064a)) (q (w 0xf641ed854f1072 0x18bc09f85550aa6 0x14cc62081070052 0x153c42080450016) (w 0x2f8418c40458016 0x309c0a582cb0282 0xf40e9833902e2 0x3ec18482530d9e)))) (q (q (q (w 0xc1398029008a 0xe8400585330026 0xe0098ff3027e 0x2272014c66d1029) (w 0x4032022c66d12ba 0x1242025c0130096 0x12c09f88430f6a 0x1294336867112ba)) (q (w 0x20e441d87fd108e 0x15542a983d90026 0x44b2025c0030016 0x12a441d806380f6) (w 0x15542a983d90026 0x12c3fe80030016 0x387c24b86dc8097 0x1ec18a807180e2))) (q (q (w 0x114336889d06b6 0x153c00980290952 0x2c2aa855307b2 0x14cc5f040458006) (w 0x12a4032805b1042 0x4c00585550aa6 0x1c400640878006 0x21c1ad807b1c72)) (q (w 0x4c254806500b6 0x15542a983d90a9e 0x2572038c68b0016 0x1c44028087894a) (w 0xf64001804b008a 0x4c00585550aa6 0x27e338880c811f 0x19c440685d50591))))))) (q (q (q (q (q (q (w 0x1c4423808f0ff6 0x1c6009804b008a 0x2f240df81830c21 0x6dc15f850301e2) (w 0x25a401e882118be 0x12a403290e900c6 0x15542a983d90026 0x1b3c34580030016)) (q (w 0x11fa01ec3b704a6 0x93c3388ee107f6 0xf440284a506b6 0x1a2c03886cf04a6) (w 0xf64009804b008a 0xc00585550aa6 0x11615a8678807b 0x20ea025cfdb1071))) (q (q (w 0x26a025c04b010e 0x1ff4254806500b6 0xf64009803d0096 0xc00585550aa6) (w 0x20ea01ec0131fe6 0x14cc14c404b8006 0x154c1ec835b094a 0x12c009800b0aaa)) (q (w 0x20ec04388188097 0x15542a983d902a2 0x2c009803d0096 0x2c2a788410006) (w 0x2e5eb8c568007 0xf607b8be71b91 0x3a4c7bb8e9d1289 0x20f44228b370c06)))) (q (q (q (w 0x315c21c884d0a7a 0x26e468e8bae8097 0x196001884c80b7 0x1a840928cb5106d) (w 0x11d41a58dc90f12 0x13e45ec877b220a 0x10e42cc8481107a 0xdcc6ce40718a7a)) (q (w 0x13e0278bc90766 0x12c301803d106d 0x13ec2698533108a 0x10e42b58c5709f2) (w 0x14dc29e80710006 0x10e42b584fb18ae 0x211c41e80650ffa 0xf4201ec83b1d7a))) (q (q (w 0x15ac1c98b2703ee 0x20e44de884a8097 0x12e29e804a80e3 0x20dc043c0f70229) (w 0x120424a8c3d1b1a 0x23e025843b0262 0x1f8c4c480812221 0x30f40988d8d022a)) (q (w 0x10ec212808f1072 0x19401e87fd0096 0x3adc5a883228097 0x3cca047c781177e) (w 0x196432e8fe506fe 0x344423c81dd04de 0x159404782b1064a 0x109c3c087d107a2))))) (q (q (q (q (w 0x23e1c98b270ad2 0x4444040c0810835 0x5ac4de87f700ea 0x15a421288390137) (w 0xbb41a589f881f7 0x250c6f985d3101a 0x205436d82df1a1e 0x23c07d88030fbe)) (q (w 0x10ec21384eb0c4e 0x18bc02585690aca 0x1bd201ec065007a 0xf441e404b814e) (w 0x16a01ec83b1d7a 0x14dc29e867d04da 0x20f401e8a5080b7 0x23e03a8086807b))) (q (q (w 0x20da07dc2f50551 0x120424a87e3011e 0x15640a1815f0296 0x212a047c03d00ca) (w 0x1824176863f1ee2 0x52c41c884716be 0x158427d81f71aea 0xbec10886ac822b)) (q (w 0x1940478114825b 0x13ec0384115807a 0x21a08ac115011e 0x14cc2af8837009e) (w 0x1d4506404f8296 0x26a043c825110e 0x21c41c82530ada 0x158c212843b0872)))) (q (q (q (w 0x13e032814b009e 0x34040488345161d 0xbec74e863f1b36 0x9ec352884705f2) (w 0x4424240855f0a6e 0x94404080a2810f 0x10e4412888700ea 0x52c0438563084a)) (q (w 0x441203ac065009e 0x23ec23583450efa 0xbec884805b04da 0x12042af827b00e2) (w 0x23ec04d405b8c5e 0x9ec0b088390e4a 0x16c2b184250876 0x194098848100ea))) (q (q (w 0x23c01e8115009e 0x20f4064883b0ffa 0xbe430181c0807b 0xf4528404f9eee) (w 0x494422403d907a 0x16e41d85c7106e 0x1d606487fd007a 0x2bb417e866b11c5)) (q (w 0x1d401e80030902 0x32403a848101f6 0xb2c0b183368103 0x40140b582530202) (w 0x120480b888d102e 0x20441c40878006 0x1c404c8642811f 0xbb40d887fc80e3)))))) (q (q (q (q (q (w 0x13ec4ce82a9054a 0x23c805825300e2 0x1d401e8481010e 0x20c2038c0c90102) (w 0x33c4ed83330cd6 0x21e06790148103 0x2d92047cf4315dd 0x207c49982a505da)) (q (w 0x346c4ce82a90ff6 0x194040808f0882 0x1d403880870902 0x20f40388dfb007a) (w 0x1c607b87fc807b 0x29bc24b807312a9 0x2cac258867b1cae 0x212427d89ca80eb))) (q (q (w 0x6440ff85968103 0x212a043c24b0bda 0x2064208f4f0102 0x23e3328ce51085) (w 0x417400f8845108e 0x272c331884b0102 0x26141ec40919092 0x26636c897115fe)) (q (w 0x26e46b84fb114d 0x22ba051c965100d 0xdfc2f94115a152 0x49c5f8416386ee) (w 0x5be7a38a8e824f 0x2040b8d0f11091 0x552040c0911072 0x3bc2048c4af0dca)))) (q (q (q (w 0x55617d820b1b86 0x64615682bd0e7d 0xd8c1eb838b169d 0xeca0d1c30f00e6) (w 0x12ac6a841b78076 0x7245cd8ce08373 0xefa039c00d00e6 0x32c07541bf9ac2)) (q (w 0xc12065c25b0172 0x3ae08c80f11792 0x74e42484a709c5 0x354a0f2c6651019) (w 0x159c42141f1803e 0x1994331884b109a 0x198c33281f1108e 0x295a0f8c8490102))) (q (q (w 0x20436589ab0a66 0x7c40e98849003e 0x74c7d689c683a7 0x74e41d88470102) (w 0x29044418a1d1119 0x7de333884883e3 0x199452e8a1d1085 0x28740f241fb9096)) (q (w 0x212c04081fb102e 0x211c0fb88491e9e 0x7ee3ce84e683cb 0x7920ffc6c91369) (w 0x74c42481f703f6 0x79604b883883a7 0x55e17a81571ff9 0x15aa0fdcc511095))))) (q (q (q (q (w 0x9345e484391476 0x22fa10ac847096a 0x854461888103f6 0x199404b80810cc6) (w 0x211a0fdc1d31092 0x212c332809703e2 0x2040fd81ff0cc6 0x74c42484b5003e)) (q (w 0x163c45241d39076 0x396c42141f1915e 0x212c0f8884d0902 0xe8424086650cd2) (w 0x43aa0f8c6630cce 0x7c442041fb8dd6 0x20e437190ea83e3 0x3d3c0fd41f183e2))) (q (q (w 0x21240e981f1062e 0x198c6ec884a83f7 0x8561d083c483ff 0x13a410a81ff14b9) (w 0x212404081f103f6 0x43aa0f8c84703a6 0x1b2c87541fb8d7e 0x21240e981f11072)) (q (w 0x7fe3338ebc83e3 0x20543328c511019 0x2040f8866303fe 0x16120f8c8471092) (w 0x85629b8bd71632 0x41c1d083c50dd5 0x8ee33190eb012e 0xd0c0c1804d0dc1)))) (q (q (q (w 0x175403d90e518f6 0x1d487c4245908e 0x249c122888280eb 0x25c083801f03f6) (w 0x1d611d80750cca 0x199403a8f270de1 0x212404081d303e2 0x2060ff884880eb)) (q (w 0x1b7c42641d38ffa 0x12d46ab86671096 0x12d462d8f2303ca 0x1d6424807503a6) (w 0x6bc0698307154d 0x7c60628c7081a7 0x14fc4768b2d0ec5 0x15744c88e1483f7))) (q (q (w 0x3ffc7c183d083ff 0x3d2211dc0e30eae 0x308a122c0e304b6 0xd4c210424b84be) (w 0x1b9422d8671096e 0x1460ad8050849b 0x19f44ce90690d29 0x9564d18920849f)) (q (w 0x2c2212fc6711871 0x18144d442658a42 0x99e320863f14c2 0xcea136c4bf023d) (w 0x51a0b7c6e702de 0x34415a8a050d32 0x1b441a9414789f6 0x237c05f888884f7)))))))) (q (q (q (q (q (q (q (w 0xa6603a883e8507 0x25e40680971105 0xa8e42480cf1395 0x20620bbc1771e1d) (w 0x7dc41e42a38546 0x1d441f881b03ef 0x10e40ae898c8577 0xb1e40d883c8587)) (q (w 0x58c59c877114c1 0x17142c2853717b2 0x2d2a16ecc470872 0x7943fe42df89de) (w 0x3d2173c84903cb 0x364469542f38dc6 0xb9a17ec4ff0aba 0x199429643058102))) (q (q (w 0x7dc42482bb09f6 0xc1e42383051082 0x38a41768e2110e1 0x249c44286e305e6) (w 0x352441b42f3803e 0x2124151830705e6 0x20e214cc1f70532 0xa8c183829907d6)) (q (w 0xa6641d82e71092 0xa641838a171091 0x7dc04786688533 0x211c15d82991092) (w 0x248c49e8c06811f 0x150473842998a76 0xaee10685aa8547 0x1b2173c55b1ff1)))) (q (q (q (w 0x25a036c5350a72 0x206c27d846713ae 0x2124332809685e7 0x160417940978102) (w 0x20441f8849012e 0x212204bc1f700ea 0x25c15a8f191e3e 0x7dc03a883f1036)) (q (w 0x23c04088490e12 0x159422185628103 0x6f61a881bc812f 0x206c0408cd71129) (w 0xbce0fb8075107e 0x52c1718cd711a5 0xbcc263807b023e 0x20fc40d81d31092))) (q (q (w 0x3caa179c1f700ea 0x23c42482f320c6 0x210418281d30102 0x57c76d879085e7) (w 0xa8c1718383211e 0x18bc33e8a190a76 0xc140de881b0102 0x7dc179808f1082)) (q (w 0xca44268075107e 0x1d43638c9480eb 0x212404081d3011e 0x23c42481d31c3a) (w 0x3d0c33688d080eb 0xd417d8d208103 0x36d445f804f0382 0x27c33888cd11a6))))) (q (q (q (q (w 0xe844d380170102 0x6dc13f408180ea 0x1cfc58a84230dea 0x13c21c81c105f6) (w 0x211c426808f84b6 0x36d405a89a7002e 0x269c0c380750742 0x11da04fc0810ce2)) (q (w 0x27c46188c9167e 0x2cfc014409f8102 0x204440b80810053 0x9240474081813e) (w 0x173c05a80c50872 0x213403a8847011f 0x3aa402e409f9082 0x4e42b5405d8e7e))) (q (q (w 0x14040054139827a 0x96c10881548017 0x20404f87fc827b 0x22bc00b87ac8103) (w 0x27e06489a71142 0xf4704808f116d 0x27c52e80750742 0x20403a83a1007a)) (q (w 0xf4404408f9082 0x1844058807000a 0xe8403a8081011e 0x206218889a80c3) (w 0x13c3018e9d1845 0x5c2e38eef0872 0x1d412d80b5134e 0x48c58a871a811f)))) (q (q (q (w 0xbe414d8537120a 0x269c00b8685206a 0x27e12d80b50182 0x1d72047c08f108d) (w 0x10e402782490182 0x96c2e38eef05ba 0x12145eb404f80ea 0x11cc027884682ab)) (q (w 0xf441f404f811e 0x1d41d08c01009e 0x8444d88de6809f 0x2132047c0750b8e) (w 0x310c46e404f809e 0x430437d8ad5022e 0x307c0ae80c5016a 0x2b42027c25b009e))) (q (q (w 0x5c05a8c2303ce 0x45e03a825b134e 0x96c77790bb0e7d 0x180c7bb85c720ea) (w 0x77c7be415f80ea 0x3bbc7bb811702be 0x13c46188c90c06 0x1d403085c704b6)) (q (w 0x269c014818a809f 0x45e10a8c468053 0xb5401481390eb9 0x10e474e873f0e5a) (w 0x12c66540299eee 0x1d0c3a281170052 0x41d47bb803d0e7e 0x180c04788091d3a)))))) (q (q (q (q (q (w 0x205c82a843905aa 0x171c02788111016 0x1d41d0825b00c2 0x56c11a8f528053) (w 0x2d42118e83161e 0x1d1c4b78b5f0f02 0x1d0c3a286f90ec6 0x8d4320404b8e7e)) (q (w 0x4414076858d195e 0x1bcc3bc87490872 0x21dc49288d6809f 0x18b2030cfb50a76) (w 0x2d41378017009e 0x19846e08470809f 0x23e0c587290afe 0x198411a8dc10ea1))) (q (q (w 0xd1c2c685890c82 0x2c3c1d98039195e 0x2d4047804f00aa 0x974064826f002e) (w 0x13e21c804b0d0a 0x45e304853d0d4d 0x1843dd84ff03e1 0x45c027853b1cc2)) (q (w 0x13e21c804b0d0a 0x1bf43168b1b07a1 0x4e605a826f002e 0x154587858d1641) (w 0x196433e826f0272 0x2f2c74685370a7a 0x1d4027860b15be 0x2c0440e404f8872)))) (q (q (q (w 0x33443541b79056 0x2a5401e41bd916a 0xe8403a81bd03a7 0x196452181bd80c2) (w 0x10e40278fa904de 0x1d740a8800a809f 0x2f2c3b1400b8e86 0x25120a8c67d1252)) (q (w 0x1d8c211896f135a 0x6f433e82ad0322 0x13c124860b0c12 0x44120dec0b50872) (w 0x14f45eb877707ca 0xb1456f87590ebe 0x10e412480610016 0x6f4746829102a2))) (q (q (w 0x10e402782490182 0x13e014884700ea 0xe8468a80cd2011 0x13e03a8029009e) (w 0x14f43be83e32209 0xb0c62b81cb0cde 0x211c0ae8439140e 0x1842e7884680c3)) (q (w 0x13e4268075009e 0x1861bf80550765 0x299c73985370271 0x3a4c025868504ba) (w 0x10e403086031d3a 0x32ea025c0750b8e 0x12c148800b0ec6 0x10e43018e931d3a))))) (q (q (q (q (w 0x2e42380750b8e 0x315c74683e90cdd 0x57403a8603140e 0x13c426800b108e) (w 0x2e3fe88410052 0x2c42581fd00e9 0x2d40ff883e8053 0x42b462b89c70c96)) (q (w 0x1d400580030052 0x38c69180408097 0x10e42e7825b0382 0x10603a8b4b02ba) (w 0x295c27784ff0475 0x20fc41b80410aba 0x2c001869f0096 0x20fa020c02900ea))) (q (q (w 0x20e2025c0750006 0x12c01288451b8e 0x211c02080290016 0x13e1dc88d68083) (w 0x260a066caa11695 0x2d2c691873f168a 0x43484e413984b6 0x14d442f846100fa)) (q (w 0x171c21c8d090766 0x20fc423837b00ea 0x10400580030052 0xfe487e400b80ea) (w 0xa612d80e32182 0x10a4218846d1b2d 0x95c1d98a13091e 0x2d40878a250412)))) (q (q (q (w 0x1d42e780e31c42 0x2e00588408083 0x1ea2086cfeb02cd 0x4274630846d1486) (w 0x38842d18a131556 0xdec03a85cf01c6 0xdec69e8aaa82a3 0x2e00587fc837b)) (q (w 0x348c2ed822d0c81 0x2ac2ae8e151696 0x2dc39181610092 0x10e412d82d50432) (w 0x2ae27790948093 0x2dcc31b8b93143d 0x1e04133876f0ee2 0x561d980150f0a))) (q (q (w 0x3af20e0c26b1071 0x2f9402e41cb952a 0x290c86080c50a2a 0x14cc83341e78cfa) (w 0x18ac4908425036e 0x19f4100860b1796 0x394c24689c4836f 0x35b415282db0ce2)) (q (w 0x79c42288190a42 0x30478584a30742 0x1f8a0f3c84d0ab2 0x30440c8521089a) (w 0x1ba415a89ff0946 0x1d433b81e71072 0x14c11e41e78d16 0x9f46ed88fb0076))))))) (q (q (q (q (q (q (w 0x31405a8109144a 0x96c2e7867d0a2a 0x156442680750182 0x29941b9903a80a7) (w 0x1c9447681670a66 0x173c2ac87430ec6 0x73c63b851c83e3 0xab40668b3f0686)) (q (w 0x290c06081b703e2 0x52c03a85cf0cfa 0x79c029884514d2 0x14e42684a30ab2) (w 0x2064275844d02f9 0x53c374884d133a 0x19dc0298317056a 0x79c251868b00ea))) (q (q (w 0x167c67f892080a7 0x1dcc31b86330e8a 0x21545ca864d133a 0x290c15a850f1866) (w 0x14c41f40cd8cfa 0x14e0e5800b1d7a 0x16a20dbc9931159 0x1e5a0f3c5a72202)) (q (w 0x43c37d837f1666 0x1dcc06480c5016a 0x1d474285cf0e86 0x25341d941f18c06) (w 0x311c44d8163080e 0x17ac2ea867d1d5e 0x32403a85cf0c06 0x3b408841f7816a)))) (q (q (q (w 0x3a4c3c7837f0752 0x7dc15b82ad0ec6 0x31405a80cd02be 0x311c65d85cf0192) (w 0x33603a867d1486 0x19f4521827903e1 0xdfc08640ed819a 0x1d8c749878f087a)) (q (w 0x2d40fb82b7055a 0x3b40af80c1018a 0x311c33e8a43019a 0x213403a85cf1976) (w 0x14c00581cb0ab2 0x19b4471404b8096 0x2132029c48117aa 0x12c1d080750042))) (q (q (w 0x3b60858938819b 0x1dbc3c287d90761 0x7ec0708be4821b 0x57e33e8a431f8e) (w 0xeca014c0410051 0x1a3470083750852 0x1e7a020c5cf000a 0x19fc28680410846)) (q (w 0x175454e83471f4e 0x1d42e780051896 0x424c7004041856a 0x17541708c151616) (w 0xdec2e780050afa 0x40743cb41f180ea 0x1d409f80cc83ef 0x7ee060882a827f))))) (q (q (q (q (w 0x1564014829d1b8e 0x207a014cabf0d3e 0x7f602287e113fe 0x19c441c80411085) (w 0x156406080b50052 0x12c06680130016 0x1f82014c13f00ea 0x20da0ffcabf0182)) (q (w 0x12c09f802902a2 0x944157800b0ab2 0x33436881ff02f6 0xa41bd8a650016) (w 0x33603a85cf0096 0x280c3028d071c01 0x2adc4e7909d056e 0xdec2e780051556))) (q (q (w 0x42c0fb415180ea 0x3ffc06280ec8217 0x54440f80e10082 0x173c00280450182) (w 0x10603a837b1afa 0x181c68382ad0175 0x54432f846d0c0a 0x1455b89cf213a)) (q (w 0x2ee03a837b0b9e 0x2ec06281f10215 0x1d42e780050ab2 0x334020813106f6) (w 0x4fc025800b0ab2 0xeba005c8470052 0xa64f481670866 0x197c5a58d230d51)))) (q (q (q (w 0x217c7748e01021a 0x1e141e880c50182 0x171c1c08e7d090a 0x10603a8d7d06f6) (w 0x202005c00b0ff9 0x4f40968edd0d06 0x2e7a025cb350a5e 0xc8409980a909be)) (q (w 0xa9c6ff8b830e66 0xdc0258ea9034e 0x96c4cf82f5042e 0x228c01e88a08097) (w 0x2a6064808180ea 0x1d205dc1291095 0x3b641f80cd80ca 0x2102086c1b51071))) (q (q (w 0x1d41d08a95007a 0xc45d4129907e 0x3ed4425412d91c6 0x4f606287da8267) (w 0x3f9430985371af5 0x4fe33e90ad1722 0x31405a8561011d 0x96c33e89a7133a)) (q (w 0xf3c7f3408f806a 0x198405a878309b6 0xab40c881d10f12 0x73c3e5813f011e) (w 0x19f428a803504b6 0x43041fc87ca811f 0x19f428a8035027e 0x2f5c2038fe4827f)))))) (q (q (q (q (q (w 0x23a0a8c4850766 0x1f4c0a8408f88e6 0x3aa43a280550076 0x241451282f911f6) (w 0x23c2e6813f0212 0x19f403a8515006a 0x72c42083a10152 0x2e5a047c00b0c5e)) (q (w 0x178472940a99a72 0x23c41b413f857a 0x2114086883e811f 0x2c047884103c2) (w 0x3c2c61b408f8396 0x156441c86e5021b 0x23c47780c11d7a 0x20dc41f800b0396))) (q (q (w 0x1c4c0da81fa82a3 0x23c005883f1072 0x2bbc1d8417b82a2 0xdcc77d873f0846) (w 0x19c41a1891b1086 0x449c17880b508fe 0x19f41d088450946 0xad44ce84eb0c9a)) (q (w 0x20fc064883d00ea 0x23c0e5815102f6 0x1c9402a8028811f 0x42e412b85411f12) (w 0x289409e88fb0df6 0x145406280b51f8e 0x30401a80e31c42 0x18bc41b867d1c12)))) (q (q (q (w 0xa604781cb0016 0xa4047828d1081 0x4f6389814080ab 0x50674890691695) (w 0xa402a813d1071 0x78442040298016 0x3f1c705824e80ab 0x98c18e81090cbe)) (q (w 0x449c0608f971d6e 0x30cc15a899d07d2 0x32402a85590cfa 0xa60e5808f0052) (w 0x3b202ac065107d 0xc464408f8052 0xa4426413d9162 0x106458088368053))) (q (q (w 0x2c42280290c32 0x2ec0054029811e 0x147c04c408f8252 0x23c41c40998946) (w 0x27e156809e811f 0x3bbc05dc25b1ccd 0x27c01a825b0b8e 0x183426c412980ea)) (q (w 0x2d2c7bb8dff07d2 0x32405d82ad1d22 0x3bbc01a80c10252 0x4a603a85c704b6) (w 0x1bec476837f02a9 0x5462e387430ec6 0x10bc85689e91f79 0x1e3c29b816282ab))))) (q (q (q (q (w 0x55430789291242 0x5ee03a85c70cfa 0x2d2c27780a90399 0x2a612e8e6f1d22) (w 0x58c3c2876f01f9 0x39cc09f8d1d09de 0x55405a80c50192 0x54403a85c70cfa)) (q (w 0x324739817b0152 0x19f40aa80b5018a 0x23c09480750b8e 0x2104005862f0052) (w 0xfa426f8cb681fb 0x2d2c17c8dff206a 0x2d461182ad1d22 0x96c7778035018a))) (q (q (w 0x4a62ac80750b8e 0x43443487131045 0x1b9409480c90182 0x2c07e8559107e) (w 0x3b441c808f0052 0xdfc31c8796811f 0x1cfc3b986fb0846 0x1bec1bf879681fb)) (q (w 0x3adc11589dd0ee6 0xc84192829f05e2 0x137c091410d8b8e 0x9745c186850536) (w 0x8e43a487190e76 0x240c2224123863e 0x1841d88797068e 0x1dcc3c986fb06fe)))) (q (q (q (w 0x171c07e874280c3 0x80c14f832281fb 0xa9c03a85c701fa 0x9e45ca80fc8253) (w 0x48c0308eb681fb 0x171c07e8159021e 0x31415a80c904f2 0x1d40f080b50182)) (q (w 0x20f42518d6a80c3 0xe840a1881905d2 0x98c41f814b062e 0x324345806103b6) (w 0x30415a899d09d6 0x18bc014808f0396 0x231a030c0ed0016 0x112c445408fa0be))) (q (q (w 0x23e04781b70cda 0x3974555860d1b4d 0x35f42e3853b118a 0x23a07ec0751cfa) (w 0x171c00280fd0082 0x21da047c0751802 0x4a4086412382ca 0x42c55b410d80ea)) (q (w 0x7741378b750cbe 0x43415890bf064a 0x3f402080c51afa 0x1d41bd85c7000a) (w 0xecc2a083dc8083 0x4240878aab0762 0x23c07e804102b2 0xdec2e3862f1cfa))))))))) (q (q (q (q (q (q (q (q (w 0x2ddc3e6404180ea 0x2aac4e7878f08da 0x38c71085a31426 0x1d46be837b0b8e) (w 0x103c15d87cc811f 0x2adc4e7865b08da 0x35f41bd85c71556 0xfe418040fd80ea)) (q (w 0x23c07e80e10216 0xdec3178041018a 0x18403a85c7000a 0x2e3fe80290016) (w 0xa61588e871989 0x101c00c8011075d 0x3f9439f8ecb0b3e 0x19f428a90351a2e))) (q (q (w 0x37442e680fe8023 0x9f2020c67d1702 0x96c17c8e6f0c2a 0xdc07d85b280c3) (w 0xbd466685af134e 0x15745ca408f856a 0x39cc2778bbf128a 0xd246bd40fb8cfa)) (q (w 0x39f41bd84850702 0x239207ec0750b8e 0x195c7e48d85081e 0xc740c28b530caa) (w 0x2aa44d380e51a46 0x1d42e3837b04b6 0x54c3a540e5857a 0x328418f8fcb0dea)))) (q (q (q (w 0x5c67b82751646 0x96c5548c1f218e 0xad403a85c7000a 0x3adc7af824e81ff) (w 0x267413c878101f6 0xdec1c084851cfa 0xad403a85c7000a 0x280c5a982e681f7)) (q (w 0x141bd8aab156e 0x3f52085c0750b8e 0x23f4308810d85ce 0x171c002837b0b66) (w 0x43e08580a700ea 0x10bc27f820f0759 0x39f43b0824e8253 0x1d42e380050702))) (q (q (w 0x427418e4143856a 0x3961bd825b01ca 0x193417883e90081 0x1063478e53133a) (w 0x190206bc0d7134d 0x6dc45141519632 0xbd40dd89ba82a7 0x29ac2288bd082ab)) (q (w 0x58e0dd89b282b3 0x59646980031165 0x5ee45b800311b9 0xeec0ce853312fd) (w 0x2ea0c2c2f51376 0x96c60f82b1054e 0x77417780ba836b 0x6d41928321134e))))) (q (q (q (q (w 0x6d612d8c1f02ba 0x2fe43d80bf1125 0x674422891d107d 0xd402e80df144a) (w 0x20ec33e8515013e 0x6ee00581cb018a 0x12945d1859b0c61 0x20ec422883f106e)) (q (w 0x3240dd883d0016 0x2cfc64e8e6e8377 0x57c54f87630f0a 0x19f41f08a43022e) (w 0x2a1c29d88ed018a 0x167c6a58d5e82bf 0xb7c0ca41cd8a76 0xf840af81cd1346))) (q (q (w 0x14ec5438d4111da 0x72c33e81bb1c12 0x227a0afc1cb03c2 0x1720cac8910006) (w 0x15202ecb45006e 0x4e20ddc07502be 0x3a947db81110aba 0x2d451282091bb6)) (q (w 0x96c71080e3018a 0x21340348838839b 0x6ec42281cd00d3 0x22ba0e6c1cb02be) (w 0x9486441cf8026 0xad406282ef016a 0x7460ae82631d3e 0x940edcb03108d)))) (q (q (q (w 0x744422884d106e 0x72c0af81bb039a 0x96c77f80ba82bf 0x1d402a809f006a) (w 0x157c01c8d82813f 0x39bc3b18e930f1e 0x175439786f50316 0x3abc2f58bd717b2)) (q (w 0x180c65d8a671486 0xe633e80750b86 0x25bc1e885df1615 0x79c3b187450606) (w 0x3774437857d0e7a 0x19f403a8e730b32 0x29b407c81268177 0x12940d1895d001a))) (q (q (w 0x49e41c84cb107e 0x2ec5a584ff0151 0x2064093886f027e 0x2d401c88470ce2) (w 0x39cc04f80c1018a 0x72c0af883b0cfa 0x15475e84730016 0x2de4054403980ea)) (q (w 0x5942df857d0baa 0x13fc0c185d306c2 0x2d2c7378e91016a 0x6543b38075039e) (w 0x98c0da820503c2 0x5740648e9f2206 0x72c0058039056a 0x267201cc07502be)))))) (q (q (q (q (q (w 0x1bd41e8819109de 0x36441f080c51ffe 0x23147398a870a76 0x13fc7ee409f8cfa) (w 0x13846c881208153 0x2ee29a846d0cfe 0x2a405d8e0502a1 0x1be438e8747046a)) (q (w 0x3cb205dc7450e86 0x3ba408883830cb6 0x170c5108c6f1ffe 0x48605a80c500ea) (w 0x7bc2ae82fd091d 0x3ffc75a8d2a824f 0x3142e19029139e 0x48408481ef016a))) (q (q (w 0xaf434d415180ea 0x54430380bb1c0a 0x4240f781271696 0x304062812102b6) (w 0xe42e189c30396 0x15a205dc07502be 0x29fa090c5391226 0x31bc0284151984a)) (q (w 0x3b22028c0c51ffe 0x1465ef80510152 0x31bc32d8f2d0221 0x2a46958fff1dd2) (w 0x2d406284ff09de 0x2dbc800415b8242 0x15942b5853516aa 0x73c090805102b6)))) (q (q (q (w 0x14603a80c9013e 0x32404f9001039d 0x14603a80510b7e 0x14c458585df1a55) (w 0x2d2c05a80c52002 0x38bc68e412180ea 0x15f40a8812082cb 0x49c0b290010b7e)) (q (w 0x314028810903de 0x1d4064809f039e 0xe400581cb0176 0x16fc095405182be) (w 0x6d40ae802502b6 0x8143b38b4b00ea 0x3a7c8818263036a 0x27c02882b502ba))) (q (q (w 0x960e5815f0072 0x20fa01ccf411079 0x20ec420805181ba 0x27e06480250016) (w 0x213205dc02100e9 0x219a090cf0b04f6 0x20da093c87b007e 0xfe4208839007e)) (q (w 0x38c435290030da5 0x4ae03a8e21107a 0x11fc29983bd2195 0x148433889250e2a) (w 0x3c2c42288371032 0x2ec41e8839096e 0x31406488410256 0x72c012809f0182))))) (q (q (q (q (w 0x176c844872e8177 0x9144d386950316 0x349c26a86571486 0x8246ed82410272) (w 0x96c71080e3144a 0x4ac03488448257 0x30406280c90176 0x72c012809f016a)) (q (w 0x38cc126881e80d3 0x4440a588411076 0x28947548533005e 0xbe417d883d1c62) (w 0x1a2c71080e3006a 0x30406280c90902 0x8dc04a81668177 0x1c1c3a6872700fe))) (q (q (w 0x101428687a10f4a 0x17434a814107d2 0x195c247831d048a 0x349c01d811109aa) (w 0x376c01780330272 0x38c05d8a250412 0x211c01f825b1c42 0x31406080b500d2)) (q (w 0x940e5800b0192 0x92a017c075013e 0x37d401a82f9018a 0x19f412d8e210b46) (w 0x3abc81485f28067 0x19f42e18fed0c06 0x2dfa01dc0750702 0xfa02ec9e90bbe)))) (q (q (q (w 0xce03a80330076 0x21ec44f8abf1041 0xec09088388077 0x30403a81cf1082) (w 0x27c01780330192 0xbe01281cb0016 0x3d32019c25312ed 0x3841c3403b871e)) (q (w 0x14fc2368fc70912 0x324286403f879e 0x176c3be87a3007e 0x2674729850f0182) (w 0x1724625403f856a 0x32f423f88430686 0x12dc03a88190a42 0x20ec03a802b039e))) (q (q (w 0xfe01f88410182 0x1a603a85c30be9 0x1fe2908cbd1085 0x7f441480791b99) (w 0x20ec25b849100fe 0x1a40e788410182 0xc5c01f85c3015e 0x17da01fc2b500ea)) (q (w 0x19f442191271f2e 0xad44ce8e5307d2 0xad44ce84eb197a 0x20ec03a802b107a) (w 0x76c42640699082 0x63a03cc837108a 0x21344238e2105da 0x1a44208079108a))))))) (q (q (q (q (q (q (w 0x72c012802f007e 0x98c75b40698016 0x14fc7e388ed0212 0xe04060824f1f2e) (w 0xad44ce8e5307d2 0x1e642080750056 0x14844268d4504c9 0x211c40c847d096e)) (q (w 0x73c060883b00ff 0x1e442080750056 0xbc012803f00d2 0x20ea017c00b0396) (w 0x324017800b00a2 0x2132005c0251082 0x2c3fe40258026 0x261409783d88017))) (q (q (w 0x1b6457f852705a6 0x338457087b2805f 0x216201fc4b71bf2 0x1e6002806988ce) (w 0x26540c040959036 0x247c14588b71316 0x27e0d783a100f6 0x49444885cd1165)) (q (w 0x27c05ac00b00ea 0x13a47c5409f8016 0x1d404f88c1116a 0x262c0138ce0813f) (w 0x24441458841116e 0xe8403d891f0906 0x2d600581af016a 0x229c7c58a2713c9)))) (q (q (q (w 0x1d404f80b51182 0x1edc1cc409f8016 0x22dc4bc898b01e6 0x246c092841d1082) (w 0x211405ac00b1602 0x247c459409f813e 0x18bc0058af115ee 0x71a05dc0750b92)) (q (w 0x19c403d801319f2 0x246c092841d1122 0x2c03a81af1602 0x6e42288c828183) (w 0x345407b807b219e 0x2ec06088c1116a 0x27c31785cf1222 0x210204fc00b00ea))) (q (q (w 0x2c03d883f0e42 0x13a44308bf88177 0x22dc461838f14d6 0xe8403d89110176) (w 0x211403a8aef0016 0x2c018883e8177 0x1d402d800a8183 0x34fc87085ee80b7)) (q (w 0x20e2062c2530dca 0xc08080c511de 0x2134064c00b00ea 0x402c03a800300b6) (w 0xa3c0b1405b80ea 0x21c19b81d905da 0x33c4138f6d0596 0x220412986710102))))) (q (q (q (q (w 0xd408088ef0a2a 0x4f4461886d0cfa 0x2ec060800b00b6 0x16e04f8075107e) (w 0xf64356845519d5 0x433c0b68f050c02 0x67406c88310b6a 0xbd44dd8ccd019e)) (q (w 0x222c0968877115a 0x40433880c50cd6 0x12bc03a8003207e 0x18047bb40878016) (w 0xdc0ce893b0b6a 0x30617a80291376 0x5ec43989c1110e 0x1d4001800b010e))) (q (q (w 0x20fc02d835f010f 0x16e42280bb013e 0x22cc05dc07b02b1 0x18bc0058af11ea2) (w 0x6ca070c0750b92 0x4024001900511de 0x173c00580310c5e 0x3ac80a40f380ea)) (q (w 0x21ec0f4817914f2 0x19c444780f3017e 0xc01890051126 0x18bc04f80e1107e) (w 0x1d402d85cf1222 0x25d202dc8450016 0x1b9410385ef0336 0x1ec390409f84a6)))) (q (q (q (w 0x494477883681c3 0xbc40e40f38016 0x21dc43480cf0202 0x4460058125095e) (w 0xdc00581070195 0xa9481740cb85ea 0x32e2090c12f1ace 0x22b441885f902da)) (q (w 0x32c090889d11a2 0xdcc1ca90cf07b2 0x444666818501b2 0x38425780f3152a) (w 0x32e06680750016 0x1b9406281d70bdd 0x1d4001809104a6 0x20e4048c00b024a))) (q (q (w 0x24444540c58d16 0x4040178a928223 0x2a540db81111382 0x32c062800b095e) (w 0xbe422883f108e 0x3162cf84071ba5 0x2582017c02f1081 0x49400540cb856a)) (q (w 0x20fc4228101906e 0x16c025883a8223 0x211406580bb0222 0xbe41f800b005e) (w 0x20e2025cd4d1031 0x20fc005802f1382 0xbe420883f019a 0x16e44380c910c9)))))) (q (q (q (q (q (w 0x3cc02d8091108d 0xbc05a80870d16 0xc422884d107e 0x402017c075107e) (w 0xe03a80030182 0x206402dc0eb0015 0x20fc0018838810f 0x20fc4e0802f0c5e)) (q (w 0x20fc06688450016 0x215c00540039082 0x2601f8009106e 0x21bc433813f0081) (w 0x2489382ed149a 0x1d40018841056a 0x20f4423866d1096 0x1d400188410056))) (q (q (w 0x42bc0228d2e8013 0x1bc08f81c512d6 0x25e4149898b1116 0x210425d866d035e) (w 0x27c432402f8016 0x2c34f8841005e 0x21cc1498886805f 0xbe0058841005e)) (q (w 0xfe4bc8e6b131d 0x22a467a83cb035e 0x120433b8009005e 0xc00588410056) (w 0x23bc425400980ea 0x1e5441c402f8cda 0x2bbc03a40418016 0x214c2438e3c80df)))) (q (q (q (w 0x446e8868d090a 0x96c39d87330f96 0x1d401a867d0a2a 0x18409b8b4a8023) (w 0x21ec00882ad1bfe 0x210401581071106 0x1d400480030016 0x18604f800a8023)) (q (w 0x222c020806f0021 0x1a7c420802f00c2 0x20f4423866d0012 0x1d400188410056) (w 0x466f280748013 0xbe33680cb1095 0x10600582931071 0x1ec136406f906e))) (q (q (w 0x210441c802102f2 0x1d401780030016 0x2104015883d0012 0x2132004c0750006) (w 0x2132017c00b061a 0x18c1c683d9191e 0x73c25d807b15ba 0x24603a800b0056)) (q (w 0x213430c83f72061 0x73c33684810122 0xc420802b0012 0x212a048c84700ea) (w 0x24400888430442 0x240e784bb0cda 0xc42080750056 0x1b4410e40118016))))) (q (q (q (q (w 0x73c008806e8123 0x210400480750056 0x184446409f8006 0x1b3420f883880c3) (w 0x1d401581cf00c2 0x2d60bc827a80c3 0x1d455e8db52036 0x4140a240bb8016)) (q (w 0x20cc2908ed718ce 0x22342488179057e 0x120446988dd00a6 0x73c05d82730976) (w 0x2c42080750056 0x210405a883880a7 0x2d240a440b58016 0x1146b285212106))) (q (q (w 0x222c24882a5057e 0x30600584bb1106 0x1b440bc80890bdd 0x210c248884a8113) (w 0x211c0608089054a 0x18405d8053016a 0x19b425d8011013e 0x21040158009039e)) (q (w 0x2603a80030016 0x4603a802110e5 0x22030c1190015 0x324c03a40098ce2) (w 0xac004883c8113 0xe03a80031082 0x12ec03187b904bd 0xe00188448013)))) (q (q (q (w 0x46a04fc91f106d 0x3a5441b80f706b2 0x2d6005883f0952 0xc5d2802f106d) (w 0x6a017c0b50b32 0x2c08390c70432 0x19b4425801b8006 0x15401784730b32)) (q (w 0x16cc13740b580ea 0x127205dc00b020e 0x1ab42998daf0952 0x2ec1538155041a) (w 0x55c014899f006e 0xc005890501b2 0x1a7c12d84730b32 0xa605a802f05ea))) (q (q (w 0x16a017c5c90921 0x1f205ac83f0952 0x8642e78049016e 0x1d4001800b020e) (w 0x96c07380ba8093 0x2c0838e2c80fb 0x30612d826f002e 0x385417f84ff1695)) (q (w 0x241451282090182 0x5c05b876500fa 0x96c005810704de 0xb5205bc0030432) (w 0x1d400180490b9e 0x32601488388093 0x32e12987c70681 0x32c42380491075)))))))) (q (q (q (q (q (w 0xa9400182191266 0x11cc01480ed016e 0x2c0648a950b32 0x3d1406c89368197) (w 0x9b2066c25b0016 0xaf406640eb82d6 0x11cc0018219016e 0x212c005807b097e)) (q (w 0x1664076866d0196 0x5bc43c40b78052 0x20dc6e3884c8197 0x2a205bc0b70192) (w 0x16472f83af0b3e 0x41c6eb81610876 0x1d0c39287450016 0x14ec81a8035150e))) (q (q (w 0x24646d040198032 0x1dc60380d90032 0x3040c88ea9126a 0x8645438035103e) (w 0x19b4239800b1116 0x14ec81a825b1f6e 0x94c37340198006 0xbb415283370676)) (q (w 0x86447680c11266 0x14ec34f85590cee 0x212c02cc00b00ea 0x2dc01484730032) (w 0x6633685990006 0x2dc29d892510c9 0xa400c85990006 0x1de00c88368053)))) (q (q (q (w 0x1dc4bc8e6b0f4d 0x1de014800b04a6 0x14ec03b89250021 0x642cc8003016e) (w 0x1ec38a88368023 0x2c00c80110ce2 0x5ac02d40118052 0x206405a800a8033)) (q (w 0x2c06480111266 0x19f42cc80031332 0x21ea008ca95016e 0xa6658887d04ee) (w 0x119c66b89d70655 0x22bc08a888d113e 0x9cc00985590052 0xc41f868b00ea))) (q (q (w 0x202014c0110b32 0xbd47c080370d6e 0xa442586af1586 0x166400185590026) (w 0x2232014c0750022 0x96c00988af028e 0x1394750403780ea 0x21f443f846709ba)) (q (w 0x1d401b867d11de 0x1466b8abc806f 0x4c457888d117a 0x3446e7405b80ea) (w 0x119c50c80bd1a8e 0x23bc08b887d10fe 0xdc317805b0cfa 0x3e0424a88a0806f))))) (q (q (q (q (w 0x212c3578ac305ea 0x41c01483a1006e 0x4c2cc80030016 0x194014c0750022) (w 0x61441c403780ea 0x44014803d071e 0xdc03a85990006 0x4401280748053)) (q (w 0x40d40fc89b6804b 0xc29d8d4100b2 0x19f428a80350d16 0x13ec06880e8806f) (w 0x14ec02c8d1701ce 0x145401a868b0052 0x942cc80030cfa 0x16e008805f107e))) (q (q (w 0x6ac1298c0b1711 0x2fe401381c50392 0xe3c4aa8bfd0dc2 0xf4259803100f6) (w 0xc005802900b6 0x1d400880130b32 0xa64ed8868804f 0x44013892510ca)) (q (w 0x212c2cc80030a76 0x44329883f004a 0x263c30d8e24804b 0x6bc802891b1602) (w 0x16e4c780d28063 0x140d7803100f6 0x4c45788bd10f2 0x9401380750022)))) (w 0x318016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6845890613),(2,66527433515093),(3,69521130793681957050974341),(4,77078319244936979051782297),(5,1245237),(7,453132301362529157024077037655),(8,15503892533),(9,17114497145),(10,11419241675325976303854778552950547654230151831605),(12,7969961819875820380213),(13,37782695390607549890224181),(14,100609676443681),(15,2040039),(16,7379269653164534194229),(17,12953264180),(18,127007955877941),(19,15502598197),(20,524941587467829700191001690165),(21,123703179010133),(23,65289853135181857162043452),(24,127007955337269),(25,1085498367181193409),(26,572025875844210733),(27,477883243171120028253944209461),(28,64077680544471423838961708),(29,348489191406215194288664141688206322639024),(30,7933054824775393484853),(31,8892371081157080826009),(32,1013427026428166197),(33,140203169316985),(34,864776898751209525),(35,2662677),(36,2535581005736155810919908198768693),(37,8412417928980803231797),(38,1035937327917334664),(39,126458199507046),(40,123708547711060),(41,5152326319459802000148388450328629),(42,8456708182),(44,5111645103363391999300720319193141),(45,9371986427073529168008),(46,4612235514763444789325),(47,14363033724),(48,118757994446901),(49,8892303538159263228057),(50,14429438073),(51,1035945025706336361),(52,38388006931717495716503637),(53,76473450434696949580144785),(54,2555860939762476932879918140325961),(55,1013427018442129461),(56,118209782145048),(57,72846082639502609317249158),(58,983093),(60,38388007003775089754431573),(62,26297235899868785523523607),(63,8301994210399303368732),(65,68916667879370495026470966),(66,168796837484138685836220244420275793731630),(67,7969961819876020887580),(68,123709285916725),(69,9482639881464035418294),(70,1153027619761135761),(71,38388006846128209458012184),(72,631425591254523732391663943833),(73,1967616586453945731687391428812817),(74,4686017986908295716949),(75,6815166954715680715542520490688577),(76,9335137992517187461333),(77,9298194957618987671645),(78,68725986828317),(79,1040449724912705590),(80,68916741670809153175355452),(81,9298113859840010592280),(84,1837537373954220110),(85,4612194978517702336585),(86,1270064574820999191),(87,544997684231725141),(88,102814874517651),(89,38386088290163452388024345),(93,25389656059914327735590918),(95,1139520663330553920),(96,28412966872747968806952988),(98,38388007003773989236056132),(101,345768760504172564360223507140332315721782),(107,10773348931998155448364),(109,34088551653395),(110,123709488177236),(112,8892371098751414640793),(114,309516142871262407264416669720),(117,7859218305038779883656),(119,1148524020133732499),(122,1153045212618539165),(125,314474552710770679474372911148),(126,314474552710770679473701822508),(127,20771459319056864424091821200294379544),(129,76776124467325591144497224),(133,2535556246331276141899368433623062),(134,141574580478037280436151297228681058500659),(135,11419130166154468798140178804172564770987213783046),(137,76775202215699644704063548),(142,1013428673951506568),(144,76473450434691447927611447),(145,117659959001142),(147,68009456595949507293216822),(148,37782769222615993248432188),(153,1015895),(154,38388006895679900590964765),(159,572025878931218477),(161,2576175535806965510702183295131681),(166,373889023844109959390608637956),(169,954831297166606400),(178,68725651185709),(180,10470228053),(184,123709488111736),(187,123709554892945),(190,79169199546393),(191,32946918316158942297104390),(196,118210252169369),(198,11611185204),(200,1783494176009527342),(201,11074052148),(203,125905893654661),(204,118209782341785),(207,1298227737636726419469286296985607),(210,20771215915286340538450540156099461144),(214,1148524020133732487),(216,7121298999746992775321),(222,633902376145346312359803166742),(223,5132014198392018537763210515841225),(224,15100510272),(225,53198861120723673651134532),(233,7933000739798423183413),(234,7896161326732369788982),(242,16710631448),(245,68727664771117),(246,1026875694917255192),(249,698236568946338024480699547666),(261,30239925592079),(264,61026586763311),(268,4612122915423690072093),(269,76775940166527386445865045),(271,1144046262251274438),(272,534854476883373740126638710837),(273,117110202990646),(274,309510399661912958936715329560),(277,277320633504121257557170995209),(287,16174760113),(289,8892344059559652221088),(298,2576175538527269997298527565873198),(300,4685981957011966451797),(303,77078319244936979655860425),(308,4685981960860726730799),(312,12617809972),(314,2089303612808252278287980057387012),(317,9408852904619508506784),(321,1117016410968490048),(329,1013427027100229785),(331,1026930674324136021),(332,38387195238940656766492694),(340,387356301359243317),(352,118210990366873),(355,14228095063),(356,563009333559205917),(358,16979255381),(359,103916399468596),(360,139100905914420),(362,508963939007668229),(363,106115556941876),(364,12952436760),(369,572010484829167648),(370,139100905775156),(371,17281992426353354555857764344249524294),(373,9298010295745312423989),(385,314474553005990655443782287404),(403,139103522553943),(414,4612140932572455116853),(420,2576175541247685173355517024067628),(438,15089819488501457166344),(440,7121267437711665987636),(448,572025879065714767),(485,9150598488138068787264),(488,224306412503116),(496,563017030140936269),(507,9408974517204422500559),(513,36573732668494825799581704),(518,454899300049502253),(520,314474552304838721562902642716),(521,55313042265361691200700503),(523,255041340054112651657076809753),(547,1013428127551529143),(555,139103255052384),(561,1842040971433844782),(578,4686036001855420047430),(589,8191327264454791602311),(598,7821982504282990583861),(604,139104932864213),(610,436900846740611104),(614,33854018585813373099032620),(630,463918595274096659),(661,7896161332229927927872),(674,4612231009513341788189),(712,4612154448320548741165),(720,314474553042870632792386609225),(727,572025876515315741),(731,76775645023129110087983270),(754,4685941425715099918383),(757,4686036006805437251688),(764,4464566976134219612168),(766,72543961761470703555387444),(782,2535581006341135234067634657280044),(803,563017030879059997),(835,1015860),(839,38388006963242141405921340),(849,140200484135007),(852,2576175536109455283082613892792364),(855,1139528367697559616),(856,4612194980716322824244),(874,495452590638293065),(875,2398355982997856133142),(890,218254266122244),(898,4686035998007800537120),(903,2028456387321843234921523731202072),(907,1157557610485874752),(910,3318043),(911,3350811),(918,3252517),(922,3252519),(923,2089303610390326816050881071562756),(930,224854020571180),(938,216060075294796),(948,314474552378742799696000426038),(949,436900845800923153),(960,222657145061452),(966,4686036000755103006775),(967,468430990793498671),(969,3318097),(970,1085491218744877209),(971,802216581217963555740656402436),(992,58337423097466038848299161),(999,88859885128365020432351286),(1033,869298644213620893),(1037,8322211925),(1066,562985691106377760),(1068,38388006931717495716503634),(1073,55313042188794999574552649),(1101,3542202753600629358668),(1116,968380035039068307),(1138,463922444504809545),(1141,12617556020),(1142,69827377741886),(1143,4686036000755102965813),(1146,38387195238944507204976679),(1149,14905541237433698803765),(1152,170161290143531123540902925155333061099524),(1154,34088551882774),(1155,9298113876332685008950),(1157,7969682573058013659200),(1161,468430991934496847),(1162,314474553042879639991171342361),(1168,69827377872990),(1170,1040432127760121943),(1172,69827377872958),(1174,224855832338438),(1177,106113677860892),(1178,88521223381056),(1183,436899746289295377),(1186,3320765255823988736044),(1187,12282151047),(1188,1153054008711561404),(1206,4685909891720541552693),(1213,30830781623002576042795014),(1216,88520954478620),(1223,132504104517768),(1228,563017030140600349),(1230,69827377725500),(1235,32989040255012),(1239,571992890495336480),(1240,468430989786751023),(1244,69827377856604),(1247,2039860),(1248,123709488111769),(1249,4169432591650964299855),(1250,8855464076159572877366),(1255,4058752127208035762198),(1257,563017031214440493),(1263,1135023664799686749),(1265,1013398437112283152),(1267,8412616117598292582454),(1270,9150233644883486449689),(1273,4169432588350818664516),(1280,103915527053364),(1287,572008833883758630),(1294,572025879736918108),(1299,123708548292761),(1300,4686036001857030864941),(1306,76773873955536453938364563),(1307,84122438541446),(1310,33854018585804027250196524),(1322,125352715100269),(1324,1144000075715485749),(1327,563003286043729937),(1339,495453140528439334),(1341,9445746381770133455005),(1346,38387490413869084560539692),(1347,572025878663061551),(1349,572019281996062758),(1354,1745020),(1357,118210990178457),(1358,563017031214735420),(1359,314474552378742799696000426028),(1364,468430991934283783),(1365,463922444504735766),(1369,8855473099851636269140),(1370,1035945576267300947),(1373,563017027993190445),(1383,8855464076159304409142),(1387,140200014872726),(1389,463926292795432998),(1396,38085295888482371839295534),(1399,125357748330601),(1400,1026930674324349033),(1403,1080990369707925609),(1416,4686035998007196393489),(1420,1837530776884428881),(1423,118210990121110),(1427,572010485097603104),(1431,37478951172067865758367772),(1433,572019281996062790),(1434,69822679752751),(1439,572025879736918076),(1440,19345063877848428137775132),(1450,33853243727977340482420752),(1451,1040453574210543817),(1460,4612122914325856264217),(1462,68725651284027),(1464,468430992672219143),(1473,69825297129531),(1478,9298194951023394496617),(1480,572024229395554336),(1482,572025876515348512),(1491,572024229395554366),(1497,1153054009718079597),(1508,10268852361),(1514,9371959417022582866041),(1515,1824027674583752780),(1516,1783495277937418316),(1518,563003286044188704),(1520,563003286043754525),(1530,68726725288027),(1546,4612154448320548937801),(1550,68726255427661),(1551,463906499438460975),(1561,563017030878896181),(1565,563003286043729945),(1571,572025879736934494),(1572,4686036006804967432240),(1575,69521536635570077278847113),(1582,69521167687169556727668870),(1589,453124442385452955703035224137),(1596,37783396429939893804277812),(1597,508966138433806372),(1598,563003285842878496),(1603,77380144799411771899830473),(1609,123709286195287),(1612,4686036006804967399511),(1616,562985691710398496),(1620,309514329667076999896604573728),(1624,4686035998007800373303),(1627,38388006891177951707627582),(1629,572025879736934462),(1631,118207836004499),(1636,972891882211819673),(1637,571992890495352854),(1638,571992890495377430),(1643,8449171789044414685237),(1647,68914084943339173848817693),(1654,972888031169290390),(1658,7896161326732369723446),(1659,255035295166724126634533765124),(1662,4686036006805437218917),(1665,423386199433338905),(1674,1080990367828877417),(1677,572025878662783005),(1688,14429905031),(1689,562985691710201881),(1695,9445746381771072995481),(1696,572025879535558743),(1697,1876020),(1699,391858251249393671),(1703,96768634192005),(1709,9445602264932789985425),(1722,1837521980522930254),(1723,255033179546553311831286497284),(1728,33539064520742),(1734,88520953921552),(1735,572025878663061566),(1738,19647332212725034982252566),(1745,972895727750684819),(1746,1013427027099984008),(1749,563003284634443793),(1751,139652338819167),(1762,1148541615004565708),(1768,38386900045993434027507756),(1777,2140065532221906542598),(1791,571990141984759834),(1792,29017651170518961356374044),(1795,4686022496006420889679),(1802,1783478785128718412),(1807,990909029500002437),(1819,51682885427219),(1821,7969961814378463568008),(1826,1842007985816510510),(1833,69827377856572),(1836,4686036006804967137335),(1838,4058752127208505663561),(1840,4685981954812607651913),(1844,2535581002712844998079120905904132),(1845,100615582834825),(1849,572024229798355023),(1853,563005484866117705),(1854,572013783632502857),(1861,68726725271643),(1873,35738289020960),(1883,1819524072808636460),(1893,1787976884513071108),(1896,7969898772232433369169),(1900,1819489987813892140),(1914,68725584339004),(1917,563017030409134125),(1925,106113677393948),(1926,572024230267854903),(1938,106115154411670),(1951,1035875748755873814),(1952,37782363340203724858834988),(1954,38083524775852071021019158),(1964,257522661221307970811783741456),(1967,51131653275677),(1968,563003834994483255),(1969,314473646016437503046470606892),(1973,38386715538020300755558444),(1975,680100174420918345),(1979,69826370822199),(1987,9371981942711529709673),(1989,1035953272043544681),(1996,2072628),(1997,824241199543451680),(2001,125905893957768),(2017,8522967772538641850423),(2021,207992062516618659903748325382),(2040,972878135094739076),(2041,1744948),(2048,1744996),(2055,8486529200182671515712),(2056,109959283810407),(2059,9371981927318366920809),(2063,2398351474450225111046),(2074,69825297080375),(2076,563017030140862524),(2094,136905372737751),(2098,9298194966416557285481),(2102,65289853135170859092639781),(2112,136904298799297),(2117,222656809082886),(2126,67625804152854),(2134,563003284903239712),(2139,8486403093895547002934),(2143,59927746158624),(2144,328793011515498503),(2147,562985691240636452),(2156,563003285440143392),(2158,1135030266232430748),(2166,38385719337267581029810204),(2173,1148550409083920537),(2176,2619698896935045136423),(2183,118209782268051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711946 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x241c73085810b41 0x2494434808310ce 0xc429d8075004e 0x4442585990006) (w 0x8401f88a880ef 0x4403a8869035e 0xc40058025004e 0x8416680768043)) (q (w 0x4c0d7805a8043 0x2c03d80750022 0xfc4b68868807f 0x442cc80030042) (w 0x20fc0188025004e 0x8404f803c8043 0x16640018011004e 0x2212008c00b00ea))) (q (q (w 0x86008801b8036 0x1d143c080a90679 0xbbc76c85390a6a 0x103415a82250182) (w 0x2c0838c1f034a 0x8441c821904b6 0x77406b402188e6 0x1cb472289a7064a)) (q (w 0x10bc0368e1507a2 0x96c60f84390abe 0x212012c5350a72 0x24fc1f182e70afa) (w 0x14e40128f59075a 0x96c60f800b020e 0x10bc574402586f6 0x11b47ac89130872)))) (q (q (q (w 0x944728e5d0ed6 0x13c445889d183e 0x2c0838021171a 0x19b412d84730022) (w 0x1e3c109402580ea 0x68410589b10422 0x3d7c387402784b6 0x33dc0178e6904ea)) (q (w 0x171c0728aa901fe 0x307c239800b020e 0x431c00b82b504b6 0xc41c883b00ea) (w 0x19b4425800b0976 0x2352012c0251082 0x864024882b21f6 0x2c46b88d9112e))) (q (q (w 0x3f2a017c3170022 0x2c083807d09da 0xc603a85c71552 0xb5440c90fb108d) (w 0x96c0058f451d96 0x21340c88219062e 0xdec01380e50062 0xbc00581070b8e)) (q (w 0x1d410c84730cda 0x94336884b1076 0x61c3388894804f 0x29400b8d7701ca) (w 0xbac5e489a7051e 0xcec6d28247054a 0x241417680f51a7e 0x18406c866d020e))))) (q (q (q (q (w 0xbe00581790976 0x1d468a8091202d 0x6f2018c0110016 0x238c44e890505da) (w 0x3640458031005e 0x21040bc84bb00c2 0x19b401280270006 0x9641f82730016)) (q (w 0x6e008801b11ad 0x19c425f80a100fd 0x2db40a640278016 0x52c09d8ced02ca) (w 0x1cda017c0b90016 0xbc1928ca103ba 0x269c00b80270172 0xad400584bf04b6))) (q (q (w 0x11cc336801b1072 0x18c1fb8dc4802f 0x5c7c38af704be 0x12fc00880211082) (w 0x19b400580250ce2 0x5e336884b00ea 0x14a010c2191031 0x21040bc879504f6)) (q (w 0xc5c00580250ce2 0x844254027802e 0x19b400b80eb004e 0x20fc005802500f6) (w 0x47c7358060802f 0x41b40e140218016 0x2112012c26f0306 0x2a7403640278022)))) (q (q (q (w 0xbe1bd8aab213a 0x2dc405d825d1bc5 0x2b6c60a820d005e 0x20ec2be85910daa) (w 0xbe04e82b508e6 0xb43cb804701a9 0x592000c0a70002 0x408780bb021a)) (q (w 0x41c1bd810b0252 0xbc41d80018016 0x404404e82b508e6 0x5c41c802700ea) (w 0xa1432f8f6e805b 0xc8411382ed004a 0x20dc010814b10aa 0x12ec15a8adb033a))) (q (q (w 0x20ec800837b0016 0x9c016884100ce 0x5c03a80111072 0x20da012c66d1096) (w 0x387c7f8402d802e 0x2c25f8ca909d6 0x10b46c6402f856a 0x31f401785390ad2)) (q (w 0x840a5807b013a 0x20b2017c00b097e 0x278c41982330012 0x244264031944e) (w 0x211c1108cde807f 0x19b41928031007e 0x840a582b50ce2 0xbc42084bf02ee)))))) (q (q (q (q (q (w 0x2c01680251072 0x3e1c0048af68063 0xb401788410062 0x19c403a866d0022) (w 0x2a5441c800b004a 0x20ac6d587f08013 0x7d40e44025912e 0x3bc5e482531e4a)) (q (w 0x1b3c00583091292 0x3640de883a8063 0x1b3c6ad80250062 0x2c008830921f6) (w 0xa4c420884d04a6 0x960058009005a 0xdec55586a3139d 0x9c18480d91076))) (q (q (w 0x2b5c1238d4e8063 0x3bc5e4800d0062 0x20ca018c00b035a 0x52c16482a50196) (w 0x5485685db0252 0x2ac21c89c313e6 0x236444f88dd06f6 0x4433b80250062)) (q (w 0x2104336801708e6 0x2c004802d0526 0x65c006401580ea 0x94c0d680ef1792) (w 0x547c58d15202e 0x240088075005a 0x56336884b0016 0x43742b5839f1da1)))) (q (q (q (w 0x341b18e1f09d6 0x3ac00881ad01de 0x52c149884100f6 0x9600584bf0042) (w 0x36bc4198a5f0ff1 0x840ba866d004a 0x20dc1498841097e 0x5c00a807b01d6)) (q (w 0x19b4425800b0012 0xd41a44009907e 0x3504442886510f6 0x39f44a2401580ea) (w 0x219c00083810bc2 0x9c6198b83216e 0xf8400a8cb1056a 0x4429d8999150e))) (q (q (w 0x2433e807508e6 0x5e07280fc8003 0x2c083886510f6 0x14fc09d8e00804b) (w 0x23b419083e90a82 0xbd415a8e53133a 0xc0128473005b 0x3ec0a190be8063)) (q (w 0xad401888671ca6 0x240008003004a 0x1d52000c66d1096 0x12143e787331cfa) (w 0x219c490837b0c1a 0x14ec02c8871216e 0x20ea018c01100ea 0x1bc0058107002e))))) (q (q (q (q (w 0x11cc01880031082 0x418b866d0012 0x7ca000c66d1096 0x39cc1818a9f0e3a) (w 0x38dc060903511f6 0x1aac6a0801b006a 0x267200bc53b0cfa 0xad45c1813f0606)) (q (w 0x5c43888650446 0x14ec4cc8d4107c2 0x19f433684730022 0x11cc01688388037) (w 0x6e41b80090036 0x211a016c059106d 0xb442087950096 0x24239801b01d6))) (q (q (w 0x403d86710cda 0x6336884b0016 0x1d400dcc6b1075 0x1f8c11780fa805b) (w 0x5dc02083251076 0x840b680450296 0xb4420800b0976 0xb60008009004e)) (q (w 0x14ec5f08935103d 0x12fc010814b005e 0x104420402f8016 0x40168009005e) (w 0x13dc6e88f62807f 0x8a411782f10bbe 0xc941908e53133a 0x20643f188430cfa)))) (q (q (q (w 0x289c0bb8045007e 0x52c01780031082 0xb425f86710042 0x8600580010012) (w 0xb60d888130509 0x6e03a801b004d 0x12fc03d80071fe1 0x8414988410036)) (q (w 0x2c00080090022 0x641f866d1096 0xa2003c21b115d 0x1f2004c0151962) (w 0xac66685af056a 0xc4208cf5004a 0x19dc02180070012 0x2603a80110002))) (q (q (w 0x42dc3178859006d 0xc423380051a2a 0x1a2c00880750a76 0xd407e888e802b) (w 0xc4208cf50056 0x1c0998009002a 0x4400080430cee 0x10c426400980ea)) (q (w 0x5603a80110002 0x6e43888ef1109 0x6c04a801710d1 0x4429d899907c2) (w 0x19f434580750002 0x324c4204017802a 0x1d400080170037 0x8647a8a0e802f))))))) (q (q (q (q (q (q (w 0x115a012c2f50a76 0x48c35780250112 0x4400b884b009e 0x26e200bc0150002) (w 0x9646a3847b02fe 0xdc4538ab50136 0xe84000801110e2 0x1a2c00b80150012)) (q (w 0x1a2c03c80588013 0x752012c53b00ea 0x24012886900d2 0x5c00080750a76) (w 0x403a801b002a 0x2962004c00100be 0x94c0d48fa30f82 0x237466b888d131e))) (q (q (w 0x2bc420807b1f0e 0x236400380051036 0x10c33b88af17aa 0x2403a80110002) (w 0x25b445340078016 0x21f4034852a802b 0x54256853b00ea 0x2413980010022)) (q (w 0x1d400d80070cfa 0x171c43140178002 0x400b805e804b 0x4400a8002802f) (w 0x1c00482730002 0x3c01688228007 0x46c782ed1a36 0x14ec209884704a6)))) (q (q (q (w 0x1c03a800b0012 0x14ec03c80170006 0x6c001800700ea 0x40a001c00100ea) (w 0x54c29d8413004a 0xc425804f1036 0x240038017062e 0x1d400880010086)) (q (w 0x1d40328001907e 0x41c04788368007 0x120400188390016 0x20f2001ca950002) (w 0x417a84810552 0x120402a88370006 0xe41c80750002 0x2c2598933010d))) (q (q (w 0x33c41e40078002 0x74c42580070cda 0x2603a80030002 0x206400080190015) (w 0x346c003803d0952 0x24005800100ea 0x1d400080650006 0x2c4e08840800f)) (q (w 0x12bc42040098002 0xc0038008801f 0x400582c10007 0xf44a38c5c800f) (w 0xc07b80750022 0xc4a004c0010016 0x443c05882890352 0x3dc0088c4e802b))))) (q (q (q (q (w 0x46000800b0006 0x3dc71d814b1f35 0x5e000800b0006 0x6600380091081) (w 0x242c4c082b3002d 0x3dc00c80111c76 0x24000800b0006 0x1c004800f000e)) (q (w 0x2a12000c0010016 0x3fca001c6d51cfa 0x46a140078002 0x2e0a780b28013) (w 0xb62007c001137d 0xa6448a40118002 0x1c41e401781c6 0x15c30182388033))) (q (q (w 0x1bd43a7836d034e 0x2f645eb8d750e6a 0x40d47bb8d811722 0x13ec27c8b2f052a) (w 0x8e200dc00103be 0x24b48458b190e9e 0x37c00d856b0126 0x36c0618b3503be)) (q (w 0x26bc59386d70642 0x9c200dc15d05ea 0x47cc40258002 0xa600082ce804f) (w 0x2802016c00105c9 0x4168402f8002 0xd60008b2e8063 0x2d0201bc00118f1)))) (q (q (q (w 0x4876403d8002 0x1060008410807f 0xdc2021c0010bf9 0x409a40458002) (w 0x12600082d6808f 0x67a025c0010d61 0x4011404f8002 0x14e00086868047)) (q (w 0x7202ac0010325 0x40c6401d8002 0x16600088ea80af 0x1332000c00103d9) (w 0x23b449482ab0572 0x134c355405b8d1e 0x3c2c2bd405f8d06 0x102030c4eb0a12))) (q (q (w 0x116c37280610186 0x7c1e540638956 0x226c12a4065910a 0x332a033c50509e6) (w 0xaac6ff871f015a 0x1a64a283d104c2 0x407a036c0bf1139 0x2cd40ef8d9501be)) (q (w 0x1be17a89af0642 0x2a6a03ac0590019 0x2e9c41d8b111b1a 0x212c33e809d006e) (w 0xbd442187fd004e 0x1de00c88370012 0x1e673d8c1d196d 0x20da03bc0771081)))))) (q (q (q (q (q (w 0x16944bd401b8036 0x17e42018d811eee 0x430459a822b006a 0x36c4d783211d46) (w 0x2e1a5800b05ea 0x6403b801b1081 0x1bd200dc8391092 0x7ac01f8bd9009e)) (q (w 0x30c33e899d183a 0xfc06d4035818e 0x19f44ce81eb006a 0xbc03a40358186) (w 0x3dc0c48199146a 0xbe698869f0ffa 0x94150805703b1 0x13e02c800d197e))) (q (q (w 0xc442589df0225 0x664160804f054a 0x34c401787fd0312 0xbe00484730d3e) (w 0xc600e8bdd00a5 0x2c4450e803716a9 0x210c27d8b6921b2 0x2c9c018853d00a6)) (q (w 0x640178009003a 0x212a00dc8410036 0x6c41c402f806e 0x3200dc83f1092) (w 0x22e4006403180aa 0x13e698805700aa 0x23b202bc0110035 0x40e401a81eb007e)))) (q (q (q (w 0x4c4029867d09f6 0x8c18b81691086 0x6402b801b0012 0x20dc0278024806b) (w 0x11441b403f8092 0x210c50e884a809f 0xfc4ef804f0012 0xbc421403f88e6)) (q (w 0xd4013803f0012 0x20fc420801b0032 0x24421401b9092 0x6e007801a805f) (w 0x220c1938cb11095 0xbd401040358012 0x6c29d84810d5e 0x6a010c84b0cda))) (q (q (w 0xc0c020403f9962 0x24842f282f91452 0x222480788ed008e 0x15f42cc801b0a76) (w 0xd4010803f0012 0x3f0c45340218036 0x1c00d84810d5e 0x6c40d884b0042)) (q (w 0x6c65888388043 0x1e4c04b40218042 0xf8475b83030006 0x2484178860d1452) (w 0x14ec2df857d11da 0x1c45240038cfa 0xc437801d0e0a 0x249443740038012))))) (q (q (q (q (w 0xfe004853b1196 0x249429d84c5114d 0x1c41b853b003a 0x1c29540038006) (w 0x2444184810b7e 0x11c4928884808f 0xe29d800310ca 0x7400382e31155)) (q (w 0x14c001888910ea 0xe00780210036 0x13a010c1330035 0xa5c45240478742) (w 0x2494453404f8012 0x31ac29d804f006e 0x12040238083008a 0x4400b88490012))) (q (q (w 0xc00d80070042 0xf843b44003801e 0x17247038b3f17ea 0x462ea867d0a76) (w 0xd200bccb110f9 0xfa00bc01704b2 0x2446788a5015e 0x24844928ab2806b)) (q (w 0x12042e4800503aa 0x2f7201bc62f0a76 0x22244558875003a 0x5c29d8035006e) (w 0xc00d8021000e 0x28c50e4017801e 0x1a2c01183170002 0x340c45240018012)))) (q (q (q (w 0x96441e40358012 0x1201ac53b006a 0x233c452886f0086 0x2344f640058012) (w 0x22ac43a882f17ba 0xd400280111876 0x18bc29d869f0dce 0x1c01080010d16)) (q (w 0x600d8003002e 0x160048c991195 0x14ec12c8c47114d 0x84000801f000a) (w 0x210400d8003000e 0xe09083d88003 0x12ac22d81bf190d 0x1600480990db2))) (q (q (w 0xc2008c14f00dd 0x2c7c1c8804d01e2 0x12bc22d8cc900f6 0xc8c0848280802f) (w 0x3c3417a8b35041a 0x16fc02e401b8cfa 0x126c6d18a368043 0xc6257816d023a)) (q (w 0x20ea00bc0e1002d 0xc441e88190a8a 0x401788ed0a66 0x4139801705ea) (w 0x20ec1768078802f 0x1c441e82c10512 0x5c0008559106e 0x20fc0298007005e)))))))) (q (q (q (q (q (q (w 0x212200bc7fd108e 0x20e200bc017001e 0xca00bc0170046 0x5c3fe402388b6) (w 0x16002884a802f 0x15342a480031095 0x5f2001c001000a 0x20ec016800b00d6)) (q (w 0x4441e884b1032 0x5c01780070006 0x105c48040038002 0x17c2be80c71ec2) (w 0x3074034805b08d2 0x23b42078d330036 0x36c33e8abb1252 0x6417a8017005e))) (q (q (w 0x3bd41558a3c800b 0x6c55d8cb7079e 0x42ac8929183a 0x19f417a802f002e) (w 0xc00285bf0032 0x3740004003805e 0x1540148024800b 0x2e039800d047e)) (q (w 0x206400580f90029 0x34c400084ab0d3e 0xc5c00280c3106e 0x39ec0628f6a8017) (w 0x156443389e700f2 0x307433e8efb0002 0x3144a2400d8012 0x1e41a58e7b05ee)))) (q (q (q (w 0x3bec00085591076 0x745ca8c1d0cfa 0xbc0058019001a 0xe00b800300a6) (w 0x26e2005c0010382 0x1b9403082531766 0x12ac41c80010ab2 0x2c002800108b6)) (q (w 0xbe435440058006 0x840008559196e 0x362be8a290cfa 0x3403385450081) (w 0xd2c73d82fb018a 0x42ac883b00f2 0x140058019005e 0x374577400d8006))) (q (q (w 0xea008c0090002 0x9c41c906504a6 0x1c5c03684ab08b6 0x18a00ac0090ab2) (w 0x8c300892905f6 0x20ec00085591072 0x17340088473002a 0x5c0178001001a)) (q (w 0xc41c400d8006 0x1241218a7a8023 0x206412986e502e6 0x400281270a8a) (w 0xbc005800d0006 0x211c41f80190022 0x20fc000905d1092 0xac00c4003908e))))) (q (q (q (q (w 0x212400180058002 0x3cfc41e4003801e 0xa1c1768cba8017 0x232a006ca77033a) (w 0x24001886f1cb2 0x150c52a8e8a8023 0x18243c684630f5e 0x396447689290c16)) (q (w 0xc000855905ea 0x21a200ac00900a6 0xaac15c80070c3a 0x17ac7298e070c16) (w 0x18bc4378acf138a 0x54004867d0006 0xa1a00ac84900a6 0x111c0d7838f0b6e))) (q (q (w 0x18bc000869f15ee 0x14200bc0090006 0x287470382691e82 0x2e544e9802f0baa) (w 0x740018001002e 0x5e00a80530cfa 0x287470382690071 0x2e544e9802f0baa)) (q (w 0xc003801715e2 0x14c33e8015003a 0xa00ac8490012 0x5e42282f51976) (w 0x5641f800f0029 0xba00dc0010382 0xc30185c319fa 0x153410f401d8036)))) (q (q (q (w 0x18bc34f838f16ae 0x211400084ab0006 0x64025883a8043 0x7401780030042) (w 0x3c44440198036 0x400c8171002a 0x660998015907e 0x2124002c0050029)) (q (w 0x7616380148037 0x440200bc01f002e 0x2a2c17b82f10462 0x21c45998cbb1892) (w 0x6c00f8011002e 0x460038003003a 0x212c14184b902a5 0x5400085591036))) (q (q (w 0x2cfc0014005800a 0x76333801a802f 0x191c01e81e318f5 0x5c30185e51eee) (w 0x21f403285d50b7a 0x5424080011106 0x2600480030cfa 0x54071800b1075)) (q (w 0x40f280092102 0x7441b801f000a 0x32000c0110036 0xc00086030b7a) (w 0x7c01788450032 0x4a000c84d0036 0x3c4248001000e 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h44 h58 h59 h64 h79 h92 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z1958,Z2806⟩,⟨⟨Z284,Z4070,Z284,Z284⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2170,(R u57 Z3112 57)⟩,⟨(R Z561 u79 79),(R Z1579 u15 15),Z2344,Z3351⟩,⟨(R Z827 u79 79),Z1782,Z2541,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z2841⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,(R u85 Z1487 85),(R (R Z2222 u105 105) u123 123),Z3225⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2368,Z3470⟩,⟨Z954,Z1818,Z2607,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3972 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2032,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u10 Z471 10),Z4134,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1520,Z2266,Z3292⟩,⟨(R Z718 u74 74),(R Z1658 u92 92),Z2399,Z3522⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z1866,Z2650,Z3810⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4048,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u57 Z1248 57),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1543,(R Z2299 u173 173),Z3308⟩,⟨(R Z798 u15 15),Z1752,Z2450,Z3604⟩,⟨(R u21 Z1080 21),(R u37 Z1908 37),Z2771,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2814⟩,⟨⟨Z291,Z4076,Z291,Z291⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨(R u10 Z566 10),Z1586,Z2348,Z3385⟩,⟨(R (R Z904 u17 17) u20 20),(R Z1791 u33 33),Z2551,Z3668⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3953,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1190,Z2017,(R Z2855 u117 117)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4120,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1503,Z2253,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z654,Z1635,Z2373,Z3488⟩,⟨(R u84 Z967 84),Z1825,(R (R Z2616 u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1220 84),Z2043,(R Z2906 u116 116)⟩,⟨⟨(R u10 Z475 10),Z4140,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1527,Z2270,Z3296⟩,⟨(R Z723 u74 74),Z1725,Z2409,Z3546⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R Z1870 u116 116),Z2658,Z3817⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4054,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u10 Z1294 10),(R u57 Z2070 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R Z533 u15 15),Z1548,(R (R Z2325 u105 105) u125 125),Z3312⟩,⟨Z814,Z1756,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨(R u21 Z1084 21),(R u37 Z1913 37),Z2790,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3936,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R Z2827 u53 53)⟩,⟨⟨Z370,Z4104,Z370,Z370⟩,(R u21 Z1449 21),Z2201,Z3178⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1600 u79 79),Z2354,Z3420⟩,⟨(R u84 Z922 84),Z1800,(R (R Z2563 u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,Z2023,Z2862⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4124,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,Z1511,Z2257,Z3246⟩,⟨Z671,Z1647,Z2380,Z3496⟩,⟨(R u84 Z972 84),(R (R Z1842 u44 44) u164 164),Z2639,Z3765⟩⟩,⟨⟨⟨Z146,Z4035,Z146,Z146⟩,(R u84 Z1225 84),Z2048,(R Z2910 u116 116)⟩,⟨⟨(R u10 Z479 10),Z4146,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1533,Z2276,Z3300⟩,⟨Z790,Z1729,Z2416,Z3551⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2670 u20 20),Z3824⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),(R Z2086 u33 33),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z542,Z1557,Z2333,Z3318⟩,⟨Z818,(R Z1763 u97 97),Z2482,Z3635⟩,⟨(R u85 Z1104 85),(R u101 Z1934 101),Z2794,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z3940 u15 15) u79 79),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1159 85),(R u101 Z1988 101),Z2837⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,(R u21 Z1462 21),(R (R Z2217 u105 105) u123 123),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z614 u74 74) u92 92),Z1609,Z2362,Z3443⟩,⟨Z926,(R Z1813 u97 97),Z2594,Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3966 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u20 20),Z2028,Z2875⟩,⟨⟨(R u10 Z465 10),Z4130,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1515,Z2261,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u10 Z683 10),(R Z1654 u92 92),Z2387,Z3506⟩,⟨(R u84 Z1016 84),Z1851,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3774⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,Z1232,Z2053,(R u57 Z2925 57)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1539,(R u37 Z2285 37),Z3304⟩,⟨Z794,(R Z1737 u33 33),Z2435,Z3598⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2766,Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4064,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1358,(R u10 Z2135 10),(R u122 Z3090 122)⟩,⟨Z554,Z1566,Z2340,Z3323⟩,⟨Z822,Z1772,Z2486,Z3644⟩,⟨(R u85 Z1109 85),(R u101 Z1938 101),Z2799,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3925,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2811⟩,⟨⟨Z285,Z4071,Z285,Z285⟩,Z1384,Z2181,(R u57 Z3117 57)⟩,⟨(R Z563 u79 79),Z1580,Z2345,Z3352⟩,⟨Z883,Z1785,Z2545,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z2849⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,(R (R Z1496 u89 89) u125 125),Z2250,Z3227⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2369,Z3471⟩,⟨Z956,Z1819,Z2610,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3973 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,Z2034,Z2888⟩,⟨⟨(R u10 Z472 10),Z4137,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1521,Z2267,Z3293⟩,⟨(R Z719 u74 74),Z1712,(R Z2404 u15 15),Z3524⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z1867 u116 116),Z2652,Z3813⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4049,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u57 Z1251 57),Z2058,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1544,(R u101 Z2304 101),Z3309⟩,⟨(R Z799 u15 15),Z1753,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u21 Z1081 21),(R u37 Z1910 37),(R Z2776 u53 53),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u37 Z1970 37),Z2815⟩,⟨⟨(R Z296 u69 69),Z4077,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u10 Z567 10),Z1588,Z2349,Z3412⟩,⟨(R (R Z906 u17 17) u20 20),Z1796,Z2553,Z3670⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z1191,Z2019,(R Z2856 u117 117)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4121,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1504,Z2254,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z665 u69 69) u79 79),Z1636,Z2375,Z3489⟩,⟨(R u84 Z969 84),Z1830,(R (R Z2618 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3979 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1221 84),Z2045,(R Z2907 u116 116)⟩,⟨⟨(R u10 Z476 10),Z4141,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1529,Z2272,Z3297⟩,⟨Z777,Z1726,Z2411,Z3547⟩,⟨(R u21 Z1044 21),(R u37 Z1873 37),Z2659,Z3820⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,(R u10 Z1296 10),(R u57 Z2074 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z534 u15 15),Z1551,Z2329,Z3314⟩,⟨Z815,Z1758,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨(R u21 Z1085 21),(R u37 Z1914 37),Z2791,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u151 151),(R Z1983 u167 167),(R Z2829 u53 53)⟩,⟨⟨Z372,Z4105,Z372,Z372⟩,(R u21 Z1452 21),Z2203,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z609,(R Z1603 u79 79),Z2356,Z3425⟩,⟨(R u84 Z923 84),Z1801,(R (R Z2565 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3960,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1202,Z2024,Z2863⟩,⟨⟨(R u10 Z460 10),Z4125,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1512,Z2258,Z3247⟩,⟨(R u10 Z672 10),Z1648,Z2382,Z3500⟩,⟨Z980,(R (R Z1843 u44 44) u164 164),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3767⟩⟩,⟨⟨⟨Z148,Z4038,Z148,Z148⟩,(R u84 Z1226 84),Z2049,(R Z2911 u116 116)⟩,⟨⟨(R u10 Z480 10),Z4147,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1536,(R u37 Z2278 37),Z3301⟩,⟨Z791,Z1730,Z2420,Z3555⟩,⟨(R u85 Z1060 85),(R u101 Z1889 101),Z2753,Z3825⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4061,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1341,Z2117,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z546,Z1558,Z2335,Z3319⟩,⟨Z819,Z1765,Z2483,Z3639⟩,⟨(R u85 Z1106 85),(R u101 Z1935 101),Z2795,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2838⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,(R Z1470 u157 157),(R Z2218 u105 105),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z615 u74 74) u92 92),Z1614,Z2365,Z3445⟩,⟨(R Z934 u81 81),(R Z1814 u97 97),Z2600,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3969 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u84 Z1213 84),Z2029,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u10 Z466 10),Z4131,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1516,Z2262,(R Z3261 u125 125)⟩,⟨(R u10 Z684 10),(R Z1655 u92 92),Z2388,Z3517⟩,⟨(R u84 Z1018 84),Z1853,(R (R Z2645 u116 116) u123 123),Z3794⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u57 Z1239 57),Z2054,(R u57 Z2926 57)⟩,⟨⟨Z515,Z4163,Z515,Z515⟩,Z1540,(R u37 Z2287 37),Z3305⟩,⟨Z795,Z1749,Z2437,Z3601⟩,⟨Z1076,Z1905,Z2767,Z3871⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4067,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨Z558,Z1571,Z2341,Z3325⟩,⟨Z823,Z1773,Z2487,Z3645⟩,⟨(R u85 Z1111 85),(R u101 Z1939 101),(R Z2802 u117 117),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3928,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2812⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,(R (R Z1388 u89 89) u92 92),Z2183,(R u57 Z3118 57)⟩,⟨(R Z564 u79 79),Z1583,Z2346,Z3375⟩,⟨Z900,(R Z1787 u33 33),Z2547,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2011,Z2850⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,Z1500,Z2251,Z3231⟩,⟨Z650,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2370,Z3473⟩,⟨(R (R Z957 u17 17) u20 20),Z1821,Z2613,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3974 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2035,Z2889⟩,⟨⟨(R u10 Z473 10),Z4138,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1524,Z2268,Z3294⟩,⟨(R Z720 u74 74),Z1723,(R Z2406 u15 15),Z3525⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z1868 u116 116),Z2653,Z3814⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4050,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1256 u17 17),Z2060,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z528,Z1545,(R u101 Z2311 101),Z3310⟩,⟨(R Z800 u15 15),Z1754,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3609⟩,⟨(R u21 Z1082 21),(R u37 Z1911 37),(R Z2777 u53 53),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3932,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1142 21),(R u37 Z1971 37),Z2823⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4078,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1393 u89 89) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166⟩,⟨Z570,Z1592,Z2351,Z3415⟩,⟨(R u84 Z920 84),Z1797,Z2560,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3957,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,Z2020,(R Z2858 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1507,Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u79 79),Z1642,Z2376,Z3491⟩,⟨(R u84 Z970 84),(R (R Z1839 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3980 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,Z2046,(R Z2908 u116 116)⟩,⟨⟨(R u10 Z477 10),Z4144,(R u10 Z477 10),(R u10 Z477 10)⟩,Z1530,Z2273,Z3298⟩,⟨Z788,Z1727,Z2413,Z3548⟩,⟨(R u21 Z1046 21),(R u37 Z1875 37),Z2661,Z3821⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4056,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u10 Z1305 10),(R u57 Z2076 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R Z538 u15 15),Z1553,Z2330,Z3316⟩,⟨Z816,(R Z1760 u97 97),Z2468,Z3613⟩,⟨(R Z1102 u150 150),(R u101 Z1932 101),Z2792,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R Z2830 u53 53)⟩,⟨⟨(R Z376 u136 136),Z4106,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1456 21),Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1605 u79 79),Z2358,Z3427⟩,⟨(R u84 Z924 84),Z1808,(R (R Z2567 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3964 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1203 u20 20),Z2025,Z2871⟩,⟨⟨(R u10 Z462 10),Z4126,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1513,Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨Z674,Z1652,Z2383,Z3501⟩,⟨Z982,(R (R Z1844 u44 44) u164 164),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3769⟩⟩,⟨⟨⟨Z150,Z4040,Z150,Z150⟩,(R u84 Z1227 84),Z2051,(R u57 Z2923 57)⟩,⟨⟨(R u10 Z481 10),Z4150,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1537,(R u37 Z2281 37),Z3302⟩,⟨Z792,Z1732,Z2425,Z3557⟩,⟨(R u85 Z1062 85),(R u101 Z1891 101),Z2764,Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4062,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1352,Z2122,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z547,Z1560,Z2336,Z3321⟩,⟨Z820,Z1770,Z2484,Z3641⟩,⟨(R u85 Z1107 85),(R u101 Z1936 101),Z2796,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2839⟩,⟨⟨Z401,Z4112,Z401,Z401⟩,(R u85 Z1475 85),(R (R Z2219 u105 105) u123 123),(R Z3208 u125 125)⟩,⟨(R Z616 u92 92),Z1620,Z2366,Z3447⟩,⟨Z936,(R Z1815 u97 97),Z2604,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3970 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1214 84),Z2030,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u10 Z469 10),Z4132,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1518,Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u10 Z690 10),Z1656,Z2390,Z3519⟩,⟨(R u84 Z1027 84),Z1857,Z2648,Z3795⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R u57 Z1242 57),Z2055,(R u57 Z2927 57)⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1541,(R u37 Z2290 37),Z3306⟩,⟨Z796,Z1750,Z2439,Z3602⟩,⟨(R u21 Z1077 21),(R u37 Z1906 37),Z2768,Z3872⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4068,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u122 Z2160 122),(R u57 Z3106 57)⟩,⟨(R Z559 u79 79),(R Z1574 u15 15),Z2342,Z3327⟩,⟨(R Z824 u79 79),Z1774,(R u57 Z2490 57),Z3649⟩,⟨(R u85 Z1112 85),(R u101 Z1940 101),(R Z2803 u117 117),(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z2813⟩,⟨⟨Z288,Z4075,Z288,Z288⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2188,(R u57 Z3124 57)⟩,⟨Z565,Z1584,Z2347,Z3376⟩,⟨Z901,(R Z1788 u33 33),Z2548,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2016,Z2852⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4117,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1501,Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z651,Z1634,Z2371,Z3475⟩,⟨(R (R Z959 u17 17) u20 20),Z1822,(R (R Z2615 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3977 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1219 84),Z2042,Z2894⟩,⟨⟨(R u10 Z474 10),Z4139,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1525,Z2269,Z3295⟩,⟨Z721,Z1724,(R Z2408 u15 15),Z3545⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R Z1869 u116 116),Z2655,Z3816⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,Z1288,(R u57 Z2067 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z532,Z1546,(R u101 Z2317 101),Z3311⟩,⟨(R Z801 u15 15),Z1755,(R (R Z2459 u64 64) u176 176),Z3610⟩,⟨(R u21 Z1083 21),(R u37 Z1912 37),(R Z2778 u53 53),Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,(R u21 Z1143 21),(R u37 Z1972 37),Z2824⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4103,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3167⟩,⟨(R u10 Z576 10),Z1597,Z2353,Z3418⟩,⟨(R u84 Z921 84),Z1799,(R (R Z2562 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2022,Z2859⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,Z2256,Z3245⟩,⟨(R (R Z670 u69 69) u79 79),Z1646,Z2379,Z3495⟩,⟨(R u84 Z971 84),(R (R Z1840 u44 44) u164 164),(R (R Z2620 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1223,Z2047,Z2909⟩,⟨⟨(R u10 Z478 10),Z4145,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1532,Z2275,Z3299⟩,⟨Z789,Z1728,Z2414,Z3550⟩,⟨(R u21 Z1050 21),(R u37 Z1879 37),Z2664,Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4057,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z541,Z1554,Z2332,Z3317⟩,⟨Z817,(R Z1761 u97 97),Z2478,Z3632⟩,⟨(R u85 Z1103 85),(R u101 Z1933 101),Z2793,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3939,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R Z2832 u53 53)⟩,⟨⟨(R Z377 u136 136),Z4107,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1458 21),Z2214,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u74 74),Z1606,Z2359,Z3430⟩,⟨(R u84 Z925 84),Z1811,(R (R Z2590 u113 113) u116 116),Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3965 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1204 u20 20),Z2026,Z2872⟩,⟨⟨(R u10 Z463 10),Z4129,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1514,Z2260,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u10 Z678 10),(R Z1653 u92 92),Z2385,Z3505⟩,⟨(R Z988 u81 81),Z1845,(R (R Z2643 u113 113) u116 116),Z3773⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,Z1228,Z2052,(R u57 Z2924 57)⟩,⟨⟨(R u10 Z484 10),Z4152,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1538,(R u37 Z2284 37),Z3303⟩,⟨Z793,(R Z1735 u33 33),(R Z2434 u79 79),Z3560⟩,⟨(R u85 Z1066 85),(R u101 Z1895 101),Z2765,Z3866⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1353,(R u10 Z2124 10),Z3052⟩,⟨Z548,Z1562,Z2339,Z3322⟩,⟨Z821,Z1771,Z2485,Z3642⟩,⟨(R u85 Z1108 85),(R u101 Z1937 101),Z2797,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z2840⟩,⟨⟨Z403,Z4113,Z403,Z403⟩,(R u85 Z1481 85),(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨(R (R Z617 u74 74) u92 92),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2367,Z3449⟩,⟨Z953,(R Z1817 u97 97),Z2606,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3971 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1215 84),Z2031,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u10 Z470 10),Z4133,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1519,Z2264,Z3291⟩,⟨Z700,(R Z1657 u92 92),Z2394,Z3521⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z1865 u116 116),Z2649,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4047,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1245 57),Z2056,(R u57 Z2928 57)⟩,⟨⟨Z520,Z4165,Z520,Z520⟩,Z1542,(R u37 Z2291 37),Z3307⟩,⟨Z797,Z1751,Z2444,Z3603⟩,⟨(R u21 Z1078 21),(R u37 Z1907 37),Z2770,Z3895⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4069,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2165 u74 74) u105 105),(R u57 Z3111 57)⟩,⟨(R Z560 u79 79),(R Z1577 u15 15),Z2343,Z3328⟩,⟨(R Z825 u79 79),Z1775,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3651⟩,⟨Z1128,(R u101 Z1941 101),(R Z2804 u117 117),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
