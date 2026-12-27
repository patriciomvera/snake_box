import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2715010 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047576702) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 999917878962077846) (lf 3211569)) (node (lf 86321394720901) (lf 97318390276241) (lf 140202699612375) (lf 3539301)) (node (lf 100615582834835) (lf 8523341879) (lf 15906480301) (lf 125354526933016)) (node (lf 53328528777241) (lf 1679437) (lf 140754603065566) (lf 12214362166))) (node (node (lf 4630683653) (lf 828755251310133384) (lf 123709622493337) (lf 3277119)) (node (lf 1204243) (lf 12685058213) (lf 1153045214162190496) (lf 3309935)) (node (lf 1253401) (lf 21475229728) (lf 17248936113) (lf 125354795368476)) (node (lf 123705863905425) (lf 7449862223) (lf 3187075) (lf 15033172035))) (node (node (lf 4765048839) (lf 7315267629) (lf 6107602973) (lf 3244363)) (node (lf 46732801155093) (lf 104465954168982) (lf 61029942616135) (lf 3506557)) (node (lf 1270064576834273307) (lf 15369543813) (lf 2040037) (lf 14362632278)) (node (lf 99517413531813) (lf 123709085573265) (lf 3178765) (lf 14227955796))) (node (node (lf 92918464454791) (lf 12819243183) (lf 53332690001999) (lf 3277149)) (node (lf 117108525670533) (lf 1116994424494424216) (lf 197919140249640) (lf 126453501706256)) (node (lf 12819112087) (lf 14564253833) (lf 8523833435) (lf 116559507521576)) (node (lf 56628540137479) (lf 5839151123) (lf 3326235) (lf 15772418144)))) (node (node (node (lf 1597573) (lf 10920940892388331929636) (lf 123709622509781) (lf 3424565)) (node (lf 112711552966797) (lf 797232803100295312) (lf 14967038159) (lf 3457383)) (node (lf 14429659287) (lf 11732696719070832541742) (lf 69826438291503) (lf 16644243480)) (node (lf 53328528744465) (lf 893005) (lf 1153061708313116862) (lf 123157516910646))) (node (node (lf 11074084997) (lf 876591) (lf 16711950553) (lf 3440961)) (node (lf 10134659219) (lf 34638307680295) (lf 59930430972003) (lf 3391859)) (node (lf 1261025489527668744) (lf 811075) (lf 140753462198448) (lf 16644276252)) (node (lf 811043) (lf 14966972615) (lf 3260675) (lf 1925187))) (node (node (lf 11208417415) (lf 15906250925) (lf 6510256157) (lf 3178833)) (node (lf 86321931657363) (lf 101717107974297) (lf 13208364209916567371814) (lf 3408255)) (node (lf 120407060603027) (lf 56630687948871) (lf 2072789) (lf 15302156388)) (node (lf 125905424130181) (lf 14027432081) (lf 3211543) (lf 139652204838996))) (node (node (lf 11342520455) (lf 16040452263) (lf 69825364418639) (lf 3375457)) (node (lf 1237015) (lf 12685107355) (lf 1007723) (lf 139647641436176)) (node (lf 12819062935) (lf 114362498449544) (lf 2072701) (lf 138549740404776)) (node (lf 100617059377319) (lf 5704818709) (lf 3375401) (lf 16644866148)))) (node (node (node (lf 1335443) (lf 97318121824421) (lf 15101272279) (lf 3359031)) (node (lf 11745222791) (lf 3959873587) (lf 6510338081) (lf 3228009)) (node (lf 12282159251) (lf 12819292335) (lf 17114718439) (lf 92369446043676)) (node (lf 10805813393) (lf 13758931085) (lf 17249067257) (lf 15772074038))) (node (node (lf 13221666949) (lf 1925293) (lf 9150593986187843240088) (lf 3178821)) (node (lf 29138736029715) (lf 1396146124410372118) (lf 59930430971941) (lf 3187075)) (node (lf 119309428072601) (lf 55531042086981) (lf 1007715) (lf 11275624488)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 3416479) (lf 16912449603))) (node (node (lf 13745036271623) (lf 15906218125) (lf 8389304397) (lf 3490133)) (node (lf 117108525670547) (lf 136901614297241) (lf 15973802150) (lf 83572547584016)) (node (lf 103914386186381) (lf 15503843527) (lf 1745077) (lf 2031651)) (node (lf 1368103) (lf 1843409) (lf 3408153) (lf 14362173526))) (node (node (lf 92919001325701) (lf 3288719377) (lf 140202833862875) (lf 3514795)) (node (lf 47830433718279) (lf 103915996946589) (lf 68726792429645) (lf 92369177608216)) (node (lf 14966841487) (lf 647245) (lf 16980484285) (lf 13087703092)) (node (lf 127004935774343) (lf 52232641372183) (lf 3522857) (lf 16644882534)))) (node (node (node (lf 1409359877) (lf 101716168319113) (lf 14564384921) (lf 3506487)) (node (lf 7674566190327676371080) (lf 169328347856932) (lf 1013431976446263456) (lf 3309933)) (node (lf 14429642887) (lf 21475344432) (lf 17114718383) (lf 13087506460)) (node (lf 15100813457) (lf 5436465223) (lf 141304224751841) (lf 14227767363))) (node (node (lf 2617319431) (lf 1925307) (lf 6510305365) (lf 3227975)) (node (lf 29139004497941) (lf 105015777091735) (lf 13134568226422340206628) (lf 3375485)) (node (lf 7969822186296669536392) (lf 14295867589) (lf 811059) (lf 12215148598)) (node (lf 55528088969221) (lf 15101206735) (lf 3383707) (lf 117661971955796))) (node (node (lf 22541666230281) (lf 4228243495) (lf 12839492374438240419868) (lf 3424599)) (node (lf 99516071190661) (lf 136901614182553) (lf 57731273498665) (lf 9664225296)) (node (lf 846764701413228684) (lf 127008023109831) (lf 140754200232120) (lf 17046683683)) (node (lf 56628540153895) (lf 5839167571) (lf 3522841) (lf 139652339056726))) (node (node (lf 10268844169) (lf 11215841098488869093392) (lf 15101321431) (lf 3375461)) (node (lf 10256632912558071889926) (lf 1564735) (lf 15906676941) (lf 13087473688)) (node (lf 999903581619568782) (lf 1679555) (lf 1720444884832075838) (lf 15772057652)) (node (lf 8486285992611741450374) (lf 1540282755446259734) (lf 3260715) (lf 2031851))))) (node (node (node (node (node (lf 1106053) (lf 16913465468) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 122060287959190) (lf 3309873)) (node (lf 95118293082253) (lf 11879686313) (lf 14967070935) (lf 3359079)) (node (lf 118207768879251) (lf 8523341871) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 2214830097) (lf 663629) (lf 140754603065534) (lf 13087719478))) (node (node (lf 4630814725) (lf 828759099802173576) (lf 16711885013) (lf 3350935)) (node (lf 1543675923) (lf 12148056213) (lf 6913040483) (lf 3342703)) (node (lf 1261025489527685140) (lf 565315) (lf 17248919729) (lf 126454307012636)) (node (lf 303139) (lf 14027448519) (lf 3195139) (lf 15033983072))) (node (node (lf 10134560903) (lf 7315234853) (lf 8389353501) (lf 3260747)) (node (lf 46732801187861) (lf 101167352037526) (lf 61029942616103) (lf 3539325)) (node (lf 10537361555) (lf 117111747289221) (lf 2040021) (lf 15033172003)) (node (lf 95119098552453) (lf 14027448465) (lf 3358995) (lf 15772319828))) (node (node (lf 9731907719) (lf 16040468655) (lf 69825498701911) (lf 3342685)) (node (lf 117110136348821) (lf 1531963) (lf 893035) (lf 9664552976)) (node (lf 14966595735) (lf 14564237449) (lf 8523833403) (lf 117659019165736)) (node (lf 88858040197222780681601030) (lf 6107586579) (lf 3211559) (lf 16644833376)))) (node (node (node (lf 1204359) (lf 10920940888539839889416) (lf 14564384981) (lf 3473717)) (node (lf 9731956871) (lf 3691421747) (lf 17114587351) (lf 3506535)) (node (lf 100615582834823) (lf 12819325111) (lf 69826438094895) (lf 138548666662936)) (node (lf 6509830169) (lf 14027432133) (lf 140203706269886) (lf 125356540198966))) (node (node (lf 13221568645) (lf 10994736881380318609442) (lf 15101272217) (lf 3506497)) (node (lf 10403111059) (lf 34638307581975) (lf 57731139264549) (lf 3539315)) (node (lf 84122774184073) (lf 1614019) (lf 130857723101360) (lf 138548935098396)) (node (lf 1351843) (lf 16040714439) (lf 3293443) (lf 1925315))) (node (node (lf 13355901063) (lf 12684992677) (lf 8389402701) (lf 3375445)) (node (lf 99516071190675) (lf 136901614297269) (lf 13208337187768711561254) (lf 3441023)) (node (lf 120409073885339) (lf 56630687883271) (lf 2072757) (lf 15435874339)) (node (lf 99517413499013) (lf 15101206733) (lf 3277079) (lf 123159664394326))) (node (node (lf 84122371432581) (lf 12819226767) (lf 12913153249393756520526) (lf 3408225)) (node (lf 30238247673875) (lf 104466222637210) (lf 1941739) (lf 85772107743256)) (node (lf 12819062927) (lf 118760544960648) (lf 8389615725) (lf 139649252048936)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 3408169) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 101716705222823) (lf 136904298930391) (lf 3408183)) (node (lf 44532435656713) (lf 3691405331) (lf 1585320401457250336) (lf 3309929)) (node (lf 14429642899) (lf 140200551833775) (lf 16040911055) (lf 98966515908636)) (node (lf 15100813469) (lf 15906480269) (lf 141304358969569) (lf 16644489270))) (node (node (lf 13221798021) (lf 1433763) (lf 1794139) (lf 3227973)) (node (lf 46730922074131) (lf 1396149973036613654) (lf 57731139018789) (lf 3219847)) (node (lf 6789122479188201341064) (lf 55531042021381) (lf 1007699) (lf 12080021539)) (node (lf 55528357437477) (lf 1712209) (lf 3449251) (lf 16913031292))) (node (node (lf 22541666164743) (lf 3288719399) (lf 5704884253) (lf 3539285)) (node (lf 86321931657349) (lf 101716973658265) (lf 130857387475110) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 15503909063) (lf 17249018073) (lf 2031779)) (node (lf 30239724216359) (lf 15101206673) (lf 3424537) (lf 15772336214))) (node (node (lf 10268778629) (lf 3288703017) (lf 15101321435) (lf 3539297)) (node (lf 47832447000599) (lf 139100905906333) (lf 68726792429613) (lf 98966247473176)) (node (lf 855771900466610318) (lf 745551) (lf 140754468831420) (lf 116560312827956)) (node (lf 127005875364007) (lf 1540282755446358086) (lf 3162411) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 101716705222793) (lf 136903762043033) (lf 3522871)) (node (lf 7674638256168252850316) (lf 169328347856916) (lf 1153045214564909216) (lf 3342701)) (node (lf 14429905047) (lf 21475344416) (lf 9372022478413690945710) (lf 116558702215196)) (node (lf 88521223381137) (lf 7449747535) (lf 17249050849) (lf 14228676692))) (node (node (lf 4764803079) (lf 1053944579064430754) (lf 8389402715) (lf 3342663)) (node (lf 46731190542357) (lf 101717107859607) (lf 13134550210374361710628) (lf 3391869)) (node (lf 7969822190145161576584) (lf 15369609413) (lf 679987) (lf 14227767331)) (node (lf 55528894341157) (lf 1712335) (lf 3178761) (lf 123159530176596))) (node (node (lf 9739988966106397196292) (lf 7449468967) (lf 1826911) (lf 3473751)) (node (lf 117108257235077) (lf 833265998702641304) (lf 197919140266084) (lf 13087408144)) (node (lf 846764701413179532) (lf 127008023044231) (lf 8523849851) (lf 17046986878)) (node (lf 56627600613383) (lf 6107603027) (lf 3195163) (lf 125359358771296))) (node (node (lf 11342585993) (lf 97318524493969) (lf 140202833862863) (lf 3391845)) (node (lf 10256777027746147745798) (lf 4228341815) (lf 15906676909) (lf 116558433779736)) (node (lf 999903581619536014) (lf 1695939) (lf 1720444884831944766) (lf 16644472884)) (node (lf 8486322024707295297670) (lf 12617996332616565440534) (lf 3309867) (lf 16912449643))))) (node (node (node (node (node (lf 1204357) (lf 17047683198) (lf 1204357) (lf 1204357)) (lf 57727649128457) (lf 118761685827734) (lf 3375413)) (node (lf 112710479126669) (lf 11879686289) (lf 17114587355) (lf 3408231)) (node (lf 10268893319) (lf 69823216705591) (lf 1957999) (lf 10201423896)) (node (lf 6509830173) (lf 630853) (lf 140754602934462) (lf 116560447045686))) (node (node (lf 9463472261) (lf 828759099802157192) (lf 14564368537) (lf 3375425)) (node (lf 1812127763) (lf 846777897163456660) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1261021641035644936) (lf 581699) (lf 17248690353) (lf 10469859356)) (node (lf 319523) (lf 14966989007) (lf 3227907) (lf 15302418532))) (node (node (lf 11208302727) (lf 11068532859376786243596) (lf 6510256205) (lf 3293515)) (node (lf 46732801122309) (lf 104465886920854) (lf 61029808136231) (lf 3359103)) (node (lf 12550643867) (lf 8412670172895966150788) (lf 2039989) (lf 15033720928)) (node (lf 125905692598437) (lf 15101206733) (lf 3522835) (lf 16644735060))) (node (node (lf 92919001325703) (lf 12819226791) (lf 69825498701903) (lf 3211615)) (node (lf 6641530511650192507012) (lf 11585104751532957909018) (lf 909419) (lf 16644177936)) (node (lf 14966841505) (lf 118761216065732) (lf 8255135803) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3309863) (lf 138553498501216)))) (node (node (node (lf 1335431) (lf 10920940892388331929608) (lf 136903762043093) (lf 3506485)) (node (lf 11745239183) (lf 3959857203) (lf 17114587343) (lf 3539303)) (node (lf 118207768879239) (lf 140200551866551) (lf 13503516619794991923246) (lf 139648178307096)) (node (lf 6509830161) (lf 15906513101) (lf 17249067261) (lf 126456051843126))) (node (node (lf 10000375941) (lf 1433773) (lf 136904298930329) (lf 3522881)) (node (lf 84672462880915) (lf 1396149973036711974) (lf 59930162520101) (lf 3252619)) (node (lf 101715094446217) (lf 1630403) (lf 140753461969072) (lf 139648446742556)) (node (lf 1368227) (lf 13893165199) (lf 3326211) (lf 2031683))) (node (node (lf 13356032135) (lf 15906218149) (lf 6510190621) (lf 3391829)) (node (lf 117108257235091) (lf 101717107875993) (lf 131407143297191) (lf 3506559)) (node (lf 14698373275) (lf 12027736546106338197510) (lf 1876181) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 123709085556881) (lf 3326231) (lf 125358687682646))) (node (node (lf 92918464454789) (lf 1450033) (lf 12913288357932669026382) (lf 3440993)) (node (lf 47830433718291) (lf 103916399665309) (lf 1958123) (lf 10200834072)) (node (lf 14966841499) (lf 118761216065672) (lf 208915598884972) (lf 100067638165556)) (node (lf 100616656707719) (lf 118761551593620) (lf 3424553) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 101716168335497) (lf 123709622509721) (lf 3424567)) (node (lf 44533509398537) (lf 1482805) (lf 141302345490649) (lf 3342697)) (node (lf 118209782145171) (lf 17114325175) (lf 16040911023) (lf 100066027552796)) (node (lf 10805780625) (lf 1062963875027648652) (lf 17249067233) (lf 138550679928886))) (node (node (lf 1105927) (lf 1532079) (lf 778331) (lf 3293509)) (node (lf 29139004465171) (lf 11437260579116744491030) (lf 59930162274341) (lf 3277179)) (node (lf 7969714099905612644488) (lf 11953868503918561476612) (lf 1007667) (lf 12080930868)) (node (lf 29139809902597) (lf 53331750412305) (lf 3514795) (lf 17046683715))) (node (node (lf 13745036271621) (lf 4228259887) (lf 8389304349) (lf 3359063)) (node (lf 99516339658901) (lf 136901614280873) (lf 15503769766) (lf 10939924496)) (node (lf 720662262378037388) (lf 14430036103) (lf 17249018041) (lf 16912449571)) (node (lf 56628003282983) (lf 1712273) (lf 3473689) (lf 16644751446))) (node (node (lf 11342520453) (lf 3288702993) (lf 123710025162959) (lf 3195235)) (node (lf 47832446984211) (lf 851282596235411612) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 999887088542466190) (lf 12175328519692063703106) (lf 2089087) (lf 123157382692916)) (node (lf 127005875298439) (lf 1540282755446358038) (lf 3195179) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 828759099802173604) (lf 15101272277) (lf 3359035)) (node (lf 7674638256168252850312) (lf 1387137825643986964) (lf 1153045214564843680) (lf 3211631)) (node (lf 118209782145159) (lf 175926021586976) (lf 16040960209) (lf 117658213859356)) (node (lf 123705863938201) (lf 6375989319) (lf 17249018081) (lf 14362001475))) (node (node (lf 2617434119) (lf 1417261) (lf 6510305309) (lf 3162443)) (node (lf 29138736029701) (lf 855785096552431766) (lf 129757741613220) (lf 3416479)) (node (lf 7969822190145161560200) (lf 13758931077) (lf 1666398938913718322) (lf 14228414548)) (node (lf 55528357404677) (lf 14027448465) (lf 3227913) (lf 125358553464916))) (node (node (lf 9740061023700435124228) (lf 7449600047) (lf 53332690034775) (lf 3490135)) (node (lf 117110136316053) (lf 1116994424628740264) (lf 1621353597059760168) (lf 116557896908816)) (node (lf 10805797015) (lf 8486466157489704943750) (lf 8389615707) (lf 98967321215016)) (node (lf 30239724199943) (lf 5704933395) (lf 3244315) (lf 126458870415456))) (node (node (lf 11342651529) (lf 11879702697) (lf 15101321423) (lf 3424613)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 16980484301) (lf 117657945423896)) (node (lf 1318945) (lf 1794243) (lf 1720444884026638398) (lf 138550545711156)) (node (lf 1384489) (lf 122610110881991) (lf 3326251) (lf 16913358972))))) (node (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 999917878962077846) (lf 3391797)) (node (lf 112710479093893) (lf 11879653521) (lf 140202699579599) (lf 3424615)) (node (lf 12282175639) (lf 69823216672815) (lf 69826438291535) (lf 15771828248)) (node (lf 2214797329) (lf 7315497029) (lf 1153061708313116862) (lf 117659958689846))) (node (node (lf 10000343173) (lf 385069) (lf 136903762026649) (lf 3408193)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 1876069) (lf 3359091)) (node (lf 1261025489527685128) (lf 680003) (lf 140753462198480) (lf 15771861020)) (node (lf 417827) (lf 16040730831) (lf 3252619) (lf 15436636262))) (node (node (lf 13355786375) (lf 11879686309) (lf 8389402709) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 13208364209916567371846) (lf 3383707)) (node (lf 14698127515) (lf 1630279) (lf 2072805) (lf 15301640227)) (node (lf 99517145063557) (lf 1712333) (lf 3178773) (lf 138552693194836))) (node (node (lf 10268778631) (lf 11745419407) (lf 69825364451415) (lf 3318163)) (node (lf 7822230220957683957892) (lf 12819341499) (lf 876643) (lf 138548129792016)) (node (lf 10403111055) (lf 972891882010476680) (lf 114248139091603012690067514) (lf 16644374568)) (node (lf 88859811120685952352403462) (lf 5704933397) (lf 3326247) (lf 139653010145376)))) (node (node (node (lf 1597575) (lf 10920940892388331913224) (lf 119311441764505) (lf 3522869)) (node (lf 13892722831) (lf 3557187603) (lf 1843297) (lf 3211625)) (node (lf 118209782161559) (lf 17114325179) (lf 13503584176538449985582) (lf 10940022812)) (node (lf 10805813401) (lf 15906480325) (lf 141304359002337) (lf 12214689846))) (node (node (lf 13221601413) (lf 1417379) (lf 16711884953) (lf 3547567)) (node (lf 1220629) (lf 1396149973036711958) (lf 59930430971973) (lf 3449251)) (node (lf 119309428007061) (lf 1613893) (lf 140753327751344) (lf 11274616867)) (node (lf 1351717) (lf 16040845519) (lf 3350935) (lf 2031811))) (node (node (lf 1122313) (lf 12684992653) (lf 8389402653) (lf 3473749)) (node (lf 99516339626131) (lf 136901614297257) (lf 15973802182) (lf 3539327)) (node (lf 1286173) (lf 14430101703) (lf 1876149) (lf 1925283)) (node (lf 8412526040113556504708) (lf 14027432081) (lf 3375385) (lf 126458199326806))) (node (node (lf 9731907717) (lf 3288719401) (lf 123710025195735) (lf 3490145)) (node (lf 30238247673863) (lf 139100906021021) (lf 1941613) (lf 10939990040)) (node (lf 14966513807) (lf 118761216049288) (lf 17249050813) (lf 12080144436)) (node (lf 127005875314855) (lf 1761367) (lf 3457321) (lf 15772467302)))) (node (node (node (lf 1089541) (lf 101716705222821) (lf 16711885015) (lf 3473719)) (node (lf 97317584773257) (lf 29140480991253) (lf 1153045214564909264) (lf 3178861)) (node (lf 12282159239) (lf 17114325167) (lf 17114718415) (lf 10469531676)) (node (lf 15100813465) (lf 1695823) (lf 17249050873) (lf 139650191573046))) (node (node (lf 1543577607) (lf 1925295) (lf 14899962010) (lf 3342661)) (node (lf 46732801122323) (lf 105015777091751) (lf 13134568226422340206660) (lf 3309947)) (node (lf 7969822190145161576596) (lf 11953940561512599404548) (lf 811091) (lf 12214255651)) (node (lf 55528894308389) (lf 1513254010252525584) (lf 3547567) (lf 17047249022))) (node (node (lf 22541666164741) (lf 7449485359) (lf 8389238813) (lf 3408215)) (node (lf 117108525703317) (lf 136901614280857) (lf 130857387475110) (lf 98965710602256)) (node (lf 846764701413228692) (lf 15503777927) (lf 16711884985) (lf 16912769148)) (node (lf 30239321546759) (lf 15101206673) (lf 3490073) (lf 138552827412566))) (node (node (lf 92919001391241) (lf 3288670225) (lf 140202833862871) (lf 3309923)) (node (lf 47832446984199) (lf 1135011022429913260) (lf 13429788191944845393964) (lf 10201096216)) (node (lf 999903581619568790) (lf 1695949) (lf 1720444884832075870) (lf 125356405981236)) (node (lf 6715398561535624495238) (lf 1540278906820018198) (lf 3244331) (lf 2031723)))) (node (node (node (lf 2483200005) (lf 792726454291169416) (lf 136904298930389) (lf 3391803)) (node (lf 7674638256168252833928) (lf 169328347742228) (lf 9445746397715736690848) (lf 3285391)) (node (lf 7896026202252887867526) (lf 175926021586976) (lf 17248936145) (lf 123155772080156)) (node (lf 123705863938193) (lf 7449731143) (lf 3162371) (lf 14362894422))) (node (node (lf 4764917767) (lf 3288703013) (lf 8389353557) (lf 3195211)) (node (lf 46730922074117) (lf 104465954168998) (lf 1892455) (lf 3441021)) (node (lf 1270064574820999186) (lf 14295801989) (lf 2072825) (lf 14362001443)) (node (lf 55528894275589) (lf 15101206735) (lf 3326217) (lf 126458065109076))) (node (node (lf 84122371432583) (lf 11879702695) (lf 69825498701915) (lf 3539287)) (node (lf 99516339626117) (lf 1116994424628740248) (lf 197919140266024) (lf 123154966773776)) (node (lf 12819112091) (lf 14564335815) (lf 8389615675) (lf 13087604776)) (node (lf 56628540203047) (lf 6107619411) (lf 3277083) (lf 15033262176))) (node (node (lf 9887797112474236461060) (lf 11879702673) (lf 17114603743) (lf 3457381)) (node (lf 10268893331) (lf 4228309039) (lf 16980484269) (lf 123155503644696)) (node (lf 2214830105) (lf 1053962173398220994) (lf 14093884496544365527102) (lf 139650057355316)) (node (lf 26940786663461) (lf 122060287959238) (lf 3457325) (lf 17046683755))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfca2b3c4e90acd 0x19b2404c34908c2 0xa92336c5d30d5e 0x72e06f81cb05e2) (w 0x202e06f81c70549 0xfd2406c55b0af5 0x14cc2bd480f87b2 0x19c03980149023)) (q (w 0x19ee35e867a9027 0x173c2dc865507f1 0x30414d4815824e 0xffa40cc28b102f) (w 0x1b1c32a481b890e 0x207e3638610903b 0xa2c09182af0b9e 0x1af435d48218182))) (q (q (w 0x160c13482c49047 0xbbc179823b0626 0x3cc09148258ae6 0x20a640e85ce904f) (w 0x14d4157482b87ea 0x16d436586190af6 0x20b632c865d0b66 0x100a417c53b07e9)) (q (w 0x1b1c36248318212 0x3fc08280149067 0x20de2a58802906b 0x65c09d48398a8a) (w 0x1dec21187729077 0x10bc21287c4907b 0x1c2421186fa907f 0x10ac3f14841907e)))) (q (q (q (w 0x10a437f4843885e 0x189a422c8430e12 0x1acc31f48478d7a 0x212e36386689093) (w 0x14f2426c4930d8a 0x1d9a353c5b90d4e 0x1822169c2d305ae 0x10643e546098d5e)) (q (w 0x1a9432d484f8856 0x207c30248518d12 0x215618a82c090a7 0x1952326c6bd0c99) (w 0x16e4302484b9096 0x21660f784d490af 0xd4c26a485b86a6 0x217e338866e90bb))) (q (q (w 0x1012430c8470c0d 0x11e4201486386a6 0x219e299857690cb 0xb4c3ae82d90ef5) (w 0x101e1aa840685a7 0x18923aec3010af5 0xf441b648698d8e 0x176e35985da90d7)) (q (w 0x189207cc5c901f1 0x182414f45c9903e 0xb64388486d8c52 0xce41f6486f8e52) (w 0x5d60c7817490e3 0x1282439c6110559 0xa2c14e487587a2 0x151429f877c90ef))))) (q (q (q (q (w 0x14fc2a487c490f3 0x17ec333864490f7 0x1dea43ec22b06ea 0x5243fc54b0a7e) (w 0x16bc2fe488186aa 0x20441f945fd8456 0x221629c84ba9107 0xdb2418c48b1061)) (q (w 0x17321c5c36b0716 0x91c11d45cd8b5e 0x222635e8606910f 0x1ebe3a987af0029) (w 0x222e16682d90f25 0x1832446c4fd0ae5 0x2246328888f8ce2 0xa2c449c3eb053a))) (q (q (w 0x106421787d4912b 0x19fc352864e912f 0x226625d83eb0c9f 0x1b1244dc30d0475) (w 0x2184190486990d2 0x19463388650913b 0x882440c32d1101 0x4d244fc1ab035a)) (q (w 0x11e420048a1833a 0x229636386829147 0x8aa453c53b07d5 0x11fc24f45fb8bf6) (w 0x7c411148a9832e 0x22b61d5851a9157 0xb0a457c38f0a4d 0x52421b48b183de)))) (q (q (q (w 0x22ce14182248293 0x22d627f82830a5d 0x20d245bc81107e9 0x1ce241ac79b0e7a) (w 0x5245cc1ad0586 0xc6a45dc10b0202 0x182435f48bd8b92 0x1afe35786be8c13)) (q (w 0xc8245fc0790269 0xdba460c26d02fa 0xc0415648c3809e 0x34c0648014918b) (w 0xc0445e82ac918f 0x211e42386ba9193 0x82430386bd0bd5 0x2336069813c9197))) (q (q (w 0x22ee08088bb1026 0x4ec09b80c91025 0x16443e448139176 0x17b435786289177) (w 0x233e1e3836e8bdb 0x61446448d18672 0xdd4424869c91a7 0x1974441469d8a1a)) (q (w 0x18642d985b50d96 0xc0423182ad0c2a 0x235635786589107 0x1d7446bc3f30d96) (w 0x118c44185350a76 0x1b2c35786149107 0x23662bd82ad0c2b 0x17dc46dc6ad0b49)))))) (q (q (q (q (q (w 0x236c32048dd8002 0xa6246dc3750002 0x1aec2b648df8516 0x238635686408d77) (w 0x21ca471c46307e5 0x51c21b48738b72 0x239e180831e91cb 0xab2474c5390559)) (q (w 0xbcc11d48eb8516 0x6dc25d42ef85de 0x16b62d785ac91db 0x18642d7c6710cb9) (w 0x16e432a83f291df 0x23ce0db820891e3 0x23aa47ac4470e15 0x14fc47a48f78602))) (q (q (w 0x23e62a186fb11eb 0x14b247dc48b0b01 0x181440c48fd86be 0xfca308c6110b72) (w 0x218418d48ff87b2 0xdfa481c29b1203 0x14b429483a30a02 0x14042934905865a)) (q (w 0x242615b8582920f 0x92629682490a4d 0x1602485c3150b05 0x140a1fec55907fa) (w 0x8ea486c5270492 0x24162a187c3120a 0x1f0c11d890706fd 0x84c2ac854306be)))) (q (q (q (w 0x16041d48485120a 0xcb413281f7061e 0x7da482c04d035a 0x160a483c25f0426) (w 0xd7c1244905920a 0x15642a187c30476 0x7cc2c182b7061a 0x111c26681ad120a)) (q (w 0xc36423856c8493 0x62c46449058642 0x23bc158490f8516 0x3cc14583f91223) (w 0x1c5a48ac4631227 0x1aea38bc6d90322 0x149c31384ef0b62 0xd7c47e826d0642))) (q (q (w 0x1e14487877286bf 0x16c60e881ef05aa 0x100a2ecc5b70bb1 0xf5436e46bb8906) (w 0x14a4277890504ee 0x1ee247ec55b0a5a 0x124c22d84630806 0x149c2da83b30cde)) (q (w 0x241419084ef0c56 0x62c15d88fd04da 0x156c2d8876105b6 0x15142a185570f92) (w 0x16c612488f9099a 0x156c266818b06bd 0x16c42a187c90ab2 0x1c4a124c24911f2))))) (q (q (q (q (w 0x169400040bb8176 0x15043f6435f8b4e 0x169e2e881288b4b 0x140a124c4470491) (w 0x16c6294852d071a 0x49a2dac14502ed 0x17f4351466f80b2 0x243e277852a91fb)) (q (w 0x16dc2f849178766 0x186e2db861a8be3 0x183a43bc0c110ed 0x237411545b78b6e) (w 0x17de2fb822a8c1f 0x8ea320c64106e9 0x201a176c2f105da 0x239246ec5910b2e))) (q (q (w 0x1af42e84919890a 0x214c462491b8c0e 0x247e060829c923b 0xc7a05dc0c10175) (w 0x51417549218c52 0x249616582c09247 0x1742493c5350af5 0x24ae1f589298c9a)) (q (w 0x167e2d0859f0001 0x1faa2d0c14302ed 0x24b62a08879036e 0xfdc497c81d0c09) (w 0x24c61ec80f310ee 0x17542f7c6a50bdd 0x201c46e85888bab 0xd1c1f988e308b6)))) (q (q (q (w 0x181414f4589899a 0x1624499c6550b72 0xd1c4988795056e 0xfda498c0c107b2) (w 0xf6407988271052 0x201c18a8588926b 0x24d43ca83d911c6 0x16261a380c10316)) (q (w 0xa2c49bc91107ed 0x118c2bd493981e6 0xb0417c8315100e 0x14d40c5812301d2) (w 0x173c30286cb123e 0x195432c85b90b66 0x24b449885890182 0x24e43ca81ef0ed2))) (q (q (w 0xd1c3eb83d910f2 0x16261a988f903a2 0x162a2d9c0e907f1 0x69c48f4659862a) (w 0x111c2c449318346 0x174e35785d28b13 0x24f6091893b8c52 0x238a483c1ad120d)) (q (w 0x14fc2c4493f87b2 0x143417e88fc8b13 0x23f62bb857b04ba 0xfda4a0c3530f71) (w 0x24ec09349438a76 0x245445d49458642 0x24562aa82c09177 0x24524a3c0bd0251))))))) (q (q (q (q (q (q (w 0x16443e4880d05f2 0x15b413689169293 0x19a435c83210926 0x3a44a449178c4a) (w 0x16e432a86c507f2 0x62c2ad8463122e 0x22ec3c285910f92 0x23e426681d1068e)) (q (w 0x1f1c12485450ee6 0x23aa124c53f0b12 0x9244a045b9917a 0xc6a124c5430b12) (w 0x9b448745898c4e 0x175c447829a8cab 0x212c249488f8246 0xa1404d484b87f2))) (q (q (w 0x22f60a180ac9177 0xc3c2c548f981a2 0x1cac0c788128b17 0x10bc16881ad0892) (w 0x11240c7872a9027 0x14fc40987c6921f 0x204e1248543065a 0x55a48bc6c70bd1)) (q (w 0xa2c4694941828e 0x19c430c88f691a7 0x201c4a4c93f0cba 0x10bc16c85589297) (w 0x9944a7c1f7129b 0x1f5c4a488070b06 0x1341a381ad03a2 0x1e5443c8249099a)))) (q (q (q (w 0x14fc2a187c71026 0x16444a5494986a6 0x1f1c4a483530fae 0x204c29f85430f2a) (w 0x204e1a381d110f2 0x231c4a4c18f026d 0x252e2238812918f 0x1f241a381d11105)) (q (w 0x220e4a585430f72 0x42446388d30e35 0xcb40d681d10f92 0x154c2aa8543009a) (w 0x204c1248883088e 0x220c22387849107 0x1c6a441c5431026 0x254622388d3889e))) (q (q (w 0x15542a98543118e 0xa62463c107065a 0x231c44149539202 0x204c124804d035a) (w 0xdd442486649107 0xba617482f69093 0xb64463c07d0279 0x3a41fb4955885e)) (q (w 0x256613b832092af 0xad4477c8ef07ed 0x220e2c88882856b 0x220c2a1894b0ee5) (w 0x10bc2ac48838a8a 0x1340d6894e9297 0xb024a7c8830492 0xb444a5495b820e))))) (q (q (q (q (w 0x926441824912bb 0x118c4afc55b0eb9 0x15a42a085b092c3 0x253c116823704be) (w 0x133440988830492 0x7dc11685b08493 0xb64483853f0a82 0x2004216855905a2)) (q (w 0x7da2d8c1ad0fce 0x9944a582d105b2 0x1340d685b10b06 0x204e429829a8b63) (w 0x220e18f85c90565 0x1334483c47f0b01 0x1f2c4898774929f 0x116c4a786ff0f12))) (q (q (w 0x15141a381d10b02 0x133447d84cd0492 0x1e2247dc4cd1212 0x1f2c3ba83151226) (w 0x160422d8429108a 0x15641fe85450b06 0x13341a381d111f6 0x24e43bf43fd8492)) (q (w 0x150c3e4854507b2 0x1e5c1a383530fb2 0x16c41fe81d10e1a 0x156247dc4cd0492) (w 0x230c10349098852 0x149c486826d071e 0x1af42f583d10a5a 0x6dc060829f0c0e)))) (q (q (q (w 0x150c2ab87ed0f92 0x2424400853f0a82 0x7bc3b585450efe 0xff438687e711f6) (w 0x92426681d10b62 0x16c623c849887fb 0xff4124859d0fcd 0x230e19783ec8c0f)) (q (w 0x181a47dc93d0641 0xc821fec3fd0b22 0x63c4aa460782fe 0x24f6168895a9273) (w 0x253e14e85390971 0xe36296838d0a51 0x15fe26385310afd 0xd9a4aac08d0139))) (q (q (w 0x1b2a4adc41107a2 0x1afc33e49638d5e 0x11bc1ff467d8ada 0x259608a84048d7f) (w 0xb0a4b3c47f0b09 0x21f24b4c04b009a 0x132a4b5c5070a12 0x11409d496d8a6e)) (q (w 0x19c434584ca92df 0xfdc15a865d0a72 0x19761e284a0856b 0x1b12327c64f096d) (w 0x258c343468b90ae 0x1a2635286888d8b 0x127a42bc3bf093d 0x43c45c496388f2)))))) (q (q (q (q (q (w 0x1a0e48b86829173 0x19fa48bc0731199 0x9c09b467f8d4a 0x16742ac49718276) (w 0xbe407482c092e7 0x25de1a384d492eb 0x25b41fb497983a2 0x25ee204840292db)) (q (w 0x25f601380290549 0x1352130c261110d 0xf442964887808e 0x16b62d6800092ff) (w 0x5ea4c0c1f50585 0x22c04e4983811a 0xc4e189889a930b 0x226e16082650585))) (q (q (w 0x13224c3c8690af9 0x11dc20149898946 0x18b6317862c9317 0xc4415e826702f5) (w 0x263e18982c0931b 0xec24c8c3d7013d 0x1abc3434993811e 0x1abe15388b88d0f)) (q (w 0x21aa45cc55b0af1 0xbe42c2499586ae 0x23843194997855e 0x1612470c33706ea) (w 0x146a4ccc23b061e 0xcb41ae451b89da 0xd16195834486bb 0x7ea0fbc1ad03ed)))) (q (q (q (w 0x6b40fc41fb835a 0x140e275850283f3 0x73a0e6c1ab0399 0x13b445641cf8356) (w 0x24b629f892c915b 0x2422130c1ab04c1 0x138c27b499b8b3a 0x13d627184f489ef)) (q (w 0x79a0f1c1a503c5 0x6940f241e7834a 0xcde191833683cb 0x143a1a6c3250699) (w 0xc8c19a450f89ca 0x1436272850c866b 0x22aa252c4e70949 0x13944b548ab80d2))) (q (q (w 0x16ae2d5800092d7 0x22d1c5a30001 0x170c05340018b52 0x29e2e280a68b53) (w 0x8aa2e1c5f30455 0x17e411545c58bea 0x9162ff82448457 0xb922f9c61d05c9)) (q (w 0x18f41ba42e58c3e 0x17e631f83748beb 0xdd22ffc64306e9 0x191c1ba461d8c8a) (w 0x187e33a84a486eb 0x14f2252c6770949 0x1aac29e463d8d52 0x18fe35a85668a7b))))) (q (q (q (q (w 0x16a22b3c6b70acd 0x1b1c2f945a98d8e 0xb9635e82e48be7 0x91231ec6bd0c79) (w 0x19c42eb42458d4a 0x29e31780a68baf 0x17d22e1c6b10b85 0x1acc2d145f58d62)) (q (w 0x171635985c48b47 0x187a2fcc6b30bf1 0x1ab42de461f8d66 0x18be35686328b7b) (w 0x1a42319c6ad0c71 0x1a7c00046398d5a 0x8ae34f822a8003 0x18d22ffc69f0bfd))) (q (q (w 0x199c2d546358cce 0x1876333861c8b57 0x179a2f0c6230bc1 0x188c2df45e78c46) (w 0x188e3d580148b7f 0x521bdc37b0029 0xcb400a432b8656 0xde61bc8014865b)) (q (w 0x521bec37d0029 0x1e9400a46438ebe 0x191e3cd80148c8b 0x52333c7b30029) (w 0x1e7c00a46718f6e 0x19de3c180148ceb 0x52348c7a70029 0x1e8c00a469f8df2)))) (q (q (q (w 0x1aa63b880148d4b 0x52355c6db0029 0x4c1bf40158e32 0x26004837e8027) (w 0x188a007c00f06fd 0x6a4252437f8e9e 0x187e0d4861e894b 0x1912311c7310c85)) (q (w 0x1cf432346438e92 0x191e3ab86668c8b 0x19d2333c75b0ce1 0x1ce433b46718e82) (w 0x19de3a686908ceb 0x1a92348c6ef0d3d 0x1cd4354469f8e8a 0x1aa636a86aa8d4b))) (q (q (w 0x253a00ac70f0029 0x221414c46ab836e 0x19c4ca46ad836e 0xa3c146860e8d63) (w 0xa7c14d81b50d67 0x222433d86ac8d6b 0x3c00987ae8d5b 0x1eba35bc7f90012)) (q (w 0xaba35ec10b0202 0x1b5636786c78c36 0x22ac1108247039d 0xe1c43e46db83e2) (w 0x12e425d84e30482 0x1c3e1df84968df3 0x134238cc82d101d 0x1ce6288873183de)))))))) (q (q (q (q (q (q (q (w 0xcd23a7c89d0531 0xf6c46d475f8c62 0x229c14d477187ba 0x183a3c1c8890c9a) (w 0xd7a0eac1d503b6 0x29409f479b81d6 0x1e7e0ec8988814b 0x1e8e00085cb01f9)) (q (w 0x23923d2c2910c1d 0x44c05647a78906 0xaba056c0cf0286 0x1ece07587ab8526) (w 0x199a3dbc34f1035 0x206e4008009001e 0x2216040806f013d 0x1d1a44ec0631309))) (q (q (w 0x229e0d181a90972 0x101a3cdc0ef0f35 0x15b43fd48ab8232 0x10024a7c4e309d2) (w 0x22743d749858912 0x4643d7489d910a 0x95c2bc41198226 0x1a5c27b499584aa)) (q (w 0x9044cec4e30bea 0xedc2fa8648933f 0x192612084f6876f 0x8419a85ad0c6d) (w 0x16342c046378646 0x268e18a85849343 0x269612a82530565 0x26224d3c03f0995)))) (q (q (q (w 0x4a24d4c25704a6 0x131a4d5c057017e 0x269a4d6c39d0742 0xe244cf49a7807a) (w 0x13a42728576933f 0xbf42b1857a935f 0x26ce1c484b69363 0x15da4dac353099d)) (q (w 0x26de23284930736 0x1a9a4dcc2fd0635 0xcaa4ddc56b095a 0x7c10549bd8066) (w 0x27062058862937f 0x83a4e1c5d70245 0x135a2eac1290baa 0x14c44db44d78a22))) (q (q (w 0x6ae0d589bc938b 0x15e24dec11b0589 0xf0c04d49c78ac6 0xd641d849c9811e) (w 0x122404783c30a26 0x272e009832c8763 0x273630e869909e9 0x17ea351c6a30a19)) (q (w 0x13424e7c26f04e6 0x19c24e8c51503e6 0x1f4c0098009001e 0x26e631689b88fa7) (w 0x274e31288330af5 0xc2244ec1911139 0x17b410643098c42 0x144426745ed863e))))) (q (q (q (q (w 0xd5408e84048c43 0xf1c19c836693ab 0x101424080430d6e 0x275e1aa87b707fe) (w 0xc6a4ecc62d0635 0x26c443e49d393a6 0x174c314831a9363 0x277649d812893b7)) (q (w 0x26aa4c3c987063d 0x1a0c10649df8bb2 0x1e7c1cf84ca841b 0x27860ec84a309b2) (w 0x278e1dd83c70d6d 0xc7a4f2c9db024d 0x14442c049e793ba 0xc6a4f5c59113d3))) (q (q (w 0x117c320430d861a 0x21cc2f4445f88ca 0x2004009881a90e7 0x27b624587c89037) (w 0x132a4f7c6cf0af9 0x136425181d9041a 0x27c608d8854841b 0x19b6094866d0925)) (q (w 0x272a4f9c4470f29 0x26a4e5c34f06aa 0x207c15749f584fe 0xcf41b749f78c4a) (w 0x211c19049f98792 0xe2c1a2836a908f 0x133c13481f693f7 0x174c49041f789aa)))) (q (q (q (w 0x120e24183fe9243 0xdb2037c06f13f1 0xd924fcc06307aa 0xd924fec36d0056) (w 0x207c15949ff868a 0x280e0c888849403 0x15da502c04306cd 0x2140ad4a078ab6)) (q (w 0x9fc046809a9413 0x146418b85829417 0x26b64d68492941b 0x283e17f81df0559) (w 0x16ac3cd81e10561 0x131a508c5fb0bee 0x26b64d6839b0732 0x9604e80250135))) (q (q (w 0xafa04dc2750641 0x12041ff4a1383d2 0x133c1fe84d0942b 0x108c2ac4a178aea) (w 0x215e23e88569433 0xd7250dc63d0d91 0x36409e4a1d8752 0x1144434a1f80e6)) (q (w 0xb0c0228138910f 0x288e29983f49443 0x13413484cd03f1 0x2896087840484d3) (w 0x4ea513c5910ab1 0x17c0ca8a29820a 0x167c31883369457 0x133c12484d08c63)))))) (q (q (q (q (q (w 0x28be188893c945b 0xaf2518c347127d 0xf442974a3383a2 0x1b163628578946b) (w 0x1e92327c64f07d5 0xacc15787b303be 0x28de1e8849e8f4b 0x3cc1fb4a398822)) (q (w 0x28f6145829a9477 0x23324e1c9c30c19 0x62c09148cd80e2 0x29062ce849a947f) (w 0x20b2521c59d092d 0xa6a522c4630602 0x104424b4a479122 0xcfc1f64a4987a2))) (q (q (w 0x66424c40e181c2 0x29361eb849c9497 0x22a21a8c351099d 0x30c14d48a98b2a) (w 0x145c2468586949f 0x27fe4fe89fe94a3 0x64c529c3d10931 0x1b1c32f4a5588f2)) (q (w 0x295e03981348d8f 0x101252cc5b70d01 0x65445f4a5b869e 0x1a9c302829a917f) (w 0x2196209886494bb 0xc7a52fc9f70635 0xd4c1c54a6184ee 0x16bc366895e8717)))) (q (q (q (w 0x2996180857894c7 0xc9c19280f307f5 0x299e23c879c87f7 0x87a534c199093d) (w 0x105c2024a6b850e 0x1ec2536c4d50092 0x150c29f8799088e 0x29c60c9849a94df)) (q (w 0xaba539c45b12bd 0x29de1458a758602 0xc8c19380c107d5 0x1a3430d88c494f3) (w 0xd141dd836e918b 0x29f6145863c94f7 0x126253fc17f0635 0xf4424e4a818796))) (q (q (w 0x2a160cb84a09507 0x1262543c17f0245 0x291c1f54a8988fa 0x1dbe2a2876e948f) (w 0x1b1a542c59d1509 0x299c14583fb01e6 0x1bdc23f87b50602 0x2a1424b845b0f02)) (q (w 0x1eb43b787ad0b3a 0x1dbe0798a7687f7 0xfea3c0c47f14d1 0xfee3d6842907a2) (w 0x299e0d788890531 0x7da4f7c61b13dd 0x15f2534c35314da 0x111c3d0484d909a))))) (q (q (q (q (w 0xfee29f87b107f6 0xfee1fd85430f31 0x29b61e78085013d 0x14b2542c9290249) (w 0x16345064a8b8776 0xfee1fd87ac951b 0x882547c3d106dd 0x19c09d4a9183de)) (q (w 0x42c5104a938216 0x2a560ce81369443 0x1eb254bc3150589 0x10b44b94a6f94de) (w 0xfec54dc2d11533 0xdba537ca6f0f42 0x29bc3d64a9d80fa 0x2a7e0cb813694df))) (q (q (w 0xae01580310271 0x4ea550c0471449 0xe3c1a24aa380fa 0x209a552c36513fa) (w 0x20bc1584aa78182 0x32406986449553 0x2ab604281549557 0xac417d80a30c1d)) (q (w 0x2362307c2ad141e 0xc042ad88c90922 0x2ac61a4893e955f 0xbbc28a827d0a51) (w 0x11c1ae4ab38ae6 0x2ad61b2836f0756 0x2ade1c4843506e9 0x2ae6112825f0441)))) (q (q (q (w 0x131c265825b03c5 0x2aee167855883c7 0x16b24c9c3bd1325 0x3a55ec0b7018a) (w 0x160a55fc3b9078a 0x20bc1574ac18626 0x2b0e40e881f01e6 0xa6a173c2e70475)) (q (w 0x1e409946b38d66 0xc0423188b6958b 0x68c0d38298958f 0x240639989011593) (w 0x48a565c1ef057d 0x9dc4f349db93b6 0xbe449e49e780b2 0x7b408582c2959b))) (q (q (w 0x2b4603e8224959f 0x2b4e1eb81a10139 0x4a2433c86707e9 0x3cc1584ad580b2) (w 0x2b66288858295af 0x2b6e18086150af1 0x2b5e0d381a515ad 0x2b762ad84630aed)) (q (w 0x2b2256fc5450ea1 0x2b8656f87331112 0x1d42545c5171515 0x1d62571c73b0a86) (w 0x111c5714ae591ee 0x285e2888a1695cf 0x1ccc0d2859115c9 0xbe44b34ae595be))))))) (q (q (q (q (q (q (w 0x1d0c47b88eb0eb2 0x1ccc0d28ae515ce 0x184a572c75115be 0x1d42570cae515c2) (w 0x2576570873712ba 0x1674570c4470e85 0x2574571875115cb 0x21dc4298ad692bb)) (q (w 0x2b8c56f87330346 0x1d2a0d1c95d0dda 0x15ac45384d9142e 0x1a9c33f855b0eb2) (w 0x69c49886050c16 0x1d1c56f87330352 0xb3c4cd8ae0834f 0xf642a081a70e5e))) (q (q (w 0x1cdc571895d0dda 0x21d20d1c7510346 0x10ac46341a78856 0x1cbe03e81328353) (w 0x1d1e1a383b306c9 0x1d440d1853f0ea9 0x1d2e1a388e28347 0x1a32453c0af1185)) (q (w 0x1f409a48c38b6e 0xe6429988e2918f 0x2b7c4804931936e 0x161423b8ae09203) (w 0x68c39f890105f2 0x14fc3aa85430e76 0xbe415987369203 0x15642c280e90572)))) (q (q (q (w 0x69420984771316 0x20c20d2c1a30e7e 0x62c37687378836 0x207c0d287431202) (w 0x2b7c3998ac90c0a 0x6962c881a30e7e 0x1bb651a88c10941 0x13bc3a1841307a2)) (q (w 0x189c361856d088e 0x1cfc56488890b6e 0x1ccc2a1873b0346 0x6943ac855b15be) (w 0x1d54572853f0eaa 0x68e2a1853f0e76 0x15ca0d2c1091291 0xf2c297473389fe))) (q (q (w 0x68c3a8473b89fa 0x1bde53786f68347 0x187a252c3290949 0x29e437b43298652) (w 0x1cfe2c68ad88c3f 0xe2a358c42b0d61 0x67c556438b882e 0x1d462718ab68e87)) (q (w 0x275a36dc0030db5 0x61c4f347558816 0x1e7e26c879e8eb3 0x27ea36dc0690db5) (w 0x1b92460c36b0062 0x1eba480c76700f6 0x5624a4c76700d2 0x11141ba43918722))))) (q (q (q (q (w 0x128c476495d8872 0x275e2db829891db 0x21cc10449e78516 0x76426c89a904ba) (w 0x28c2d5425d8f3e 0x12ec1588021134e 0x222433d881f053a 0xfec14585eb0bd2)) (q (w 0x13640db84a3054e 0x14f22f4c1a303b2 0x16ac19a855d07ba 0x1be400e83870c92) (w 0x279c34084bb0972 0x17a410582090076 0x17ec2e186350d2e 0x132c4f082a707f6))) (q (q (w 0x97425181d909b2 0x1e7c27281b70516 0xf8c29e425d8346 0x1dc429e43e38aca) (w 0x2674317855f066a 0xcd60d183870c82 0x14f42cf83db0ebd 0x97419a856507c6)) (q (w 0x12ec25c83870482 0xa9c1fd89e70d02 0x8243cf84e513c2 0x1364265820b0076) (w 0xcd60d184a303b2 0x82a1edc1bf0539 0x18c20edc1db00a6 0x224414f43e38346)))) (q (q (q (w 0x207c40e8aa88abb 0x17a61e984a08acb 0x17ae14e8a590975 0x48c317c829101d) (w 0x1be647484c88c63 0x1e7e1e8841d092d 0x20a603281ed0441 0x2e005800301cd)) (q (w 0xfcc076834911b5 0x11b2073c1a3101e 0xac2236c5f90cca 0x4da2fcc0f50526) (w 0x22c2332c1030196 0xa2c5574873859a 0x1aae33d86aa9123 0xc6204dc1870135))) (q (q (w 0x236e180828b13ee 0x55c135824f05cd 0x5d60bb817502aa 0xabc156803d01f5) (w 0x93e089840281f7 0xd4c35f426b88f2 0x1584233857685cf 0x119c234887c8d7f)) (q (w 0xa3440b48e98346 0xf341e080089353 0xf362c789a28783 0x23f21c1c3830925) (w 0x68c4b548fd8346 0x1ad60d186b492d7 0x167a0eac1a303a9 0x68c000459f8346)))))) (q (q (q (q (q (w 0x168e0d185a28003 0x16b23b8c1a30ee1 0x68c1af45ad8346 0x16ae0d185aa86bf) (w 0x17f22fdc1a30bf5 0x68c2fb45fd8346 0x170e0d185c28bef 0x8aa2e2c1a30b89)) (q (w 0x68c3d1422b8346 0x26c60d189b08f47 0x273a43ec1a310f9 0x68c31b49cf8346) (w 0x1e6e0d1879a8c6f 0x1e924f0c1a31421 0x68c30747a58346 0x1ace0d186b28c1f))) (q (q (w 0x1f520d1c1a31579 0x1bf2207c709081e 0x1036207840d084e 0x103e03281ed0445) (w 0x109e3dc841b0df5 0x1eba4f3c5970f8d 0xdd24fbc0c901a6 0x17940f24a118706)) (q (w 0x9d443e4a598b56 0x10342134a6f876e 0x109e0608902881b 0x29e63e681b70ec5) (w 0x13da4ecc9d90d9d 0x128c47684b9070e 0x91c2954387836e 0x167c2dd424d849a)))) (q (q (q (w 0x118c2be45bb80ba 0x2ab607986309553 0x4c004800f0d3d 0xf1c2934aaf8fc2) (w 0x16b41ba4ab789fa 0x2b2617d89ce957b 0xa7256bc1150805 0xa410e4ad9836e)) (q (w 0x2e438d4adf8446 0x226a571c0c115c3 0x168c07c4ae58592 0x8b411a82f481f3) (w 0x8ae1158308846b 0xbd60f8835b09a9 0xc26230845d0c81 0xb021adc2570a19))) (q (q (w 0x10941f64ae7859e 0xaba574c33f01b6 0xd32575c28b01e6 0x4f2576c6410c66) (w 0x23aa577c13b0152 0x6dc14f4af183b2 0x1596079856495e7 0x16ce16283470b65)) (q (w 0x2bd6158853b1475 0xfd257bc0d30265 0x1244b74af981ea 0x16741eb852692df) (w 0x13b45168afb8fc2 0x8c414487f909d6 0x29141fc4afd846e 0x28b43fc4aff88c6))))) (q (q (q (q (w 0x266a580c4ed0fc2 0x13b43fc84d10426 0x20ea57ecb0115fa 0x1f42158b01820e) (w 0x5b60b681569607 0x150c3fe84470f85 0x241a582c7f90a7e 0x13b458287e10b26)) (q (w 0xb40ab49078ff2 0x11541bf872702b2 0x44408b816102d2 0xb0c3fe82f70f86) (w 0x14fc2a28543057e 0xb611c8231059e 0x20640b4c8610631 0x8e613685450ef2))) (q (q (w 0x8e417bc5430f85 0x200401687910602 0x1d42016c7f9120e 0x15b40f085070346) (w 0x23ac2bc875d0536 0x207c41988891046 0xa2c18c86250c4e 0xb0a11cc55b0602)) (q (w 0x1de21bfc2d9020e 0x14fc2a287fd0472 0x2bf43f7826d0f52 0x150c3e1837f0f22) (w 0x20043fc802d0e0e 0x1e41b6402d920e 0xa3414781d486ff 0x1c1e22387e083ab)))) (q (q (q (w 0xf5c393c7fd0f86 0x1554293853f0a86 0x8c414484eb09da 0x150c3934555846e) (w 0x1564393c53f0b3a 0x149a2aac02d0aaa 0x111c3fe475d87aa 0x1f0c29385970ef3)) (q (w 0x13ac276842307aa 0x155411b82310512 0x13ac2768afb005a 0x8dc118802d0512) (w 0x3dc4b6402d8ff2 0x62c18f45558696 0x1ea618a89668f23 0x1c1a3f7c1090801))) (q (q (w 0x150c3fe87c30852 0x1fe42ac87f90a7e 0x1fe4393802d0426 0x13ac276875c805b) (w 0x8c401682370512 0x165c3bc87e0805b 0xbdc3fc802d0b3a 0x1a0c4c4402d8ff2)) (q (w 0xb4294421391e6 0x15f2016c4eb09da 0xc04522882f0daa 0x39a118c46301e6) (w 0xb211bc3eb0666 0x74447b402d8e4e 0x20bc26288d885ef 0x8c42318a4515fe))))))))) (q (q (q (q (q (q (q (q (w 0xaa275c0f30602 0x20bc36a44ed820e 0xc04079895f105a 0x1b5642982988d07) (w 0xa62383c28b15e2 0xa3414c4727836e 0x119428385768ebb 0x11e420484988ef3)) (q (w 0x170e2e186968813 0x83a3e1c4c50415 0x23e20d9c1b304e6 0xccc25d47e18222) (w 0x11a41ba41b98372 0x16c620885b08ffb 0x20062fb81d706bd 0x20b607680f10b59))) (q (q (w 0xc6a479c55f0ad9 0x107424c48f98316 0xec01c8af4920f 0xbf42fd496d81e6) (w 0x14c42644af58606 0x2bde0388af68a63 0x7fe18c81ff11d5 0x172a2aac1e10aa9)) (q (w 0xd9a000c0fb0002 0x34c45f40fb8766 0x172e0c68a6086cf 0x492016c02d0ff1) (w 0xbaa3fcc05301e2 0x11fc1e642eb8616 0x29861a583f6879b 0x26ca57dc82d0b5a)))) (q (q (q (w 0xe7c50349b38662 0x17257ec46907e6 0x198422c405d830e 0x22c1ae46618bfe) (w 0xeb61b4809d075a 0xdac1b483d10861 0x11641b9834c95ff 0x20b40bf863b0cc6)) (q (w 0x13c092812901e2 0x4841f7834715fe 0x1166279856c86e7 0x82c107825303cd) (w 0x83e416895c83cf 0xf8a31dc32307c5 0x741f14663870a 0xe7400e88e087c7))) (q (q (w 0x203c21a83f7024a 0x2c161ec83eb070a 0x119c234845106e9 0x2c260dd829e960f) (w 0x69a02ec03b00b9 0x2c360cb8b0b8b36 0x1352587c5951505 0x644df4b1183ea)) (q (w 0x13a427386a68033 0x13a60d8829e89cf 0x15ec1cf856106e9 0xe6424946a78afa) (w 0x2c4e0ce81a6937f 0x190258ac42b026d 0xfaa58bc451087e 0x166c58946638cc6))))) (q (q (q (q (w 0x2c6e0c98a829633 0x2c5608381971629 0x8ea3d5c0f50f55 0xb4412423b805a) (w 0xbbe01682ee904b 0x2432176c02d05d9 0xb4130490d805a 0xc4e016831284c3)) (q (w 0x263a4ccc02d1331 0xb4004498f805a 0x3e016800e8013 0x272a009c02d0025) (w 0xb456049cb805a 0x2ace0168ab29583 0xf0255fc02d157d 0xb40ba43c1805a))) (q (q (w 0x5d608b82bc805b 0x125a58ec2ff0bf5 0x4c3234b1f87a2 0xee455f80091643) (w 0xee440d4abf878a 0x1f4547481b878a 0x71427d84bc9647 0x24009862289f7)) (q (w 0x26665068998964b 0x78a506c4a30971 0x3c5904b27934e 0x10ac4634b218012) (w 0x2ca60ce81a8918f 0x2cae37f80c10ee9 0x2cb6215807d10d5 0x1bca591c42b1645)))) (q (q (q (w 0x2cbe05d86eb0186 0x2cc60c781970e3d 0x1cba599c2ef0ae5 0x10ac41d4b35831e) (w 0x2cde14382229077 0x11b259cc0e910a9 0x2cee21a844708a2 0x49a59ec193165d)) (q (w 0x34c34f4b3f80a2 0xa0c11d4b418192 0xc2c11d4b4384fa 0x13c07d4b458622) (w 0x160207dc1290926 0xeae1ae83a90756 0x147628e85191665 0x27c0ad827b05dd))) (q (q (w 0xeb213dc3c9010a 0x15ca1d6c885068a 0xa0c27f82250496 0x2cce4c7824b8b1a) (w 0xd7a016c1430059 0x8c3314b478666 0x2d2e0dd82989693 0xb2592c00f1649)) (q (w 0x96c0f2402d81fe 0x2d362158a9283cb 0x72c1768b451425 0x45c34f4a139016) (w 0x2fc2d64b4f8222 0x440164b518166 0x20ee03e883a805b 0x2d4e33d84a31365)))))) (q (q (q (q (q (w 0xc625aac2430531 0x12721adc57906b6 0x8ea5abc59b077e 0x2c0a5accb450b6a) (w 0x265418c4b5b859a 0x50c5a2817696bb 0x98c55b4b5f89f6 0x9825b0c2ef0e76)) (q (w 0x67446342618616 0x23ac0f2857c96c7 0x2ca606a8b2883cb 0x1d4a54fc107153d) (w 0x1dd239ac7350a8a 0x1eba5b2c7e30a8a 0xb025b3c1170222 0xa940e08b69968a))) (q (q (w 0x15145b3898d05da 0x266c3bd4b6b9426 0x2dae0c98b6a96db 0x226c16082ed02d9) (w 0x64c5098b6b16ce 0x111c3f1416d8e6a 0x152c401816d0e6b 0x226e223887882db)) (q (w 0xb0a330c3850cc1 0x37c3d781ed16ce 0x20e20b6c16d019e 0x15140b6872908aa) (w 0x284e223877482db 0x5b43bd88791336 0x2a8e2178aa282db 0x268a5b5c45510f1)))) (q (q (q (w 0x2dac3894b6f88b6 0xb3c163877a96d7 0x47a0b6c16d058f 0xa9411080a90086) (w 0xbb413e821c96e3 0x88a150c7530542 0x2ac5b9cb431292 0x2dd63a981fd028a)) (q (w 0x55a5bbc07b166d 0x202c5b882a316ea 0xa8659481930542 0x7ec133826502f1) (w 0x15e41a38505099e 0x2ac2d786cf07ee 0xacc08f86190c36 0x116c15081d10092))) (q (q (w 0x2ca40c987090d06 0x3a42ad83ef07b2 0x1ca2024c7930602 0x12602482a188aa) (w 0x2dc607f81050f5d 0x298e2318a63101d 0x13c480818713c9 0x7f4176827d0446)) (q (w 0xe441a249e58ea6 0x298c02487e28723 0x1260b6879301d2 0x5ea5bac51509a1) (w 0xbb44f2826704ca 0x50c5b942678ea6 0x27963a981fd028a 0xa9411080cf1291))))) (q (q (q (q (w 0x55a5b9c80b03fa 0x2794151c1930546 0x116c1338b731016 0x2ca438480f30d06) (w 0x27963c983010326 0x2d441498b4707d5 0xf64251834b0c7a 0xa8c1524b478c9a)) (q (w 0x7c43d780cf0286 0x19041fb8b470fe2 0x18642288b070b5e 0x27940e882b30c26) (w 0x119c23482671016 0x1c24079868308b6 0xfec1ec81931652 0x99e3c983010ab6))) (q (q (w 0x3cc38480d51669 0x1e4c13387e314c6 0x126150804902da 0x99e0c9847f161d) (w 0x209a024c049100a 0xa8e1ec83eb1252 0x5ec0a180910f5d 0x33c45e409182ee)) (q (w 0xa8402487349017 0xc76138831c8093 0x2d5a413c47d0d6d 0x121435b492988fa) (w 0x118c522880e93cb 0x126024883894c7 0x19342eb85af1609 0x1fa2582c6130c32)))) (q (q (q (w 0x1fa2024c0490a9e 0x3fc33a4b298a8e 0xdd42aa85ac966b 0xbb41524b479012) (w 0xddc53d4b5781aa 0x1225b9c35d14f7 0x184c15740498a8a 0x49402e8a3a96f3)) (q (w 0x3cc2eb85af0246 0xd2c0f082b480bb 0xa4450d89c6856b 0xc0c40649c78ac6) (w 0x17430c87b29437 0x22945a347b38b5a 0x3cc5314b47903a 0x179c1a381e296f7))) (q (q (w 0xcbc1d9895d06d2 0x19a41f58493135a 0x196c40e864d0d12 0x6f44ce41e38cae) (w 0x39c19988990c9e 0x118c22281e31562 0x128c0c583d90872 0x78e27988e8837b)) (q (w 0x1df4509804916d9 0x1243bd853f0092 0xfac00d8a848093 0x2d443d983331132) (w 0x114458b83750b7a 0xf6407982b50946 0x1c6423384690bcf 0x20e4384830101e6))))))) (q (q (q (q (q (q (w 0x1e4c0fe82d307f6 0x1ece02482d502da 0x143431281dd1401 0xd6e180857906b6) (w 0x235415980411475 0xd6c36786cb0c36 0x1c6423483d916a2 0xd6e2ad80f30602)) (q (w 0x49451d896d0699 0x192c30d85d9103a 0xf641ad83eb0ca6 0x3cc180871908d2) (w 0x15e412d850c86b7 0x17430c86cd0566 0x1a841ad833307d2 0xdd430e85bd0c66))) (q (q (w 0xf642ad8451162e 0xc0438c846708d2 0x1c2441c805d81e6 0xb4c16a87930f66) (w 0x5b41fd804903fa 0x14364b6812486b7 0x12416a835b0fd1 0x2fc27987a486b7)) (q (w 0x193433d83eb096e 0x28ec32f86570c36 0xf6415a85e70692 0x16f6251843f01e6) (w 0x1e963f182670541 0xd6c41c82d5100a 0xb5441b84470092 0x2404535435b8092)))) (q (q (q (w 0x1fc23d9c1fd0dca 0x2484093483789a6 0xd6e2a7835a9243 0x116c23f86830efd) (w 0x61c36b83d30932 0x29c438946d782fa 0x1dec3ba842908aa 0x1dec3ba859d08b6)) (q (w 0xe452c471386b6 0xc7c09382b3134a 0x197c31285cf0c36 0x1b5c389880f1586) (w 0x2fc1f485bd0852 0x1bcc07983fb0166 0x5b43b681fd05a6 0xd6c3ba80490ef6))) (q (q (w 0x179c02e846c8073 0x1b5c49a8aad073a 0x114421f80390852 0x7f416986f307f6) (w 0x1243bd816d0eda 0x21e41ad87770eea 0x259a01cc35b0ef6 0xbe4180877f0b26)) (q (w 0x1dec0b6876d0072 0x1dec2a0835b0eea 0xd6c3bd889b06b6 0x1a24366857e8073) (w 0x141c1f9865b0b5e 0x1eba024c34908d2 0x64c587405d8196 0x13e419d84bc82db))))) (q (q (q (q (w 0x11c423d86b686b7 0x11ee24689e488e3 0x12ea246c30f1685 0x19ec31e83eb052e) (w 0x6fc44a42978c9a 0x11a457d87508977 0x6fc4dd880f051e 0x226432786570c96)) (q (w 0x156c1ec829707d6 0x25222bfc0c10946 0xd1c0508aff00ea 0x7f41f783f715f6) (w 0x15b22dec7090f5a 0x208c2f3c29f096a 0x193e32f86570b6e 0x193c40785bd0ff9))) (q (q (w 0x10fc2bf832f0666 0xf9438480c108a2 0x156c01c87ad07b2 0x4f40188b708b7b) (w 0x1f40cb8b231076 0x196e24785bd1086 0x20b436bc7fd01cd 0x114444c843f037e)) (q (w 0x269c41d87090182 0xf6414b86570d0a 0x20142ad80390f5a 0x1b5a14bc0e90946) (w 0x3c4416864f087e 0xcc459187090182 0x196c14b832f0666 0x156c3d6803907b2)))) (q (q (q (w 0xc41964297900a 0x2cb4591813d15de 0x123c421807d032e 0x11a401d8aec8063) (w 0x195c092880f07ee 0x1e0a32dc3d90ba2 0x196c44488230bce 0x179e0608451087e)) (q (w 0x1d4c3d680310e12 0x22c43c940318ab6 0x3a441d870901e6 0xa5c3f886db0062) (w 0x20143f48039052a 0x2d7214bc5950063 0x6fc35986d78606 0x194c2db829f1612))) (q (q (w 0xaba379c6270d92 0xa2c180834711de 0x179a389c88b165a 0xf6438987090b7a) (w 0x16f62ad80390f5a 0xa2c19780af148d 0x222c591819d118e 0xfac3c186f28bcf)) (q (w 0xd1c42c87f08de7 0x11a4389c3f301ce 0xccc327882d06ea 0x3c4228843f0de6) (w 0x179c38482df0182 0x115439485bd01d2 0x156c3d6829507b2 0xa5c01c8595100a)))))) (q (q (q (q (q (w 0x2dc409d42978fd2 0x210c03e819d119a 0x2ce43c942df891e 0xa5e14b88028edb) (w 0x11443c1857f0cb5 0x214c575457f887e 0xfca32dc3011032 0x195c5304777868e)) (q (w 0x3041ec87830de6 0xdbc1d1835c8eff 0x141426943a386d6 0xa5e2ce82968ffb) (w 0x12f2421c04b0c8d 0x7241a082250a46 0x61c37244bd80ea 0x9b414388fb0a47))) (q (q (w 0x7141b188b290a7 0x12544c68b5909f6 0x22c41ae489b8326 0xcec547836500d2) (w 0x1264239847d0d6e 0xf4425e8b671136 0xfbc22a87290326 0x226e4018753052e)) (q (w 0x87a459c5951009 0x2d9c42980750392 0xb3438480e90576 0xadc2d087ae918f) (w 0xa0c5ac42b783da 0x2d7c4a445a184fa 0x7f415b821f06c6 0x2d6215bc7530b42)))) (q (q (q (w 0xd0410f84fb03d2 0x1d4c2d082b700ea 0x16860a187ae856f 0x7145a2809116b1) (w 0x1d4c24a82b70392 0x86454740918326 0x11f435b833b06b6 0x231c048849908e6)) (q (w 0xa6a048c3d10326 0x24439441c5905e 0xb3438480c108aa 0xe440182971136) (w 0x12942aa81a28123 0x1a242d7861d0536 0x2224583863d08a2 0x185c30c846908ce))) (q (q (w 0xc0415787190c26 0x86614583d90ab6 0x1eb425380e91166 0x200c04880390f26) (w 0x179c16f42b7852e 0xf6410c80f30e12 0x115439487ad094e 0x200c04880390f26)) (q (w 0x24645982b7052e 0x2b9a14bc4550e29 0x167404842b7968a 0xd0454883a28123) (w 0xb3435e810b0392 0x2d8c394410b80fa 0x2cd20e4c0af0186 0x1cd440142df820a))))) (q (q (q (q (w 0x299c11243418122 0x236c157826d0c26 0x1a7c145830100e2 0x3fc22387890fce) (w 0xe42c88107020a 0xd0404880e905b2 0x4ec22a8b30892b 0xb64090884500fa)) (q (w 0x12b42b644a5888e 0x2224411863d0532 0x12542528340895b 0x61c4e1829e892b) (w 0xf5411286df035e 0xfdc1a383690a4a 0x15fc03a832f0c9e 0xf643f3855b169e))) (q (q (w 0xb3c01c80910f42 0xd042c880e90682 0x15563628988894b 0xbe45a2823d12d6) (w 0xa3416182c103a2 0x156c3ee84a314ba 0x1d143d087e71162 0x12942c8857f859e)) (q (w 0xd0421f845107b2 0x2cea252c0390122 0x28ec18085e7873a 0x207c40e8aeb101e) (w 0x1e2407988190c0a 0x1e843ed86ff094a 0x24414a83d91656 0x125622384950072)))) (q (q (q (w 0x210a252c18f1545 0x24e405488c101a6 0x1cac1f2807d085e 0x112439584a50892) (w 0xb6424a80910fca 0x118c46e44a58682 0xe406080e90c62 0x1f94252870b0316)) (q (w 0x1b161a08091092a 0x173c326881d046d 0x6f402781290ba2 0xf6421c81fd088a) (w 0x304231863101e2 0x1fcc0dec18b0072 0x1fac3d888071162 0x12543f284a50e16))) (q (q (w 0xd0416782a70122 0xb3c36288550d8a 0x2c2443e42378682 0x1b1617d82ff1112) (w 0x20842e88385073a 0x2a9c1518935155a 0x1ec411b879501e6 0xe406084390fd6)) (q (w 0x1f94252870b0316 0xd042a08091092a 0x7ee12f81fa8123 0x21f211bc1d10561) (w 0x13d21a0c451087e 0x12b430944958b86 0x156c1ec8219055e 0x21d210cc3010516)))))))) (q (q (q (q (q (q (q (w 0x1ca40ce8091108a 0x1c243f1880308aa 0xc3e18785b4894b 0x1292256c3bf0d6d) (w 0x148a252c803088e 0x2d9c3188853004a 0x148e22d80e902de 0x1bcc32783330e25)) (q (w 0x129c01885bd01e2 0x10fc228855b0f5a 0x2a0c22d86830f26 0xf6422a87290326) (w 0xc601c80c1100a 0x2d1410b82110579 0xd6c27c84fb146a 0x148c01887e90676))) (q (q (w 0x11f434186b70f26 0xf44541845b08e6 0x115439481930ea6 0x1e9401c80c1100a) (w 0x129440180910fc6 0x14ba018c803088e 0x9d44744211878e 0x23ec31882fd0606)) (q (w 0x277418d421793b6 0x1296167890888fb 0x2a6227dc0310122 0x3cc10c452385b2) (w 0x16d621488748433 0x28da2dec0310122 0x179c40745c38852 0x179e302881d1476)))) (q (q (q (w 0x1baa389c47f0b85 0xc4291819308aa 0x86439647358b7a 0x13ec1fd829708aa) (w 0x16f40c980390e6a 0x1e965528a3489f7 0x2a9c421c91b1031 0x5f43d48193052e)) (q (w 0xe42de84fb0e6a 0xd1c1b444fb8122 0x28ec1eb832f009e 0x16bc37383eb024a) (w 0x18640c3864d0bae 0xc0457588210c26 0x201c252879501e6 0x1c2c060809107b2))) (q (q (w 0x129601c80310a46 0x17442dec889149d 0x5f40c981230e56 0x1e5414580f30b86) (w 0x1c2c060847f0f52 0xe427d84a50a46 0x126a252c0310122 0x11fc53844fb908a)) (q (w 0x214e0a381548e6b 0x179e07983d90bcd 0x262244dc3151279 0x14140e8880f10a2) (w 0x160c15f80e908b6 0x160e18a88550b0a 0x2442ac84471089 0x20ba428c031059e))))) (q (q (q (q (w 0x5c3278afb160e 0x15fc0748b4f0efe 0x114452e828f087e 0x3041ec87e70ab6) (w 0x128c01c84470f42 0x24401882cf0b06 0x2d3c0e18b448aff 0x2a443a282cf1162)) (q (w 0x7bc42c82bf06c2 0x2442ac857f0fba 0x1f6c2238031059e 0x21440188541088e) (w 0x111c37f457f894a 0x193e0188091129a 0x1e2410c85e71031 0x129401c864f088e))) (q (q (w 0x1c2a10cc57f07f6 0x8640188091129a 0x160c0de88068aff 0x15fc3d884a50fca) (w 0x86404882cf054e 0x98411145838062 0x216415f83611522 0x2aec2c187f303de)) (q (w 0xc410c8091059e 0xe7422e86c48123 0x2ab441085d10662 0x3cc55382a3126a) (w 0x3043d880910f2a 0x1f942bf818b0072 0x1faa048c4a50432 0x86404882618a82)))) (q (q (q (w 0xd8411140318062 0x2af2048c1ef10b2 0x1c4a10cc34b0692 0xd1c3fe44a58326) (w 0x1ca42de86128aff 0x3a45b880d3055e 0xc040cb883b0352 0xe458187930516)) (q (w 0x32456787ae8b07 0x41c0c7872f15ee 0x1f8c22487290b7b 0xe42327c5830bcf) (w 0x2d0c0268369028a 0x89411082ef0a4a 0x207c17b43919572 0xa7414186050446))) (q (q (w 0x1ebc1c881af039e 0x1cbc57b80af0192 0xa2c53180e9031e 0x1124394864f0f26) (w 0xc401c829507ca 0x1f8c253807d0ea6 0x34c39442f78b06 0x65c5b88a4f0352)) (q (w 0xc0415786131112 0x3a408587930516 0x42e41d842b07de 0x12f435e8a630f25) (w 0x6a608580e90fc6 0xa74331802307d5 0x20da1c8c8890c9a 0x7441a38505098a)))))) (q (q (q (q (q (w 0xab425ec93f0afa 0xe4430986570d92 0x3d40c7872f015e 0xa2c1808a6301ee) (w 0x112439485e70f26 0x1f8c23187ad07b2 0x1fa40d487e90216 0xa6a085c03905ee)) (q (w 0x18fc17d82b50346 0x2d4c31e83750bfe 0xc42b483d91112 0x2de425180390516) (w 0xa6a0d4c0390516 0xe415ac28b1112 0xe462c6880485ef 0x42e38480310216))) (q (q (w 0x1f8a2c1c08f0139 0x12ea31ec0310b36 0x68c2d684bb8666 0xc423183908c7f) (w 0x18b418c43918c7a 0x79452c86cf04a6 0xf6447b895d0092 0x178c0d1830103fa)) (q (w 0x31453180f70b46 0x1a9a327c039016e 0x16bc367893f088a 0xc0432786190c36) (w 0xe453180f70346 0xc42c688050c9f 0x1c24445863d0f5a 0x203a331c3910216)))) (q (q (q (w 0x13140f246bd8d8e 0x2074419893f0afa 0x168c47b85e303cb 0x194c32581bf0c36) (w 0xc041ec83eb112a 0x1b1653180f501ee 0x261c0d7818d0f65 0x18142858253053a)) (q (w 0x23dc0e881e514b2 0x178c180828b03fa 0x184a0f2c7ad0b46 0xdd402481e5056a) (w 0x16b4198830107b2 0x7f401c86c50666 0x298c07a87ad01ee 0x12f447b40498872))) (q (q (w 0xad430986570d92 0xc42c688050602 0x1c2444580390c7a 0x42e33183910216) (w 0xf641f58333041d 0x16dc1ed820e83cb 0xad606081e50ca6 0x217c49f834701f5)) (q (w 0x1814306881d0bae 0xf641f5832f102e 0x4841f7848f0862 0xc42c6880507ca) (w 0xe4431e80c10316 0x24fa07dc0390216 0x207433583db937e 0xad407d864b0c9a))))) (q (q (q (q (w 0x163431888050f5a 0x18f40c583910062 0x3ee01c810b0182 0xbe425ec9d9124d) (w 0x6f43f881ef058a 0x201431880e901f6 0x1eb401885690b1a 0x18f40c58aad0f26)) (q (w 0xe408580c10722 0x198e0c5863081f7 0x1ddc1b646c78182 0x4a4249804f0766) (w 0x19342ec881d0cd6 0x123c21886530c96 0xf641f2812107de 0x3b41f147138182))) (q (q (w 0x1d1c249477781e2 0x176440e867307e6 0xf643bb81290b9e 0xfbc24784310f5a) (w 0xe1419783e50242 0x3040c5871307d6 0x18f407d86c707b2 0x3ee01c810b0722)) (q (w 0x42e394819d09f5 0x3ec1c8c19709f5 0x18f63f1845b0e12 0x1b1e0f0834b126d) (w 0x1b1c389c9e90fe1 0x1eb41ec895d0346 0x3ec4d187930516 0x118c40284610072)))) (q (q (q (w 0x186c4cb474788b6 0xa2c1ec83eb0ca6 0x201422d89a30f26 0x1dde01c80fb08c6) (w 0x159c0a080a70a79 0x6a436382fb06be 0xc42b483d90946 0x177c38980390516)) (q (w 0xccc184861d0bfe 0x11243a387770662 0x1e4c22e84610f5a 0x3ec23188051346) (w 0x1eb44ae40a788b6 0x29c07b80f50c7e 0x118440289a30f26 0xf6422d863d08c6))) (q (q (w 0x29e07d87ad0072 0x29dc3c9888b1605 0x2014407865f0c36 0xf3401841a98072) (w 0x1f8c38480a70352 0x1f8c422865c8acf 0x293c23f810a8c7b 0xa2c407865f0b6e)) (q (w 0xe40d485670f26 0x1f8c053870901f6 0x42c07481c88217 0x6a601c87090fc6) (w 0x72642b84730d6d 0x65c422863d14e2 0x23fa2b3c7e30e12 0x207441985ad0d4e))))))) (q (q (q (q (q (q (w 0x291c30283310666 0x3d42b38729149e 0x1e4c145830101ee 0xe41ec880516b6) (w 0x29c38480fb0f5a 0x42e0d4810b0fc6 0x13ea0d4c3cd0fc5 0x3ec085819708fe)) (q (w 0x1ca2085c7e30e12 0x16f227dc449031e 0x186c53b87931116 0x203c224865f0e52) (w 0x2cca2b3c039100a 0xb343a9807d020e 0x1fc231fc0310ace 0x3142d586c70e7e))) (q (q (w 0xa2c3d683d9016e 0x16dc5a585fb0536 0x197c17c82fb05fe 0x1e4c145880f0d7a) (w 0xc401c85670c7e 0xbfe08580a70e12 0x13ec397864f1115 0x201407487ad015e)) (q (w 0x16f402487928acf 0x18fe40284490e52 0x159c40280491115 0x12da024c5670c7e) (w 0x181433c8b4b09ee 0x12de14584a3168e 0x144427bcab708f5 0xfa425b456793d2)))) (q (q (q (w 0x15a41ec84450872 0xe406280b70062 0x1eb401885670fe2 0x2c7225bc69b01f6) (w 0x12dc024463f85f6 0x1cbc44580f70346 0xe43d680af01d2 0xe40618729031e)) (q (w 0x263c03e824a896f 0x92e3a987931116 0xbdc32b880912b9 0x12ec2d685670fe2) (w 0xf6412580f701ea 0x3ec3d680310072 0xbfc25b804901d2 0x12638480a70216))) (q (q (w 0x29e3f183910e11 0x2114053863d0391 0x29e3f18709032e 0x12601880491651) (w 0x42e3f485470061 0x22320e4c4fb0e5d 0x2a0c23986b716c2 0x92e0c987531252)) (q (w 0xbde3f180fb0062 0x26a457a831d0bf9 0x175c444862b1612 0xbfe0bf80c10ba2) (w 0x48c09480551059 0x114c1ba861d05fe 0x119c234817f0182 0x1b940cc8a4c863b))))) (q (q (q (q (w 0x1ca43d6845b063a 0xe460f782c4863b 0x2adc45a851b168a 0xf2c27e8573046a) (w 0x2a0c49484730d6e 0x251a11ac3cd0ea6 0x187441682ff00aa 0xbfe0bf845306ea)) (q (w 0x10dc0f4814d0475 0x146a0a6cb45058a 0x2adc39d827d0722 0x1adc239814c8723) (w 0x22d45a283cd0722 0xbfa0a6c75307a2 0x1b94220814d072e 0x18c407482350332))) (q (q (w 0xa541e68805063a 0x30407d87ad0062 0x1ca40bf80390fc6 0xb120a6c04905ee) (w 0x13fc55942f7968a 0x6f43f881ef05ee 0x15a4231863101d2 0x3ec3a987ad0062)) (q (w 0x5340c580390182 0x20920dec0490f26 0x11ec33180e909fa 0x6f440289a308b6) (w 0x30407d87530062 0x1e4c0a680390092 0xe462248728837b 0x5363c9814d037a)))) (q (q (q (w 0x19343c18b49053d 0x53408541bd9112 0x118c4d188048217 0xe74330414d88b6) (w 0x1adc15189350866 0x1b941e283b9030e 0x15a422d8a4d093a 0x1f8c0c9814f0f5a)) (q (w 0x197c2db88188547 0x2a9a219c0f3101e 0xa2c0bf8a4f1236 0x10cc06082a288a7) (w 0x28fa151c4530e52 0x3cc15184339086 0x30407d80310216 0x22c201cc0390092))) (q (q (w 0x14fc0184049859e 0x16b44ae40318072 0x3d407b83d90976 0x30421940fb94c6) (w 0x229419a410b81e6 0x12de48883f48867 0x24da27dc0f70d8d 0x134426781d1068e)) (q (w 0x19e42f884328c7b 0x128c0db84b90d02 0x62433744338516 0x19864448af28c9f) (w 0x21da29cc5391131 0x184c5828889036e 0x3040798aeb0cdf 0xa2c33782b08d7b)))))) (q (q (q (q (q (w 0x1414516466f81e6 0x1c4e2db829e8d8f 0xdd2397c933101d 0x304337473b88ce) (w 0x1cfe491823a8cdf 0x4923a3c4290f11 0xd5c3d747779236 0x34c09780c91182)) (q (w 0x75c25b412d825a 0x19c3d7412f81ee 0x1dfe03e889e83af 0x17bc34481b90669) (w 0x128c30986170cf6 0x1cfa33dc28b036e 0x19ba0f9c2c503e6 0x246c14f466f83b2))) (q (q (w 0x1e0c259829e8e7f 0x1ece32f86570b6e 0x7ca3fec6a711c5 0x275c32f41f3968a) (w 0x187c4df81e4902f 0x194442f88e3135e 0x1814306881d1066 0x6dc060829f0c62)) (q (w 0x7960c5846307b2 0xfcc22d8b1b0639 0x20140f287e306e6 0xcbc19983310ace) (w 0x20742eb865107d6 0x30414f86050c1a 0x12fc2b483d907ca 0xdce0db87ad0fee)))) (q (q (q (w 0x1ada30fc27f12a9 0x55c0ad81470112 0x207441987fc904b 0x12ec14e85ad0c0a) (w 0x1c6407a828b07b2 0x75a3fec4630602 0x4cc0a181d780e6 0x63c3fe80af02ae)) (q (w 0x16342b3482f888a 0x20de0a584368acf 0xbaa1a8c51306a1 0x15cc27f823b0296) (w 0x1124394888d0d6e 0x27441a8853f0ea6 0x52c1b980a68297 0x25020a5c53f10fe))) (q (q (w 0x63c3fe86b7015e 0x4bc3948445111a 0x1c2405384630892 0x1e4c14583010d7a) (w 0x1eb43fb83d90296 0xd44402887f036e 0x97c294414b8a7e 0x1ca4177851516ea)) (q (w 0x15c41b980a70892 0x14fc43f87530296 0x4b44c089f68297 0x41c0c781f3104a) (w 0x1ca41a883e50ea6 0x1f8c0f287090892 0x20ba096c7e9100a 0xa2c531812f01d2))))) (q (q (q (q (w 0x1c24096879305ba 0x118c22481e50e52 0x52c2cd856f0fc6 0x1fa40db8567100a) (w 0x14fc43f87f70f5a 0x19ec578412d87b2 0x7ce18084d90297 0xbbc17985191581)) (q (w 0xdce26c8a0c85d7 0x111421c821911c5 0x3141ec8679103a 0x21a449344ff816e) (w 0xc0425e88c88a27 0x14a623d89a2897b 0x15be29f858d111a 0x1d4c2b782eb0721))) (q (q (w 0x20140d4858d0a7e 0x1c4c34041a98a7e 0x1c2458987288723 0x195a2b7c0c10186) (w 0x63402d45718cc2 0x267c2df81b30642 0xdcc2b0895d133a 0x17bc33f862714ba)) (q (w 0x3e43058889051e 0x238c404803f053e 0xcc419985690ae2 0x128c1ec81b71132) (w 0x6dc39781e509b2 0xfa4476405b88c6 0x1f8c02dc05b09fe 0x13643d687f70b36)))) (q (q (q (w 0x1eb43fb805a81f3 0x2d14519405b89b2 0xe1c324823d0412 0x6dc074882d0d36) (w 0x5f454141b389b2 0x6cc407812308b6 0x1eb42b4812105c2 0x226419883330ea6)) (q (w 0xdcc26c84a307b2 0x175c053877b036e 0x183440e85ef0cfe 0x6dc14f86050c16) (w 0x6a407c805b0fc6 0x1fa409687f1054e 0x1f8c2b7853f0ef6 0xa9c0d480f900b6))) (w 0x14fc3f887e90ef6 0x5b825a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(4,119860593524869),(5,954862087519248519),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940888539839766533),(18,7674638256168252850309),(21,7969880750134456926341),(22,8191075030989351846035),(24,761166618121920597),(28,9150346227178059522133),(36,1121523313090568342),(45,626466575402439524237353590825),(46,9150400296215131504772),(55,118761014304901),(72,8523373144340304363689),(77,175924880547857),(82,1270064574820999191),(83,140754132140056),(86,118209647976595),(93,810733700538114069),(112,118761551274117),(115,31240779577655527425639675988981227375052806209540),(125,172881056715544446208423227038663459643412),(133,3579060210200169848857),(140,136353871487108),(150,626467483757011201843094265897),(151,28412966863738020437499911),(164,122060488810643),(165,257522661737839316826474324009),(166,9445849959058702590039),(180,20737146928),(182,140202833854621),(186,855785096552431751),(209,15089819494550180372486),(210,7969961814928018055316),(211,140752589160601),(213,108312969494662),(220,107598235323386772274356229),(222,8458012418423302872946655746998278),(226,103374521194786396806758420),(228,614073876308939519422123221077),(229,828761848849604741),(230,810742502202318980),(231,1026919682631049348),(234,2150190453584401461496005454520324),(235,136349710696585),(237,89464348038143194538647559),(241,172884213794315999365151217887529065201710),(243,6004321182859828938078344638955526),(249,38387195256953955764576297),(251,1040440377788924038),(252,1035923583082487942),(253,1035927981732978822),(255,96725502829749450922336293),(262,31133566412661804285370376),(263,2150175604651971303139510736576516),(264,140753327726768),(265,272378244514577812723161440294),(267,172881056431560997871109804573648106979345),(268,2150190460839210870385628521054212),(277,38085074311363111413989420),(280,4685968444013389733913),(282,42540427928833300120760095654683050134),(283,1396207697397170198),(284,314474552710761668426156384304),(285,102266259734690),(290,15680218877804174147596),(292,1121523314164293729),(293,1153060609472602269),(294,130855843766437),(295,122060287959187),(302,886396201694690895436865437737),(304,138555176222820),(307,17114603677),(308,131404995559591),(309,123709555400851),(317,5131957236223072967631589717713032),(331,819740902477701174),(336,136349911851093),(337,42540427928797331367474210659392462873),(346,144296507045533851884965587559006056161303),(347,9187302802008508219542),(355,101717107875892),(361,101715093651496),(367,819739254955474998),(370,15385134030717125541914),(371,1040455223679320279),(372,1135011022027194523),(373,77380661434328480908329117),(374,851279847053607069),(375,1139514621251829917),(378,127008022798471),(379,824253300950188182),(383,11601851323298595852060078196389989003408420560913),(388,119687567288493311217205314),(390,563017030878871584),(391,9408839379524223475862),(393,1148522920622260386),(398,2854832982907607084890066431891842114313953305),(404,216060880781411),(405,887298196832829572),(406,896305396087570564),(410,59488956659663841706005026728650768388),(411,1459221259950268420),(416,309517049491862665987245850668),(418,1026937276964839556),(422,1468229558850871302),(424,1892559),(429,15369609380),(430,1035945575865442438),(431,1787965337157812228),(435,7969700589106730508421),(441,13134568225872583925796),(442,15053020595190753755202),(444,923326993851793540),(445,932334193106534532),(446,986377388634980484),(447,972891882010124433),(449,1585320401457225760),(453,1121523315238346888),(454,140753461944496),(456,196266382622740),(465,8486475169086804394118),(469,9445881510102470025350),(470,313097664906103861118466553564010214727816),(472,127008023109777),(475,32039854998555396720312336),(480,1013429776952729733),(486,140204712927415),(493,7140254969859233053838438837116960),(497,30225949706249592599814150),(509,1491011),(510,1121523314164293758),(515,999917878961684615),(516,1013428127954239648),(518,1121515609998917656),(519,6789226074625289691271),(531,3136225744847934586905),(537,267426484357436292723412115460),(553,3210116305033915244569),(556,1711436586065633325),(559,119688342092277903713206338),(566,311992929976338370547801489474),(568,1148554259522642124),(573,140204377366732),(574,279240770760900616),(577,120411020517574),(582,1148522920219582626),(586,32947139744644019507281964),(594,1153061709051338909),(598,1117016417277452492),(603,28412966863738020437475350),(605,30528513261087326856183813),(606,572008833413857312),(619,140203236311206),(627,227056332455986),(628,1387137825308483604),(629,38387896242242555199545369),(630,7969880750136470216837),(634,1639370194458083372),(635,9445881522749135765727),(637,3800421137435417001991),(641,1135037413527748780),(646,6937351691901245574964989965533191),(647,1648386740299874350),(649,1445725305683034163),(653,1144045712428351662),(654,77380661434355970443853981),(657,136904298537113),(660,1153061708984058039),(664,13208422760010325221414),(668,257522056684620191652565516308),(670,1945622115810689074),(682,314473646274736963223181312038),(686,187470289600532),(690,15237433991081509568537),(691,140204713115879),(703,127004733988935),(705,7674777876553801015432),(708,27917795360),(709,140203706269883),(719,1751936540138848260),(720,1116979029653635204),(721,1769950938648330244),(722,139654687866980),(723,1873515038850056200),(724,124824616366432827151122451),(725,1823994134176776196),(726,1842008532686258180),(727,3514711),(728,123709488234656),(729,103370500236976676494098519),(730,140754200305824),(731,3547445),(732,279253417023815712),(733,19948751844240868136501252),(734,9150413823508030398617),(737,1153058408905818272),(738,1769972931565568044),(740,2629943),(741,1441205211233591313),(742,3350807),(745,3449113),(746,257506036793989633953746812936),(747,3514649),(748,3547417),(749,3219739),(752,3350811),(755,74961665786214978803671125),(756,1153045214161797265),(757,257522057164172478927826354196),(758,31434358922440823179313160),(759,3481897),(760,3547433),(761,15237560078127449128986),(762,14352044320389790793794),(763,1783483730447679532),(764,1396163716931960851),(765,1819512527466643500),(766,1842030525603495980),(767,14794766178158820032578),(771,175925081907225),(772,3121461),(775,421967749342159458715783104809592705564676),(776,1400666217047826457),(778,3137847),(781,3547447),(782,14942340130748496445506),(783,936844940499099784),(784,17114652870),(785,756685010740740136),(790,3547457),(791,1265563178176782358),(792,28412966877236173258014740),(793,3252551),(794,3318085),(795,3099395315889445421062),(796,3252585),(797,3689691126247949647876),(798,71939609054690740957233174),(799,1819512527802261548),(800,14610298737421724516418),(801,1026900988382969956),(802,954843394345042004),(803,1134987379439861884),(806,3416405),(807,10330613552982870114321),(808,3514709),(810,130855843242033),(812,140203706269879),(813,4685864854622742945817),(814,1153045214162165920),(817,29319919505400513385644052),(818,65289927187903518518485139),(819,1143994578694602878),(822,29319919473846178935898120),(823,2150190459932442673653568562864153),(824,963850593599782998),(826,819735405523927094),(827,1035908187637710950),(829,770030140307300700825265283113),(830,196271215165548),(831,3481957),(833,4686035996358532849689),(835,3449191),(836,3481959),(837,3137845),(840,684627416702812184),(846,274854729019115366590001463342),(847,1008886589873487968),(849,1837529677708247086),(850,810728206269186100),(851,8276168942867201469388755357417534),(852,657604719426961424),(853,1032535084037082625523725967380),(854,15385052987364913618985),(855,968375087236669593),(856,127008693756039),(857,6247244621162274576897000062631940),(858,6247244621162274576897001472032774),(859,136354073264332),(861,120411020517526),(863,1720444884026613847),(866,1416234810301726839448864548010525579949703188),(867,136904700715105),(874,170977615298596),(875,1720550988039798831),(877,8523422683936004055175),(886,11807069258436193222864),(889,172883715272957966974168034506966216900614),(891,548888),(892,886458763938104537795170590758),(899,3800308532601191473188),(903,1153045214564909263),(907,88515182559248),(908,38386863152510234679238678),(915,1387164214124494889),(920,130857387352233),(921,140754468438189),(922,1153061707440652445),(923,140204444410009),(924,140203236188329),(925,1010197459362780702218998349890),(927,154484940767252),(929,8301958157414907936913),(931,1121515616441466934),(933,12618469232568678670418),(935,238718271262851104),(936,1837528577726857282),(938,1148554258851471495),(940,279245718563225617),(942,169328750534692),(943,1747442840008957956),(950,1148554256769794071),(951,11437553330685045284889),(952,262468981064678267941168398340),(955,1391626030229389320),(956,14093884496543895789647),(959,101166412488857),(960,9445881507353825247377),(961,1878047778421514260),(968,1441205211233648665),(973,14647012062339038109700),(975,140752589668565),(977,25994340335139282386731012),(978,633894217187840461862312919216),(979,14698602653),(980,140754602959031),(981,1396163717401862163),(983,136349240836228),(985,12654939368056668200980),(987,140202229817551),(993,732894054785826105828500078600),(1001,981902380337037398),(1008,117110270566547),(1015,999917878962077849),(1020,10330568516986596392967),(1022,11601851323299758926556389393315879047665710956550),(1024,17613609726801645310645872814238875652),(1028,12618036870511105556559),(1029,99516339634323),(1030,1720444885033271358),(1031,1540282755446382614),(1032,1720444882952806462),(1033,170977615298580),(1034,28412966809682178847457288),(1035,188569801343012),(1036,1387155418165714969),(1037,1144038015041675390),(1038,3383639),(1039,3383607),(1040,25691961310803128658108438),(1041,3416445),(1042,74961001721437225607209108),(1043,1117016417613070540),(1044,6789226070776663449735),(1045,1265563178176757782),(1046,15089828501747556081668),(1048,140202229817497),(1049,3383679),(1050,954847243776589908),(1051,122060489056413),(1052,1482876),(1054,119309091897396),(1055,14563876948),(1056,14563311640),(1058,14563409944),(1059,25568870432),(1060,12950091770787864870978),(1061,29319919505397767626555414),(1062,38387453493361538668937248),(1063,119307280056406),(1065,986376289861664908),(1066,140200082071702),(1067,1153045214162182304),(1068,127006882062505),(1069,127008022913193),(1070,15503909030),(1071,3514721),(1072,2629941),(1073,127008090284182),(1074,136904298913942),(1075,115465033918161135642271766),(1076,3137857),(1077,123709555261576),(1078,176475173322772),(1079,833251703238492188),(1080,118761551667348),(1081,1040432130579177622),(1082,140752589619360),(1083,11363577185613537116185),(1084,16711122996),(1085,2072660),(1086,262470492037476332793191841836),(1087,2072628),(1088,968383332164452484),(1089,2287643989510319243286),(1090,7674638256169058181253),(1091,15503270023),(1092,3416373),(1093,101716168220726),(1094,140754468577468),(1095,1955580069388444942356),(1096,4686035998005652791334),(1097,25692699239112873404039188),(1098,25692699239113973116993556),(1099,14563876950),(1100,257522057164249056065618214932),(1101,140204444147865),(1102,9150521906049991196817),(1103,101166412488840),(1104,68010047053911997807755400),(1105,1013428677844189334),(1106,3383655),(1107,118761550553109),(1108,1148541614534819993),(1109,122060287959175),(1110,1144045712428294318),(1111,1153052360450875589),(1112,1040432681274646678),(1114,1153060606787821737),(1115,115465033918152339079282710),(1116,1720444885033402430),(1117,7674624745369370738828),(1118,86321730322579),(1119,972861642219094161),(1120,8412688191692588884104),(1121,2941237),(1122,1616862088905768998),(1124,571987392601571360),(1125,11400556238304780271652),(1126,65288783422205409042309253),(1127,118761014722696),(1128,118761551667336),(1129,954848891298914388),(1130,3449175),(1131,1724930340168548422),(1132,38387896201690914952200230),(1133,571987392802979862),(1134,141303955308668),(1135,169328482099236),(1136,262473514794756239832709087236),(1137,12618144956902162448454),(1138,14899962013),(1139,1441221703438303264),(1140,2576128491667288936085707345477676),(1141,1396149973036736550),(1142,107598235332395619655786537),(1143,1400667318371532822),(1144,1860038328989663302),(1145,208915598770235),(1146,1121479876609220632),(1147,1396185707164639270),(1148,175928370511897),(1150,945824577910286286126261583916),(1151,1540282755446382662),(1152,136348636086288),(1153,279252317310812180),(1154,563017030878756896),(1155,1013431976244936864),(1157,140754603065527),(1158,9445868003702574022860),(1159,9297884176810582483029),(1161,28412966809694825110355993),(1162,1157562006184059030),(1163,7969822190145430036613),(1164,17114554525),(1165,2531609),(1166,1391682107537244198),(1167,11363577184513824161817),(1168,2287612455515962130440),(1170,1121500773102297238),(1171,1720444882952634419),(1173,1265558230038773780),(1174,136897519493157),(1175,2810165),(1176,7748752081750438496603893685411872),(1181,2629913),(1182,136901949841561),(1183,12618144956902162473030),(1185,1540278906014556182),(1186,216190375977730056),(1187,10330415389651463372805),(1189,140754199969945),(1190,140754199847065),(1191,25503432811),(1192,116558702551137),(1193,279252317310844960),(1195,1540314091527749702),(1196,175924612169745),(1197,1013428126947508360),(1198,15053020599039514230850),(1199,1720444885033271351),(1200,14093884498192760496183),(1201,9445746394417134698656),(1202,972895730301067411),(1204,109413756493959),(1205,314470321470415540720478142508),(1207,7969822193993922060423),(1208,7969822190145161576581),(1209,136904298922168),(1210,101167351193623),(1211,15503507527),(1212,15502729255),(1213,1013431976379195542),(1214,846777897163235461),(1215,140753462108336),(1217,8191210148874247389329),(1218,972895730905170070),(1219,4685968442362444513312),(1220,13208364209916567396390),(1221,1148541614534877334),(1224,8301827554674377588872),(1225,1071978770998018193),(1226,1720444884831576111),(1228,1153061707238965410),(1229,16711950520),(1232,140204713033950),(1233,140754602934455),(1234,1396146124343336982),(1237,10330559509787811454981),(1238,886471457437845056170932953120),(1239,210015244607582),(1240,63473212927221098099327446318045315116),(1241,13134550210374361849933),(1242,15973802199),(1243,115465402853049207104331808),(1244,238052790722592),(1246,118210252169382),(1248,127008023158934),(1249,1391629878721429524),(1250,115465402853036562720612384),(1251,38387453497858540018556983),(1252,932341890627543180),(1253,8043748802220791185540),(1254,269902968788186869195566759980),(1255,1819512527466668073),(1257,572024229194088480),(1258,118761685704839),(1260,25703202848),(1263,15975263196342934249477),(1264,3456759802610970293228846808983953707041439748),(1265,16644784337),(1267,1157562007659970644),(1268,140754603008222),(1269,140204444541150),(1270,1004420928631717972),(1271,1400689310483333182),(1272,140202162454711),(1273,1135007168165748790),(1274,7674633752568625479820),(1275,1116979029519540358),(1276,118760544542855),(1277,8412688191692588777604),(1278,118761216065669),(1279,8412688191693260423366),(1281,936845490053587077),(1282,7969930297429825085575),(1283,1720444885033402462),(1284,7564011834922329342097),(1285,936844940499099788),(1287,1396172513025081391),(1288,8276094660117651752209828521984032),(1289,1008905280966795316),(1290,1148538315999994054),(1291,17114800359),(1292,140754200207544),(1293,1720444885033271343),(1294,1035950524204638342),(1295,7969822201690503454853),(1296,7969822202789545279623),(1297,1540298698834763798),(1298,972895730301067417),(1299,140204444418232),(1300,7969822190145161461895),(1301,972878684850626695),(1302,136905171460193),(1303,136901480013977),(1304,12618469232568678670421),(1306,140753327890608),(1308,1153045214564901024),(1309,12617964804669589348377),(1310,169328482099220),(1312,1121520017173315744),(1313,1121520017173315792),(1314,12655038445049581330454),(1316,140752589668567),(1317,1013431976446263441),(1320,140754602811582),(1321,123709958062240),(1322,123709555400861),(1323,7969714099905612644485),(1324,252559716987521837668862312452),(1325,118761685901462),(1326,4501446951832146821140),(1327,279253416822439958),(1329,4685909891720541560854),(1330,1720444884832075831),(1332,1121523315238158504),(1334,7563957791726800871560),(1335,2150158271677774314969489413120046),(1337,1720497661725876279),(1338,1396185707164614678),(1339,1396185707164639254),(1340,8412679160296561352741),(1341,8412688191693192757380),(1342,15385134050509878386741),(1343,175926021431321),(1344,1013431976446238880),(1347,1261023840260243476),(1348,1013428677374501024),(1349,140754602811568),(1350,17114833071),(1351,123709555245192),(1352,8523224525001905701000),(1353,7969822202790015082631),(1354,68010047175511386971357332),(1355,140200014823574),(1356,136904298659993),(1357,136904298651801),(1358,972891881876037785),(1359,8302007711856162185364),(1360,7969961814377993674887),(1361,9187307303958264094870),(1364,14093884489946423287870),(1365,7822126636516986896468),(1367,1008926177124515936),(1370,8818579613909079687364),(1373,1153058408301519017),(1375,1135030815786934396),(1378,6789122479188201341073),(1379,115465033918153988346667030),(1380,14905446627756126642217),(1381,1040435979876753577),(1382,136901479833663),(1384,828759099802157209),(1385,8301827550826086908040),(1386,10330361346455935025169),(1387,999917878961954963),(1388,11363649242107862130708),(1389,1400689311288770615),(1390,14093884498193632993367),(1391,828759099802173573),(1392,7822122094977765023765),(1393,954848886466486293),(1394,824258249356419222),(1396,14295441541),(1397,11437373172956055117849),(1398,262474119257666047147430658054),(1399,7969822190145161552008),(1400,11437445230550093045801),(1401,1387164214124421140),(1402,1819524075560099884),(1404,12617996332616565317651),(1406,115465033918169381509677135),(1408,8302007711856162185352),(1412,1387164214124453908),(1413,139103321718937),(1414,16980385945),(1415,140202833854624),(1416,127006882062471),(1417,140752589136025),(1418,1013411083510292628),(1419,14610384314611207356482),(1420,139103321694361),(1423,140752589668568),(1424,1135026966690889852),(1426,981897982156013608),(1427,7261830578286269596025549368918039),(1428,16980574308),(1429,8264952076524132671509),(1431,810733705034899477),(1432,88520954478620),(1435,828755251309977736),(1436,140200082071575),(1438,8301845569623112196117),(1439,10330320810210796642311),(1440,8264848494286016135264),(1442,105015642783906),(1443,37726193094674034116331834788630563544042649567236),(1445,1387164214124494893),(1446,8301863596116787011719),(1447,1008906931979452512),(1450,1387168612171005997),(1451,55617266207344130883035289),(1452,549700692219197857197966205078),(1453,123707340431513),(1458,15033172020),(1459,136351724003460),(1460,828762948294164630),(1461,1121495273731432500),(1463,140754602614879),(1464,136349710737540),(1465,4665518774787688751439276456067204),(1466,15503581350),(1467,101166412513425),(1469,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715010,get4 s2715010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc43028439168d 0xf6425d8895053a 0x232c5a540f98516 0x3e4062860f04e6) (w 0x23dc402858d014e 0x76433d84fb0bf2 0x16c3c9866f0516 0x1fa43f881b709b2)) (q (w 0x14fc3fb87ad0ef6 0x1c7a02dc3d9025a 0x151c02d40f982fe 0x4b60e8857e80b7) (w 0xad414d892f1011 0x1d9a0d4c0c107b2 0x25aa02dc05b0a7e 0x6ce2bd857705fa))) (q (q (w 0x5ea0f2cb310941 0x64c25042b5968a 0xfa62398b24870f 0x175225dc3b50925) (w 0x49a27fc059030e 0xa3443e456180a6 0x10b40ce84a08adf 0xf3415187928ae3)) (q (w 0x1f8c2c787f7014e 0xf360b4829e814f 0xa6a289c5131205 0x189c4198889124e) (w 0x2aaa2b9c3190c4a 0x1044173457f81ae 0xb7e08382de85cf 0x23b22c7c2cd1051)))) (q (q (q (w 0xb6456845bf89b2 0x103e166840e8bab 0x2a8a204c1930811 0x16742e1460f85b2) (w 0xc9e19387708b87 0x12921f1c32507c5 0x163417544a58b3a 0x192619188e085d7)) (q (w 0x1472330c32515d9 0xc9410c451d8b1a 0x84e26c82128433 0x271a219c4d90865) (w 0x1ec13d466f860a 0xcd60db833484f7 0x23f2192c3250d4d 0xec1f1469b935e))) (q (q (w 0xb6064802c8077 0xc921f1c4d90cf5 0xf640734325935e 0x5f422d85c281cf) (w 0x16b419288fe8cf7 0x3dc07a881d1066 0xc0418c87190c4a 0x14d419986f28d4f)) (q (w 0x10e43d981a901ce 0x18c407883d9088a 0x1ff2073c4630316 0x3ec36284b306e2) (w 0x3dc23182a707f6 0x2d0409b40fb94c6 0x6a60c781071526 0xcd21b8c2f90799))))) (q (q (q (q (w 0x132a259c8a50bde 0x2045b344cb8432 0x21643a588048d7b 0x86c1b646c58e72) (w 0x13f459c83470a5e 0x14a433183f3078e 0x39c402858d029a 0xf643d986c50fe2)) (q (w 0x42c3c980390f5a 0x14fc2a387e90fee 0xfbc1f287e30862 0xbfa073c53f0e12) (w 0x8d40cc86e50882 0x18c41f980e90692 0x1eb41ec831d0f66 0x1fdc15187930072))) (q (q (w 0x1ca40bf87f1091e 0x1c2402d859b0496 0x39c594853f0ef6 0x53629f877b00b6) (w 0x29e0a680a71009 0x1ca4074817f0c61 0x201412582f7063a 0x1e4c3a981ef0e72)) (q (w 0x1c243fb859b0546 0x1fa4053853f091e 0xf442cd88b50a8e 0x1dec02d80e7091e) (w 0x11cc41340a78a7e 0xb3429f85e681cf 0x29c5ad80a700b6 0x12342c3414d80b6)))) (q (q (q (w 0x22d211ac5171516 0x11ec4cc85810a3a 0x163454682ef111a 0x7f43a980fb100a) (w 0x1ca43fb805b0072 0x5343c987e30892 0x14fc594853f0ef6 0x3ec58680a681f7)) (q (w 0x15a441c40a78a96 0x2d144c18b5881f7 0x25c4549805c829b 0xb240838197153e) (w 0xee4004405d8856 0xd43d7424b878a 0xa8e289831a806b 0xbfe0c2818b0dd5))) (q (q (w 0x248218ec04506d1 0x16a218c059030e 0x1114353405b8a96 0x27bc507444188c6) (w 0xb92246c3010a12 0x17dc09f86270ac6 0x63413a84390636 0x9ec1d645138bba)) (q (w 0x9ee1ea819100f6 0x20142d180f714c5 0x1fc426f85670d1e 0x1fdc01c87ad03fa) (w 0x16c44580c5016e 0x14fc05380c10e12 0xc5c27b8586875b 0x266218bc58d0a32)))))) (q (q (q (q (q (w 0x223423d8235104a 0x1d4c2c6831705de 0x144c13d86e4846b 0x1eb41f2844104da) (w 0xfbc06280b70ea6 0x63c11a88050602 0x1fdc06187290516 0x1c2402d888b015e)) (q (w 0x9ee29f80a70182 0x123413d84a709c1 0x1a5411a880508c6 0x12fc27d81a306be) (w 0x7f405783d9075a 0x2dc3fb80390f5a 0x222c145818f018a 0x1c24061872900b6))) (q (q (w 0x1f8c29f80a70182 0x8d201cc53f0ef6 0x1ca402d80af031e 0x29c06087090186) (w 0x3a40e441a38a7e 0x1f8c0608709015e 0x186c53b87928393 0x7241fa865f0b7a)) (q (w 0xf640d1880508c6 0x30c39487e300b6 0x29c3bd80c10e12 0xe62a580390a7e) (w 0xe40618b190e51 0x14fc05380c10e12 0xe607d853f0ef6 0x2a2202dc5190a4d)))) (q (q (q (w 0x25dc47140a78772 0x13041f940fb903a 0x2e0ce800a8347 0x1d4c0e4c5430c89) (w 0x8d60088007001a 0x48a13dc03910f5 0x270c14e43179056 0x1a6a1d6c28f01da)) (q (w 0x3b418b43b9936e 0x6fc359431787c2 0x1aaa220cb09053e 0x2bd418d448d9112) (w 0x13860d682c2894f 0xf0404c44f796d2 0x1e420b3c14702ce 0xf0609185d70c56))) (q (q (w 0x134a289c5430f09 0x15dc17c85050b66 0x118c07d85331022 0x216207dc833103a) (w 0x70c548451d865a 0x44428e82b9168a 0x118c1514527822e 0x2040c981668a53)) (q (w 0x151e146829a82cf 0xc82068c0d10f5d 0x158211fc29f047e 0x3cc563454b81e2) (w 0x159e30a88b68ac3 0x118c1808a77148a 0xc6c17e89ce8b03 0x52400945878642))))) (q (q (q (q (w 0x16f6175888c8b67 0x31a1efc3df07e9 0x31e37b859f0b8e 0x22c21f0c3e115f1) (w 0x262080c2cd0202 0x229c14f40998116 0x17f435145c78d5a 0x5a60b487268bcf)) (q (w 0x18da331c28b0e4d 0x28f231bc29f051e 0x223a34ac1231236 0x7120c0c1810172) (w 0x17442e78889103a 0x6456c41c58246 0xdcc34085f10b6e 0xa2c26c81b70866))) (q (q (w 0x1cfc094401983b2 0x60234dc0b90867 0x8dc26a41818516 0x1a8e50b874c846f) (w 0x392353c0f30d29 0x204c57540a98152 0x5fc0db869a81cb 0x1aae30e89ce8d37)) (q (w 0x1ace181826f063d 0x1ab2362c27f0475 0x18de0db87270c6e 0x251a379c0571059) (w 0x24c4249471380ae 0x1982397c833103a 0xfe1f983f5007e 0x8de1a383f1046d)))) (q (q (q (w 0xfc605e80b10b59 0xd921dec3bd0b05 0x22023c36f008e 0x16aa1ddc3bb078e) (w 0x28c0634583817a 0x1ce607985808147 0x3c4029834b1029 0x13ac5228a228e7f)) (q (w 0x1b4a275c46301e6 0x1c9a369c185031a 0x1d2e0c2832110c2 0x20cc49e82f9124d) (w 0x29640df82988ee3 0x23ac3d582af01ee 0x6fe145861b0b6e 0x11dc2ac82b90b09))) (q (q (w 0x105c43147ab8826 0x1ff606081228f67 0xddc1e3851b0499 0x74c400424d845a) (w 0x2046277856c9003 0x190458b8443018d 0x1f92063c6f706be 0x12444af48138b3a)) (q (w 0xb12412c6051066 0x113c3e34827821e 0x10dc00948298f76 0x29ec0b2815f0c8a) (w 0x1f443981c3049a 0x10bc2ea85410c1e 0xadc2ba8283081e 0xb3c160873d020e))))))) (q (q (q (q (q (q (w 0x41c42a87c9020e 0x77c2aa415f859e 0x9ec3ea4165860e 0x103e1a783fe860f) (w 0x103a2aac4750e1d 0x2c7a207c4750822 0x45419545d588de 0xa1404f470f823a)) (q (w 0x9c41db473d87aa 0x1a2e3458578876f 0x20ae3c380390f09 0x226c3e481850a51) (w 0x484216840d0f76 0xb0417c85450ee6 0x25cc414452985a2 0x1c6c16885290a7e))) (q (q (w 0xb4416181f50afe 0x234a0fac107015e 0x7d40838137031e 0x2a643dd853f0f8e) (w 0x1f1a0fac42f05a2 0x2c4b745298a7e 0xb0c13281f91442 0xb4421685230582)) (q (w 0x63c54981f88017 0x994227871b02be 0x21042ac89150586 0x1eec29482d10242) (w 0x15140fa81070016 0x57e2c987a88017 0x2a420fac18712b1 0x104c4b94265859e)))) (q (q (q (w 0x39614580e48f53 0x8842c780710a39 0x147608082cd03de 0x13522c7c9eb100d) (w 0x20a63a08353035a 0x6dc393882512a5 0x1d12393c3010516 0x1abc4cd86751122)) (q (w 0x1c00685450d4a 0x209629f87570022 0x2364464867b0e89 0x19d4180828b1122) (w 0x1d5c2ad882505a2 0x442a2853f0d4a 0x188a33dc00d000e 0x266c3bf87450e4e))) (q (q (w 0x1abc2a086750c86 0x1abe00680070022 0x19d433b81d90cf5 0xb64168862314d2) (w 0x19ee00680070022 0x1d5c2a286af0d49 0x1cdc3ad867b0a7e 0x19ee00680070022)) (q (w 0x1c1a357c5911295 0x1382383c1b70602 0x4433a82d105be 0x1d5a16fc00d000e) (w 0x165c3a286230e4e 0x444a5899b0efe 0x188a270c00d000e 0x4427082d90e0e))))) (q (q (q (q (w 0x1d6c16f800d000e 0x1c00685450d4a 0x230c12e47278022 0x1d5c17d84f311be) (w 0x13640db80390296 0x1c00686a50032 0x188c33a81c90022 0x1c9c35782d905a2)) (q (w 0x342a2867b0e82 0x237a0a5c011000e 0xe43ab855b0d16 0xb6431181b7046a) (w 0x1344180850509c2 0x1d34351875b05be 0x19ec3a081ad0296 0x343a985450d4a))) (q (q (w 0x1d220a5c011000e 0x1bbc3a9814b0a82 0x8d6424846a8297 0x31400042df8a0e) (w 0x182a000c28b016e 0x11ae14586050966 0x2b52259c92f1475 0x46c0a644e1830e)) (q (w 0x105408488a28c47 0x1a2e1458a5e8cf7 0x1a8e05980bf0b55 0xfb2352c5930e69) (w 0x11d445546ef8842 0x1cd623788aa8e4f 0xfda39bc59513d1 0x2c42d145338a66)))) (q (q (q (w 0x18e03180988b47 0x12ce1ec84b31031 0x26b23a0c18d12b1 0xeb23a4c4a309b2) (w 0x201a3a6c0b1036e 0x150c3e4475b888e 0x209622b887c8eff 0x3cc46f891b024d)) (q (w 0x17ae25185ea905f 0x198241dc0b9053d 0x2cfc13c4661873a 0x17142d5860101e2) (w 0xc8418d82550bf6 0x96612c822a8bf7 0x56a016c18f0059 0x17aa0aac15505d2))) (q (q (w 0x11bc20142e9836e 0xefe1df8a428bd7 0x2ca2377c0d70ddd 0x2e448148438a7e) (w 0x15e2424c28b02fe 0x20cc063895f0742 0x189400f80b5007a 0x254c4818a5f08ae)) (q (w 0x156c14588c90636 0x2bca05ac3011092 0x11e43eb4849815e 0x1eae3d5898a90a3) (w 0xae62c282b90805 0x22108c5010421 0xfe242cc9cb069e 0x3cc40e856512f2)))))) (q (q (q (q (q (w 0x222e0698a5690e7 0x132626481d10589 0x282a44ac5971431 0x1a1c37c489b879e) (w 0xa4440046f98c36 0x1b3c37c86ca9147 0x202443e46f98af2 0x1e061e98780914f)) (q (w 0xe520a0c1410b51 0x2682043c33d010e 0x2622d4c517090e 0x64431148b380be) (w 0x228606b88a08c47 0x1c2a45ac5430ef5 0x187245bc76905b2 0x15b42348af50712))) (q (q (w 0x1b0c35f8a070af2 0x156c30285b71066 0x168e05e85a28d7f 0x18a397c4630e5d) (w 0xb6459b40638792 0x14dc59343c980ee 0x229440e83f907e6 0xfac1c2863a8a6f)) (q (w 0x18ee1ab8b10870b 0x230e3b080390ec5 0x231e3e280390fa9 0x232e196832b06d5) (w 0x90618c82410ad9 0xaca2aec55d07d5 0x23861ec80f311de 0x2282471c53f060d)))) (q (q (q (w 0x13942f348a18842 0xcd614583348bcf 0xba20a6c1910299 0x9dc27f42e989b2) (w 0x10c613b843089ff 0xeda1d6c0b10759 0x222431b42298452 0x8a61148a6e876f)) (q (w 0x1df2000c6f70001 0x126231bc70b0182 0x23b6247842b1662 0x16120d1c1a3140d) (w 0x11fc39b43138626 0x22be457890c8e6f 0xe522f4c59d0bd1 0x1a7a044c0890a02))) (q (q (w 0x18a477c103021a 0x27645324063810a 0xfd247dc17f0602 0x19860798a3b0cc2) (w 0x23f602b80bf0249 0x14d415482411001 0x27d2154c2930522 0xaa4159480187ae)) (q (w 0xa9c1fd8301055e 0x161446e88028553 0x126a484c807062a 0x1dbc428491188e6) (w 0x16bc22d856690a3 0x214407983010c32 0x29da2b3c70b0efa 0x100c3e380e90c22))))) (q (q (q (q (w 0x184620984790a86 0x16144c581610b85 0x201c0b0c59308ee 0x1eaa308c4130c22) (w 0x1e523d5c5930826 0x1da445b82cf0c22 0x10a440985588c23 0x21e43088851891e)) (q (w 0x149c1678aca8c23 0x2aea002c005023e 0x201a08fc4290b3a 0x64c25285c30ace) (w 0xb3c3ca84530e56 0x20e43b488b705b2 0x21442a187c710f2 0x4ea293c6110fae))) (q (q (w 0x2afc25045678212 0x11cc2e14611885a 0xdfa308c1970c22 0x18421bfc6e7068e) (w 0xcd2308c48f1026 0x184c4448ad9017a 0x185e30b86890bde 0xe1c39546898562)) (q (w 0xf4429380590d36 0x15043f585450efa 0x1c2c24788130852 0x6642f446118c22) (w 0x66621486110dce 0x1e0229cc5391125 0x7fa308c4290b26 0x18c20ffc61b0c5a)))) (q (q (q (w 0x1f5c0c58b6f1672 0x1abc20b870b0c6e 0x289c2a285430f8e 0xb3c0cc87e50b22) (w 0xccc49589468d37 0x19cc397478180ae 0xf6a409c5cf0bb2 0xf6e231865f0ce6)) (q (w 0x16ec4928ad90ef9 0xfac00e8803070a 0x26dc554853505f2 0x192c49f85af0d9a) (w 0x1cbc1cc839b076a 0x118c1ec87b10926 0x1da21cdc3db0b6e 0x2494024877d15b2))) (q (q (w 0x14d41f5803b1006 0x1fcc426857705f2 0x24fc4048399073e 0x19a4326881d1066) (w 0xf6c2db839b0cd6 0x200a01dc46307b2 0x144451643998332 0xe7e50b88028737)) (q (w 0x9821edc5411005 0xe7c3f9880989b2 0x24fa1cfc7691006 0x174432b89ab0432) (w 0xc5c22280f1037a 0xf640c584390c62 0x20243b441bd88c6 0x1dc432548099006)))))))) (q (q (q (q (q (q (q (w 0x4a2325c3eb1126 0x3a418b88130076 0x1f94231863101e2 0x277c32f403b8732) (w 0xec1ba803f105a 0x62c21c8631088a 0x118c1ec87b10ff6 0x28c23b8c3990fca)) (q (w 0xcbc365836511aa 0x1414566864b0afa 0x28b443c892d0a3e 0x1c2c21782d10ab2) (w 0x118c40183d90ee2 0x192e1cc87e50fe6 0x23542e5837f127d 0x15f436786cb0c5a))) (q (q (w 0x28b428f8505159a 0x200c21782d10ab2 0xdfe1cc87e508c6 0x192c1bf88390c6d) (w 0x1fcc1cf88070ed2 0x24fa2e5c7951012 0x207441985ad064a 0x224c30283330662)) (q (w 0x6dc23183d915b2 0x1b9c0c68952864b 0x6dc19280af117e 0x3d42a2877d0516) (w 0x1c6421780e901ee 0x1ec45bd83010e16 0x201c23187691006 0x172c1cc87e5073e)))) (q (q (q (w 0xc941ed87ea864b 0x4941008876864b 0x12dc32f85d90b6e 0xf6407980c1101e) (w 0xccc23542018516 0x82c00e8384873f 0x207c2f786510bf2 0xa74302860b0c1a)) (q (w 0xa2c27d81d91126 0x24b4401438587b2 0xa2c36a43db8ed2 0x82225bc3db0efa) (w 0x237c30585ef1592 0x1ec43fd80c50b56 0xe1400e83348413 0x182c45285ef0416))) (q (q (w 0x824449829d0c0a 0x76419284b715e2 0x1df414584fb0ed2 0xe1219ac3db07b2) (w 0xcd42fc80b707c6 0xc943b481d907b6 0x135c40343358efa 0xfdc0e88463068e)) (q (w 0x207c40e85f907c2 0x3d405b829d0c0a 0xa2c1cc87e507b2 0x116c231858e81eb) (w 0xe1640183990fca 0x181440e897711fd 0x1fcc1c2828b053a 0x201c2828aa887b7))))) (q (q (q (q (w 0x23fc1a384d709a6 0xe643f2881d1066 0x181414c43e1870a 0x74414582ab07c2) (w 0xaac40b880e8557 0x1df43f983850516 0x82436a82ac8557 0x10bc1b542098516)) (q (w 0x9242f7820b009e 0xa741ed832f0c16 0x3d415582091126 0xf640978803064a) (w 0xe14100870b0516 0x1da43be83350fe6 0x200c49683990fca 0x3d640185450ed2))) (q (q (w 0x13c0be82770bd9 0x22fc09c81370dce 0x80643c8802825f 0x7e2104c4850b09) (w 0xcbc1628269063a 0xf1c3b481b70a72 0x14641048b2104c2 0xc54528839b1216)) (q (w 0xec10742618b22 0x192c0de84450f02 0x18c40748261100e 0x1fec38586370316) (w 0xe643f283d90f62 0xa5407a8795064a 0x6f640187690402 0x4bc4b480451181)))) (q (q (q (w 0x28bc16181d103f2 0x15041688769020e 0x23741bf8acd085e 0xf940de82d11296) (w 0x1da407a8795064a 0x118c484412f9006 0xe643f2812f08b6 0x183a07ac0f50f2a)) (q (w 0xe643f2858101d2 0x200a097c0f51006 0x1e5408380f50c1e 0x200c38588dd025e) (w 0x7f445b870b1296 0x1f94487880301ea 0xa8a097c70b0732 0xec11e861d15ea))) (q (q (w 0x18c40748445056e 0x1a6c40384630872 0x1fec0c5810b0f2a 0xe643f287570f62) (w 0x4bc06080f51006 0x1f9201dc80310f2 0x1bcc094410b8732 0xf44454412f8246)) (q (w 0x9441c98502837b 0x9462318a1a841f 0x1d7a130c5950f3d 0x284c41e42ab8bea) (w 0x118c34142b78852 0xc961488a5e863b 0x207c40e8943055d 0xd0e1a183ec866b)))))) (q (q (q (q (q (w 0x114430e869309bd 0xe1614286c486ff 0x22d43b9838716d5 0x21e42ce82b707a2) (w 0xe4e23c8496856f 0x1dd445a84470ee5 0x1b3a15bc879056e 0xe664d8887d1372)) (q (w 0xf6e139884708b1 0x1894315885f0e5d 0xade15b877a87c3 0x1a721f1c0831175) (w 0x1c9c00744b78876 0x8415544df8e6a 0xa4418282e48043 0x11243e342ab8ac6))) (q (q (w 0x5e40a88a0a860b 0x125a0bcc08d0322 0x1dc16e45198b36 0xc6a2b1c135026e) (w 0xe844e6458f831a 0x1b0c40685790ada 0x172e30285b71066 0x7fe2db81ff11bd)) (q (w 0x228a031c19100c5 0x2bf401f42938526 0x183e0338a288bdb 0x192e3eb803b0f8d) (w 0xa2c56c839f05d1 0x1a260ec8688873f 0x185e145861715e1 0x179a22fc79b08bd)))) (q (q (q (w 0xa2c34445e792d6 0x1a4e23988e48d13 0x52624081491101 0x12ea34dc4810805) (w 0x27f225dc3750612 0x146c29646c586a6 0xadc05d8ae08dab 0x10ac0398a8e8177)) (q (w 0x10c15e46f3867a 0xcb41b24043808a 0x45608e81150e1e 0x21c208ec46f1491) (w 0x90c14f42bd883a 0x1c6646b8a068e1f 0x1bea393c4170c95 0xaec20247358016))) (q (q (w 0x1d5e29a856c8577 0x1f2a3afc1990fc9 0x18242b647718072 0x1dce14a82da8c13) (w 0x1b043abc7570535 0x194632986510b6e 0x171e0db88890b8d 0x5a2329c10f0f65)) (q (w 0x1a7a3bac28d05fa 0x1b7c4fc83d513fa 0xa7c444862703ea 0x3041a9841712ca) (w 0x194c37f477b836e 0x150c3dd46538ef6 0x1f6c3c486530ef7 0x21b40fa46538a82))))) (q (q (q (q (w 0x30c1b8477d8182 0x6a4083871f122a 0x1df437f82d104ee 0x2114168894b0187) (w 0x150c3dd877d0dfe 0x2bba1b8c3d50dbe 0x1d1427688cb032a 0x1b7c03c836f00f2)) (q (w 0xb444a580c30c76 0x6dc1b886ff108a 0x1eec3c485410fb6 0x14ac13482f68187) (w 0x27c5a7820f0106 0x9a60c88745110a 0x5341fe845b0bd9 0xa144ab84bf05ee))) (q (q (w 0x15041b4834704d2 0xf643ef87890e8a 0xe407a8451087e 0x81c122825884d3) (w 0x15b44e7855b079a 0x79c03f84af11e6 0x16ac2cf85e50b82 0x9a4027812501da)) (q (w 0x17bc2eb86c30ff2 0xcbc199881d1066 0x18342db871f08a2 0x157436f86050c16) (w 0x3043be829f08aa 0xe407a83d90186 0x1f7c3d084bf0f76 0x194c3e5837103fa)))) (q (q (q (w 0x1e242a087db036e 0x15b4282865480ff 0x150c03f40c38c0e 0x61c228821680ff) (w 0x1f7c3d086ff1656 0x147c54e40f5852a 0x253421781ab0e62 0x1b7c07a851d0202)) (q (w 0x150c5bb86db0f76 0x14fc3af81ef052a 0x1f2c1678a170fce 0x150442d804901d2) (w 0x1fc3b287450f12 0x1fe2a282b68093 0x10a41c340498092 0x1daa07ac59d07a2))) (q (q (w 0x1c52080ca17023e 0xf44521411f870e 0x6ac0b184a08357 0x266c2ab859d07a2) (w 0x266c02441638092 0x15b427786ec83cf 0x22242db86270d86 0x2ea103c55b07a2)) (q (w 0xe1c38840bb870e 0xa7c0db876108aa 0xf4415b82070176 0x10a429f81990a86) (w 0xe1c39040bb8b3a 0x150405d87bd08aa 0x14fc0cc83d10a86 0x17a205dc59d0852))))))) (q (q (q (q (q (q (w 0x138409486e902fa 0x18341b785d7009e 0xf642ae829f065e 0x1f243ec81b70182) (w 0x285c05d81010fda 0x150c2a083d10852 0xb3c0248545056e 0x1240b1886503ce)) (q (w 0xa7c59e84a08177 0x1c3442283d1040e 0x6dc29f8199142e 0x2ec37887010e6a) (w 0xadc2a18a9b0a82 0xb3c024859d0a8a 0x115408f40bb83ce 0xf4429f84290332))) (q (q (w 0x16742a180bb0f0a 0x112c25b40498092 0x20cc56e82510e5e 0x2ee360885f0d72) (w 0x40602484470a25 0x406080853f0f29 0x227c1328005039d 0x12c1a983610506)) (q (w 0x10bc26a80911162 0x150416781ef0ab2 0xa7a002c1010a8a 0x16dc2c3854b0b06) (w 0x1b3c3a6862d0bb2 0x1d8456e818b036e 0x1f043cc87c90f72 0x192c22387350f7a)))) (q (q (q (w 0x4042a282b70a82 0x285c29f8543000a 0x160248a2d0a0a 0x12e00284170ab1) (w 0x40402482490575 0x14025855710ba 0x19ac36483b8800b 0x2462a187bc8097)) (q (w 0x203208fc4470efd 0x118c0b1c8f910d2 0x16ac2a585fa83cf 0x110210bc0bd0162) (w 0x85c09481c5006e 0x2bd41cc83e11026 0x22240f3830305fa 0x2ec22c843b0096))) (q (q (w 0x1ef4231818b0896 0x1ee439a87c10f32 0x111c325404b8ab6 0x192c223804a8177) (w 0x1b1441481148097 0x147c02583ef10c6 0x150c2a98a2d056e 0x1242a084bf0a8a)) (q (w 0x12e00285970202 0x12c46e811f0091 0xea002c0050b22 0x1982024c039088e) (w 0x207c40e85d70a1a 0x18143068451087e 0xf6407980c11032 0x1c34025c0390076))))) (q (q (q (q (w 0xadc3ec87ff097e 0x69a080c0050a8a 0x1243f381970b3a 0x1d6a080c1010fb2) (w 0x9ac33341158a7e 0x206c4fe836d00d2 0x105c08a87e705ce 0xa9c534810106a6)) (q (w 0x1a63bf8101000a 0x1a2080c45d07bd 0xbec19241158736 0x79e50b8068834f) (w 0x85e09f855f0be5 0x91618c8253037d 0xb64124c5430df5 0x25442bf81a484b3))) (q (q (w 0x103417a859d0f76 0x96412485430f72 0x18b42c786dc834b 0x25840e886cf0792) (w 0xc042ce87bb1122 0x9242a18005034a 0x69612c82491296 0x18fc07b801f0b55)) (q (w 0x17e414c829b1696 0x186c2db88eb0562 0x92614582a707f6 0x69603f81a503cd) (w 0x69412cc5430a51 0x99629186fc834b 0x189c36486d7037d 0xa9c1fd8a7d0a7a)))) (q (q (q (w 0xc042ad83d90516 0x12a430488de837f 0x6fe2ad81bf0956 0x29f423486c912bd) (w 0x1a3c31c8329162e 0x156c0dfc1bf09ba 0x1c14018873700d2 0xa9c1fd84bf0a46)) (q (w 0x142a282b703fa 0x99613281a507b2 0xfec25f81bf0061 0x143ef81fd054e) (w 0x285c034855b07b2 0x69413287cb00fe 0x6fe29f875e8063 0x14fc05d40318062))) (q (q (w 0xc601881a507ca 0xa74000c03d0001 0x186c2db8a7711ee 0x29da01ec28b0602) (w 0x116c074857d0c2a 0x2ee18083ff080a 0x69201ec03d0d9d 0x116c520426591ea)) (q (w 0x74446488d902fa 0x1d7c2ad830110ba 0x1bfc01884130a7e 0x151415b828b04ca) (w 0x1a940344269800a 0x1d7c22a86eb04d2 0x99437f84130a7e 0xab2132c031034a)))))) (q (q (q (q (q (w 0x614582af0002 0x116c46688ef0805 0x232446c871f02fa 0x1d7c0e884550ab6) (w 0x14fc1458a2d09a2 0x79c180841b05b2 0xf42be4269800a 0xcb4081840308b6)) (q (w 0x133410e8adf035e 0x9a428285210176 0xbd40f383010b3a 0x99416c841b0ab2) (w 0x6940028545056e 0xc60a5803107de 0xb6a01ec7710f75 0x1415385590a8a))) (q (q (w 0x1bfc01888450b3a 0xabc14982b28177 0x1a2081c2a707f6 0x69650b80050602) (w 0x89c137816909e9 0xe8430e869d0d32 0x257c2bc84350712 0x1b0c36781af8ada)) (q (w 0x151415b828b03fe 0x69415383fb097e 0x1401887650fbe 0x6fc50b80690ab6) (w 0x1b3c4a781ae843b 0xfec2ad81ff0d86 0x79c0d7c28b054e 0x140d2853f0ebe)))) (q (q (q (w 0xf2c1f441a5897e 0x6742b888570936 0x150c3b0845510de 0x10b40d28a990b3a) (w 0x2ec10e853f0ebe 0x261205dc07f0062 0x150438041a58212 0x6560ca88b283ff)) (q (w 0x24210ec301035d 0x27aa048c0bb088e 0x15040484227890a 0x14b41d287d28123) (w 0x27ac1138511071a 0x5a4034826d0b22 0x2442b484bf035e 0x1414580310ec6))) (q (q (w 0x14180811482d3 0x5a403f41158176 0x18b41224169822a 0x258444881af0d9e) (w 0x79c2b482a707f6 0x24405d8005097e 0x24603f811502d2 0x29a205dc5690439)) (q (w 0x24408ac005054e 0xd640d240918062 0x150429f87ea82d3 0xc408a864a835f) (w 0xc629f85430122 0xaa2048c24b13f9 0x1ae42e7861b11fa 0x28ec19a865f0c4a))))) (q (q (q (q (w 0x4561ec830101e6 0xdaa081c8fd0205 0x8d210ec357110e 0x108c39342278742) (w 0x1f2c3ef804a846b 0x8c43dc42458f76 0xc40028069088e 0x1ee2034c53f0c96)) (q (w 0xe6c0344231888e 0x914125c6c700d3 0x12fc034824484cb 0x9a603f8031000a) (w 0x9ae267851f13fd 0x87600183450439 0x135410a826b0ab1 0x15042a1821d03ee))) (q (q (w 0x9a20fbc005054e 0x7dc4fd80090906 0x133c4ff8505074e 0x9920fbc5410a86) (w 0x1fc0188005097e 0x3cc1ec863c843b 0xa2c51687cb0f76 0x996018800500fe)) (q (w 0x9a63e584b30f75 0x1a6132850500d1 0x1fc1a3835304d2 0x150c0fb80050062) (w 0x99611887ca83ef 0xde2134c5430c95 0xe2c0d680750226 0x1b6c10e885d10c6)))) (q (q (q (w 0x150403f82950a86 0x8541c5411383ee 0x7dc2a1821d10ba 0x2b6c53b41138226) (w 0x150c12241ad8ab6 0x1415384bf14d2 0x1a4089807f0062 0x14153854314d2)) (q (w 0x16744bf40698226 0x6b446d850504da 0x14fc0cc803101e6 0x81a089c00500fe) (w 0x44c3dc88190b3a 0x66403f8031000a 0x44e0f3853f00d2 0x181440f823710e5))) (q (q (w 0x66614584b31032 0x1ea2089c5430225 0x27ec53484d5042a 0x150417380910a86) (w 0x14153811306a6 0x10a4132406980d2 0x1a411a84170846 0x92c3dd40918a7e)) (q (w 0x1a420b84230852 0x1fc01880050332 0x15043ed40058122 0x1a62a087bc8063) (w 0x172c31386c30481 0x114421f88890b6e 0x156c15383fb1032 0x2d542b640918602))))))))) (q (q (q (q (q (q (q (q (w 0x164c2148b1e8227 0xb5415b419988fe 0x7de2ad890483cf 0xebc435821b12fd) (w 0x140c51a421d8752 0x24344568263045a 0x2ad2116c3d113fe 0x98c51a838f08f2)) (q (w 0x14fc2a0822d115a 0x10a400281990b3a 0x86c547422d87a2 0x86e1e8852d115e) (w 0x146c131822d0f49 0x1410e85410436 0xf444cd84290b3a 0x6ac2a181990a7e))) (q (q (w 0xc0434541998852 0xa2c18089028357 0x207441981a28437 0x87630d88ea8347) (w 0xaca116c0d710e1 0xd3c0d2423783be 0x9162148766834b 0xefa071c0e3056d)) (q (w 0xf2c28c424b88ea 0x9ae245899884c7 0x1da42a184470ec1 0xa3412a88a68527) (w 0x10ec47c83210a76 0x2074315829b047e 0x17442e785d71112 0x35415b429d8316)))) (q (q (q (w 0xa76225829c81ab 0x95411f856f0535 0x2942154c31b0642 0x36c1a142ad8b22) (w 0xc5410442af8842 0x5fc05c823e8563 0x21450582ee8577 0xb6e17882b685ab)) (q (w 0xada0e0c1c1056d 0x72c15b42d785ae 0xb2e16582b68397 0xada06ec0dd056d) (w 0x37c15b42a5854a 0x33e06782b681bf 0xada065c0cb056d 0x154415b40d981b2))) (q (q (w 0xbc62a782b685cf 0xada0e3c1c7056d 0xa5417042c98592 0xb7614a82dc85c3) (w 0x73a0e6c2950399 0x20e415b41cf852a 0xbb617682b685eb 0xada192c97d056d)) (q (w 0x287c15b40ad815a 0xd0e33282b68653 0x2caa1a7cae5056d 0xa545974353852a) (w 0xd8640582b686b3 0xada1b8cb57056d 0xa54054405d80ba 0x55614a81548153))))) (q (q (q (q (w 0x2cf215bc2950c6d 0xa542b1438b852a 0xfac29d891e852b 0x1efa1c6c01d0036) (w 0x12721ccc7c5000a 0x2032098c4970262 0x89e2ad8579044e 0xe6e042833b0729)) (q (w 0xe861cc80390f9d 0x3421d2c48b0fdd 0x9ec40140d181c2 0x22244118756874f) (w 0xd5450284048753 0x3340a5832c875f 0xde21dcc12115d2 0x48457480cd0296))) (q (q (w 0x2a4013836e877f 0xefc173847912f6 0x10441e28339075e 0x9e1e28409057a) (w 0x2a40ae84370011 0x294c013840f12f6 0x5762a187ae8153 0x104423c80a905cd)) (q (w 0x1014095895a8153 0x104426f83b90656 0x52c0668ae9004e 0xf44204412b8242) (w 0x572054c12b0152 0x2a426f83ed067e 0x10da054c411004e 0x4c23784030156)))) (q (q (q (w 0x1044013840f0152 0x2a622182de804f 0xea055c2d71335 0x43409a403b8072) (w 0xde2033c0670832 0x13d2069c0d30192 0x2242095c56d0712 0x150c11842df83b2)) (q (w 0x143ea42318faa 0x2a6c3c343398f9e 0x82c00e85be875f 0x11ac2f7867f0417) (w 0x13640ec86630c16 0x1f3c3b18a79075e 0x1f540cc87cd000a 0x14c2055c7d50156))) (q (q (w 0xebe37c8535118a 0x2ae3ea85410155 0x9721dcc53f0fad 0x207c45288eb05f6) (w 0x6433184f30c0a 0x8c43eb401983b2 0x2ae05587cb11c6 0x8c624f80970a59)) (q (w 0xfc212ec2290641 0x219a097c12f0a96 0xbee419881d08c6 0xefe3b282930ecd) (w 0x56a1e2c5430ecd 0x20adc08101be 0x166c52440018182 0x1d9c29f82928793)))))) (q (q (q (q (q (w 0x223402d82ee8527 0x1d9a02dc3c709fa 0x1d9423c81930b86 0x25419042938526) (w 0xf441c340938126 0x1d9c2ce8245012b 0xf1414988c3077e 0xa4e22a803a848b)) (q (w 0x1d8429f84550ed1 0x1d9c1228711078a 0xfbc44b8406848b 0x16ac2c3410d821a) (w 0x1843d743bf8e26 0x1e12030c24500da 0xc14395406d93e6 0x15c219430592a2))) (q (q (w 0x76c1df43c5817a 0x76e31685d90be2 0x224c4b58989066d 0x8141018635088a) (w 0xa3c1ee82fd04e6 0xc6c19085870872 0x10cc02983c5077e 0x22243138605114a)) (q (w 0x62c14f860d0bae 0x816060888e8407 0x6f219bc53f0fa9 0x89412241bd8856) (w 0x74e0e98882844b 0x9121dfc7350f89 0x884122406580ca 0xbf413985fc8443)))) (q (q (q (w 0xf36359831b0642 0x5ec0bb808b0b41 0x28e00f80a282f7 0x1c221eec833044d) (w 0x107407043df80fe 0x1a7c0c2801487d3 0xbfc07c86fe802b 0xb240be8b4c81f3)) (q (w 0xdf403f86b685ff 0x364065837906f6 0xbfc58a81210296 0x11416142ff8592) (w 0x1b7c0c1871e86f3 0xa41a783710da6 0x5f406c813300d6 0xbfc090814b0592))) (q (q (w 0x22f434f4029820e 0xb2406a813306f2 0x3661648ac480d7 0x1ac38f81830dbe) (w 0xbfc0be81070052 0xf422a8200869f 0xfbc42743718f76 0x32c00a8a2b06e2)) (q (w 0x60c36f834f01ba 0xb240be806b0e3e 0x1ae014810705fe 0x54515842f0e51) (w 0xb2406a80cb0da6 0x560c2802905fe 0x5f409980790da5 0xb24083806b002a))))) (q (q (q (q (w 0xde445e86a881bb 0x5409980dd01b2 0xb240be806b031a 0x54a00ac029020e) (w 0xa6040832502ce 0x1b7a022c0450131 0x1bfa035c6d10316 0xf7a06cc187031a)) (q (w 0x37600a8b650316 0x9604683d30049 0x97c012899b16cd 0xa2012c311057e) (w 0x1fc5b3402981be 0x1d4a014c2ed0052 0x5f401280291336 0x266c384402581ba))) (q (q (w 0x1b92014c0dd002a 0xa601481871336 0x372012c0dd004a 0x21404c40298052) (w 0x2d140a6804301ce 0xf5c3a9808b07c6 0x72c1b087ae8087 0x1d4c02182c1168a)) (q (w 0x374012802900fe 0x5fc384402582fa 0x9403f80298e52 0x540144025802a) (w 0x1c2204cc0250596 0x5601282cb002a 0x5ec0a682db02b5 0x56c02287ae81bb)))) (q (q (q (w 0x39c0428a0b05da 0x1161eb82c501ba 0x20c1f1816b02b1 0xf5c1888b4505da) (w 0x56c5b3804481bb 0x214073404581ba 0xbb40bc808d1002 0x33c0ab415387ae)) (q (w 0x54c02281578286 0x540c386e501ba 0x5f401282cb0132 0x1f8c01282cb0ea6) (w 0x9416580150316 0x9629f87ae802b 0x22bc24b84770a35 0xddc3a9859d0a7e))) (q (q (w 0xfbc4148233068a 0xf4420880270656 0x2662a087ae808b 0x150c3a94045808a) (w 0x15043a940dd8656 0x25c1b641538656 0x14bc1ae84a10512 0x10a41bb838f0332)) (q (w 0x16740a9834507a2 0x11406e8753000a 0x1161958233045e 0x1a7c29f84470c8d) (w 0x150c3d78645008a 0x191a022c32b0ea6 0x14fc2934025804a 0x37620c81a4812f))))))) (q (q (q (q (q (q (w 0x22f2035c0d900d5 0x114401d40d98222 0x59e271849482a7 0x1a720b2c50902c9) (w 0xc8c010416b89ca 0x5ee2ad86d68043 0xf020ccc3d70461 0x2fc1c641a58316)) (q (w 0x8c616c8244845f 0xa0412242338ab2 0xa06141824484bf 0x9120e1c1c30489) (w 0xb3c12241c18382 0xa1e14382448507 0x91213ec27d0489 0x1ec122407780ee))) (q (q (w 0x1f603e824480f7 0x912038c0710489 0xb3412241c7838e 0xb1616382448513) (w 0x9120f4c1e90489 0x7c412241eb83d6 0x7be0f7824483e3 0x91203ac0750489)) (q (w 0x7b41224215842a 0x79e0f3824483db 0x912111c2230489 0x7f40fc421f843e) (w 0x7360fe81cc83f3 0x1dca122c1fd05c1 0x7f416e42c783fa 0xb3603e836a83fb)))) (q (q (q (w 0x2a62167c42f13f5 0xcb416642d98462 0x10bc090814b008a 0x10bc3d7414b8f5e) (w 0x150400c8642859b 0x9416882d70cea 0x52c3d780050cee 0x150c22386448033)) (q (w 0x642ac859d0d3e 0x6601287af059a 0x16743d582070ccd 0x9420b84470d3e) (w 0xe7c33a829f0f5e 0x6434880c1036e 0x52c04c86428297 0x19dc00287ae8133))) (q (q (w 0x111c01240998132 0x8140be849a8297 0xa2c432847901d2 0x104c2ac82830cea) (w 0x1a440a5869f0b3a 0x7243d780990032 0x26c25340998f5e 0x112c25d414b830e)) (q (w 0xd7c2d6860104f2 0x110405e80b10b46 0x23e412a818b0876 0x1aa430886668393) (w 0x1a9c07281870602 0x1a7c04c86710182 0x1a440ae8645088e 0x266a102c0250032))))) (q (q (q (q (w 0x1a7c10286750506 0x5743228025088e 0xd9450e8198840b 0xf44214836f156a) (w 0x13fc34f86a90b3a 0x190c0db84d9088e 0x1410286770a82 0x57432280c10f5e)) (q (w 0x1a4402280250132 0x1fc3d740258032 0x67c4c84045804a 0x2060408099850e) (w 0x576140827d0475 0x4e44fb83551449 0xa2403e8419021e 0x4d40fe807c8273))) (q (q (w 0x16342de4199826e 0x6ac0be8a38833f 0x257c22d840301d2 0x104c2ce807f012e) (w 0x816209824a812f 0x112125c4790f71 0x324022427d80ca 0x43c09d81371542)) (q (w 0xc0430b42cd92e2 0x3840a48a1485bb 0x41407f80448293 0x4160ae852a81ff) (w 0x216455784870801 0x8ca0aec69b0e8a 0x7c426942e18b22 0x220420241f186ae)))) (q (q (q (w 0xc8e079868885ff 0x233a126c24d0399 0x5c41f143258676 0x1945a04171968a) (w 0x882195c1370276 0x41c0fdc22503f6 0xc1d1802b0066 0x1f4118800507de)) (q (w 0x2dcc167402b885e 0x142a081ed0a86 0xdb2019c42f00fa 0xcc0fd804d0a4a) (w 0x8c40028221044a 0xce217823300fa 0x88c12381cf00fd 0x27ec53d835d009a))) (q (q (w 0x10bc03e8231000a 0xac2a085430066 0x6a43c4402b87de 0x1c7c35787e703e6) (w 0x1f6c3dd803b08aa 0x1f742a0854300fe 0xce217802b000a 0x1a042a181b90f75)) (q (w 0x1f7c331824908d6 0x1f7426c84a303b2 0x1e242a087db000a 0xac01982d105ae) (w 0xe741fa402b8fc6 0xe240b3403387ee 0x6a60f682c2809b 0x132a0dcc777053d)))))) (q (q (q (q (q (w 0x15ac52e828f03aa 0x19fc1b984f3087e 0xccc302860b114a 0x6dc44c829f0662) (w 0xec1ec84a309b2 0x13cc0dd84b8839f 0x87a0ddc4f30cfa 0x14440f841c38386)) (q (w 0x7ae0f58b7483ab 0x2400780130089 0x3e39983128013 0x4e03280710049) (w 0x9aa012c02b0f95 0x22015c88d05e6 0xa441724065811e 0x176c2e2813f0abe))) (q (q (w 0x112038c2790c02 0x1e0088007001a 0x16a43d3805b0011 0x1204007400d8b1a) (w 0x16a40cf82eb0012 0xf442d8400f8b1a 0x151c0b383a88023 0x11dc2ca8a4880b7)) (q (w 0x59e1088008827f 0x1e22012c0250dfd 0x97c04f419f888e 0x282204fc1910106) (w 0x21c0e6419b8336 0x6606d8018839b 0x64453680650139 0x2204ec28700cb)))) (q (q (q (w 0xa1c53680650786 0x7ee197808883e3 0x12240a8889b0011 0xc44046862302e6) (w 0x64408d82ef05e6 0xad2046c0070f4e 0xf0c04783e30912 0x23e00381910236)) (q (w 0x119424883cd12b9 0x66c0ca80d282a3 0x2340048085079e 0x23600387a7011e) (w 0x1c22069c28d1205 0x159a0b9c53f0272 0x8c3244195831e 0x8c403b81948047))) (q (q (w 0x18b42db823e8337 0x222431582a8843f 0x2110c5d10bae 0x6180831b0b92) (w 0x261c36782530439 0xc04232850b0afa 0xa2c0c58426843b 0x1e9c0f842238602)) (q (w 0x5f40c686e500ee 0x7c4000821a83e3 0x14fc1f782230e12 0x1e9c01586b68003) (w 0x4402858d0b52 0x7c438440018f26 0x2c24011402b8316 0x8e4448783053e))))) (q (q (q (q (w 0x7c648080650dc9 0x189c190809b04da 0x111421c887d0046 0x278c06087ad0fee) (w 0x1b3c4e289ac8447 0x112112c6730d1a 0x1622123c1ed0142 0x111421c887d0046)) (q (w 0x119415140d381a6 0x9c40f840d381a6 0x21a0f8c9e304da 0xda442c888109fa) (w 0xc9c05083eb065e 0x13c01b822f01fa 0x222432685d30252 0x1e440d286270c52))) (q (q (w 0xfbc3d389e303e2 0x1c060802b0fee 0x1fdc222895d0b9a 0xde0b982a70f5a) (w 0x142c4c387a703e1 0x201bc03708ca 0x2743724001800e 0x26f204ec9e31202)) (q (w 0x17643fe87a3048e 0x19b4339805100aa 0x21c04e83b50926 0xe5c23286b709fa) (w 0xbf43d389e30446 0xac3d683ef05f2 0x3040078805054e 0x34c003800102e6)))) (q (q (q (w 0x201401587ad0fee 0x40b980c1001e 0xc0c01b40fd800e 0x4007880501fa) (w 0x251a000c0070056 0x222432685d7045e 0x257430986190b5a 0x3ac077821d141e)) (q (w 0xa2c180882101a6 0x21ec29f8000801f 0x1bec206819a8003 0xfbc0c6818b0dba) (w 0x1ca4224887a8057 0x1ada000c53f0002 0x1edc0a480d110e2 0xde003840b0eaa))) (q (q (w 0x1ca422387c5100a 0x3460008803089e 0x6ac0b180bd08bd 0x34e0c583010436) (w 0x35c0c781390331 0x1f8402240ef8816 0x34c3c989d501fb 0x38408c80ef0e12)) (q (w 0x1eb43fb80d10816 0x1f1422787290896 0x3460008803088e 0x27c2077c07d0329) (w 0x177410b41398506 0x77c40f879b13c2 0x240c31280eb003e 0xc6c34589530b72)))))))) (q (q (q (q (q (q (q (w 0x161411e82f90516 0xa0c03689ed04d6 0x164417085590df6 0x1f043cc87c90056) (w 0x42a183050732 0x105c21d844f088e 0x58a00fc00701a2 0x100c160845b05f2)) (q (w 0x34c3c282830236 0xae3cc87c1082e 0xac37d823101dd 0x105c00f8543060a) (w 0x34400084470896 0x24641408166803f 0x237440387b704d6 0x1c2a18305082e))) (q (q (w 0x140445681048057 0xc441858b45078e 0x296c35d82c10012 0x14141811b080a) (w 0x1b2075c007082e 0xac2ba80eb001e 0x62c2a187c70182 0x143f987fb0f62)) (q (w 0x1f40ca8304801f 0x3c45b870b0a86 0x4068801f082e 0x1e4c3f082fe8003) (w 0x270440287f10e0e 0x3843f48119006e 0x1f14394854d0816 0xe442df400f800e)))) (q (q (q (w 0xae42ac401f836e 0x16442ac82c70057 0x132201bc4170916 0x6cc4b586cb0d0e) (w 0x156c26c84a307b6 0x38604481cc81a3 0x1ef419d835b09f2 0xbe417e83c701a2)) (q (w 0x116c24481630012 0x34c3c2811b0316 0x7da068c7c10f32 0x21c36e84ef04ee) (w 0x11442c806f0776 0x344455824f0802 0x34c3c2811b0d76 0x1f043cc80370f92))) (q (q (w 0x105c2a183050732 0x3c2b481210316 0x111c227844b0876 0x220201bc0070002) (w 0x4241d2802d1116 0xb7c3e489ed031e 0xe6437d83bf00da 0xdc2068543060a)) (q (w 0x15a4223844f001e 0x3e003800107de 0x3c01bc5491005 0x36003800c80db) (w 0x21c0ac81430089 0x1adc27e808500c6 0x21e1ea87a70322 0x145427f82ef0dca))))) (q (q (q (q (w 0x210c4da8351036e 0x1df2068c0070182 0xb5400440d3836e 0x278c1d880870322) (w 0x1902043c0070f4e 0x19b426d83b50c72 0x21c372805901a6 0x3040c587ad0fee)) (q (w 0x1b92068c7f101a2 0x18a42e9808709c2 0x3440280d102a2 0x111421c87ad0fee) (w 0x1fc422487290182 0x3c401806d0f8a 0x6dc10140878002 0x3440280c101a3))) (q (q (w 0xd6a069c7f70f5a 0x210a070c33b01c2 0x21c224872901a6 0x3c401806d0f8a) (w 0x21ec401406d8002 0x4244314087801e 0x1fc403687090832 0x66406c804481a7)) (q (w 0x63c08480671116 0x1c241f780af112e 0x21c224872900da 0xbe40e8882680cf) (w 0xf32077c9870426 0x25ac4ae8b0910c2 0x41622284390a0e 0x116c016810d0089)))) (q (q (q (w 0x9dc3ba810501de 0x1e4c04686e5031a 0x13f407087e9073e 0x3744f180091116) (w 0x20143d3818f0212 0xfbc0338897001a 0x200c3d687f70002 0x1ca40368709001e)) (q (w 0x3606980870892 0xb620d82d10599 0x14007853f0fe5 0x43c0164067801a) (w 0x32036c18f005b 0x14e2043c00f04b2 0x13640db82e90a76 0x13c24685a6811b))) (q (q (w 0xcbc1ca836f09de 0x12040048085011a 0x1b9c1ea802b0f6e 0x8d43ca88dd100e) (w 0xe7c0c580d109fe 0x1ec43fd82b70e16 0x6bc0db84d90a7e 0x7cc03687948057)) (q (w 0x1b4418880680db 0x106c29f85410fd6 0x14fc182402b8056 0x19c04383e50056) (w 0x6000800f001a 0xe1a006c59d0239 0x167400680090796 0x1eec007c413040a)))))) (q (q (q (q (q (w 0x1f9a015c0010a86 0x24ec0fa40679062 0x2b5c0b889bc80db 0x18c50581f9008a) (w 0x644004808500de 0x1be00383d5011e 0x1ba036c06d09c1 0x1be002811b0d76)) (q (w 0x1b7a043c1f30121 0xe7c27f878900de 0x1f7401881b709b2 0x105c37f8353000a) (w 0x1be2ba80ea8063 0x28f418083dd0c09 0x1f7c1f7806f0f12 0x10fc3af83530f42))) (q (q (w 0x1be018875f08a2 0x644041807b0e79 0x105c108815c811b 0x234035869501d2) (w 0x9ac14081390f12 0x1c2c886ff06a6 0x14fc018806f0fce 0x89a018c0010056)) (q (w 0x1f7c18088f70c2a 0x1e240ec80670f42 0x1f741f7818f005a 0xcaa016c41b000a) (w 0xb4118818f0212 0x114421f80310836 0xac000853f0ebe 0xf9c51e400f801e)))) (q (q (q (w 0x1b3c36485b714fa 0xf2c12584968057 0x8142ce800d0012 0x150c3dd841307de) (w 0x1c7c22a81be805b 0x104c23c8b1e8063 0x19e018875f0b32 0x1674390820715e5)) (q (w 0x1be22a84130a82 0x1cb2046c41302c1 0xd64033845500de 0x25a037c031011a) (w 0xa0c25187150056 0x15042ce85590e42 0x156c00287230826 0x19c04684550e5a))) (q (q (w 0x4016803100de 0xf2c1c9402b801e 0x8142ce800d0012 0x792016c77b0836) (w 0x243af83cb08aa 0x8142ce800d0a7e 0xac01680310836 0x1f12006c001001e)) (q (w 0x29543f1400f804e 0x1f8c208800d0002 0x22015c00d0002 0x10443f1402d810a) (w 0x22018c00d0002 0x166c13185d50aaa 0x3e22a800e80cf 0x1ca401880671006))))) (q (q (q (q (w 0x43f1802b08f2 0x1d40e14001801a 0xae003823a801b 0x2d12018c00705d9) (w 0x1c17b4067800e 0x216003814c80df 0x22003c0070709 0x11e41e4408d8d26)) (q (w 0xd6c039824c811f 0x3240094091864a 0x1e1204bc13b026e 0xa14042400b8016) (w 0x1e140cf87948193 0x1efc22387f281a3 0x36140800c81a7 0x3763c680bb0fe5))) (q (q (w 0x18c070c0e71495 0x3ae14e812280c7 0xd2440e846d101d 0x3be40c84b30c0a) (w 0x49400e80330c91 0xea41f585d10cae 0x11441ec80c10ca2 0x2cfa019c03b087e)) (q (w 0x9440b541058312 0x173c409883305f6 0x3ae0c580ea821b 0x1a2c31f844b0c39) (w 0x1fdc3d6879301e6 0x1c240c580010faa 0x4640f784d08233 0x7ac2c5802b047a)))) (q (q (q (w 0x200c22d845d08c2 0x144400087d504f6 0x3cc13989448057 0x1c240c587930232) (w 0x43ea846108ba 0x5ec15d88248233 0x173c419846708d2 0x2e42a385d70c56)) (q (w 0x190208dc5d11112 0x476233846908ae 0x208c058811300e1 0x184c07282571112) (w 0x1dbc18088db035a 0x1c62ad828b01e6 0x1d44121817b0bf9 0xea4419862b0a8e))) (q (q (w 0x17442e785d71112 0x132072c1250372 0xea4315823f0882 0x4a42e885d71112) (w 0x2d9c0308080809b 0x6dc02d40618222 0x13a414f83891436 0x173c44483a91066)) (q (w 0x11cc042405b8ba2 0x231c2cd879e8227 0x1541af811c824b 0x3c405c811b0252) (w 0x384372411d81da 0x1f1420e88d1023a 0x13c1e88455150e 0x494401811b0252))))))) (q (q (q (q (w 0x1fdc22d84630fc6 0xa439480b90f5a 0x46e00087d50e12 0x602037c1ef00dd) (w 0x1f8c4d1879301e6 0x43ea81250b1a 0x2014394845b0e12 0x9843e2411d8236)) (q (w 0x49600087d50526 0x474401844f0fc6 0x116c394811b100a 0x4761d387d48237) (w 0x11f42e8802315e9 0x1572011c0c10252 0x48c416801b003a 0xf6406080230442))) (q (q (w 0x6e22883750c3a 0x22741b180890b65 0x20c142873d1392 0x3cc3c98085003b) (w 0x61c372849901d2 0x64c48387c50036 0x118c3f183d108b6 0x46c08e846708d2)) (q (w 0x1eb43fb80010faa 0x2d9c0bb40238e12 0x2040a3879300ce 0x53c04e8071013e) (w 0x119c00d81870dca 0x11a401180e5009e 0x64c48387c50182 0x118c3f183d108b6)))) (w 0x408d811d0faa 0x2063d687f70e12 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(2,2040039),(3,12483698833),(4,14631420108),(5,1121512865716142134),(6,95118896963624),(7,1117016417075437597),(8,15101255840),(9,689131016530862120),(10,12281348129),(12,959350843269857414),(13,172884213733429152241329730376319159762969),(14,614085362875361000100094779537),(15,3800484180133484503060),(16,32039855012066195602448405),(17,9150269677528662056983),(18,123159664394264),(19,15101255893),(20,136349912072225),(21,631424381959440409737248022568),(22,981897979001708685),(24,103915527053364),(25,267427088709602601693633257494),(26,136349240819719),(27,16644743292),(28,16979255381),(29,8322211925),(30,1139533865390080096),(31,6936846558568276579038940627583052),(33,5030594710340632617528804766785671),(34,9798992004),(35,118761216049287),(36,6510272597),(37,32040297747438610395078681),(38,170158797070196032772534985729390860632070),(45,84931724863924055774142484),(46,1117016414928183348),(48,74961702675185231736217640),(49,74961702823832057388605575),(50,8043717261627418091656),(51,12819292332),(52,136903425556564),(53,123155504037921),(54,22541666254865),(55,1040432130780479528),(56,172884213733429152240222813127610573463568),(58,9195003944),(59,84122371432488),(61,9731907624),(62,10268778536),(63,2039860),(64,9150269677528662057000),(66,8191178622027387027601),(67,2576175536713918120813091445088281),(70,123708884222109),(71,16980386007),(72,628943061641182696814997315625),(73,175927296401417),(74,140752589619357),(75,534845713462651804549718122536),(76,8301741978034784763944),(77,175924880547857),(78,1117012564891729936),(79,7674624743720103247912),(81,25388807397082652425232390),(82,1270064574820999191),(83,123709555335328),(84,172884213834880819176954398065180822487069),(85,14362550358),(86,118208037281844),(90,38388006936194704312893469),(93,4686036000754431860777),(97,940931151596866730951564304409),(99,2535563667321644799294094920695812),(100,8191178624776166097041),(101,84122639949876),(103,86321663205428),(104,1135030265628246070),(105,1135033564162474081),(106,86321931657268),(108,100615851245715),(110,76170812957720502415564841),(111,86321663090740),(112,9150598489237312077969),(113,117108525670452),(114,172884213733441528920938401158818791849992),(115,136354543165644),(117,20771337624602265345131650651827388436),(119,11510507473688670336888876976058226590536563892246),(122,16711950493),(124,123155772538913),(125,124830114095222515898785879),(126,959367336481046660),(127,10268893316),(128,1540284404982276118),(129,51513264173823492832552645276297535510),(130,10330613544186575724551),(133,16912449632),(134,382498484449121688016560358702853910691862),(137,68010157851480476206940305),(138,2576175536713327825010979210862617),(140,5030488237823707411834711841251336),(141,1116978479696175157),(142,16644751484),(143,1144051203006505057),(146,9408956494009415933981),(149,14021164875011286925356),(150,127001042673703),(151,1012719580152844824450391343129),(152,9445746397715199631513),(159,17114603735),(160,68627115144758503900436649918075142163),(165,14906410433264178372625),(169,5839167565),(170,76168673036345256067563573),(171,846764701413171252),(173,6936696433976565342260),(175,140204444491959),(177,4686035998008270110745),(178,38387896246749454301323311),(180,1040450275608486041),(181,33551455035463848864268334),(182,140202833854621),(186,855785096552431751),(188,67103057689934427164221585),(204,614083548195143309218762883125),(209,1022576860456655824562393112658),(211,32439284269078),(212,828762946817548328),(213,571987392802848790),(214,4686036005152478371862),(217,7748194942240954539450896461873196),(221,37783433336941040000999469),(222,17114603673),(224,95118829191208),(226,28412966733120985182158868),(227,90718635196456),(228,2157993202102732267193967490851752720171144382683038294022),(229,828757449729155124),(231,2150190464163756914855505746534420),(233,18740379562073483647385622),(234,140203235794984),(235,136349710696585),(237,4828284216538656316666434814379996869038383122),(241,172884213794315999365151217887529065201710),(243,136901613223976),(244,100617059360808),(246,100616522227752),(247,127005875298344),(250,175924612112401),(251,572025879400939552),(253,936861434046029893),(254,1116994424627699753),(255,136899399024664),(256,16912449588),(259,11401240882766664425597),(260,140754602909886),(261,59156649663194098976360092661241380869),(262,31133566412661804285370376),(263,138554371768461),(266,101716033871912),(268,262474421489161483201370275844),(269,571987392802848788),(271,1950087778729721876),(272,5699619569118156865461970467553300),(274,130568674459805665699946528),(276,262470492148165809932799000625),(277,38085074311363111413989420),(278,972894631258988697),(280,136901614051368),(281,1153058408301273128),(283,11437445230550092996630),(284,314474552710761668426156384304),(288,14020966716627682312237),(290,1116994422614433833),(292,130870131137938629398536230),(302,6490633543660682701473053210525728),(306,1008923978503266390),(307,17114603677),(308,138555176960124),(318,689131016531509288),(321,136901614297128),(323,11879456808),(324,101717107744808),(329,5839167517),(330,5030572426814613989120105539313717),(331,819740902477701174),(336,136349911851093),(337,4685896367175616430100),(338,846777896022474804),(341,1878070867561734170),(342,140204444344510),(343,1013427027905290373),(344,140754602909879),(350,123709353992340),(354,101717106917416),(355,833265996822650921),(356,101717107744820),(357,136901614297140),(361,101715093651496),(364,136904298405928),(365,103915459944500),(366,38387195256937462955843609),(371,1744948),(376,1876020),(378,1015860),(387,16980574422),(388,119687567288493311217205314),(390,563017030878871584),(391,9408839379524223475862),(395,3468379716618840866835),(398,4686035998007800291353),(401,31133566489222998286213145),(404,7969822190145161437236),(410,15237402456538739040278),(411,16980295766),(412,14362132566),(416,309517049491862665987245850668),(417,65289927187891973176582196),(422,1468229558850871302),(428,702645110458195989),(430,1035945575865442438),(431,1787965337157812228),(435,7969700589106730508421),(442,15053020595190753755202),(447,2535563675482853609657438552211496),(449,1585320401457225760),(451,1153045214162190493),(453,8301759996277893275669),(461,8707894641468544098449),(464,1139537163924963430),(468,1878069771338424340),(469,9445881510102470025350),(470,3209972179399069605907),(471,38387453524891682654838822),(475,1032473428561937776667439472646),(476,136903559970902),(477,14631444613),(478,932341890627543176),(482,1955539539191291650053),(493,4612235513110284541984),(496,11843381705806361255968),(500,123709353599109),(504,15089733919008555704326),(509,1491011),(536,279245718563242001),(544,762603104460553606615871422470),(553,3210116305033915244569),(556,1711436586065633325),(565,93393320049403090404974596),(568,1148554259522642124),(573,140204377366732),(594,140204444491933),(598,1117016417277452492),(606,572008833413857312),(619,140203236311206),(627,227056332455986),(628,1387137825308483604),(629,4685936918815998140441),(634,1639370194458083372),(635,101167352086678),(637,3800421137435417001991),(647,1648386740299874350),(649,136901412159542),(660,136903425753172),(665,1540298698364862486),(667,8377363106487111451337596602859560),(675,169328750534676),(677,10330568516987066195975),(686,3136315825087020564500),(688,115465033918153988346667033),(690,15237433991081509568537),(697,4685896367175616561172),(704,4685909891718528278550),(707,14906410433264178503712),(721,14499438108649850052614),(722,139654687866980),(725,1823994134176776196),(726,1842008532686258180),(727,3514711),(729,999912380665405587),(730,140754200305824),(731,3547445),(733,19948751844240868136501252),(739,126038486647588836002406441),(747,3514649),(748,3547417),(752,3350811),(755,2576140869556192473976843096408108),(756,1121520016770203793),(757,1013430327178879126),(759,3481897),(762,14352044320389790793794),(763,1783483730447679532),(765,3568500365629886830936063148034636856047058948),(767,14794766178158820032578),(775,972878685320454279),(778,3137847),(781,3547447),(782,14942340130748496445506),(783,936844940499099784),(784,17114652870),(790,3547457),(791,1265563178176782358),(792,28412966877236173258014740),(793,3252551),(799,1819512527802261548),(800,14610298737421724516418),(804,32040223973969267557703684),(805,138552828133500),(807,10330613552982870114321),(812,140203706269879),(813,4685864854622742945817),(814,1153045214162165920),(822,29319919473846178935898120),(823,4685968444562810036279),(829,123709488152729),(833,4686035996358532849689),(837,279253417023766550),(842,2029380556482165260308),(849,14942245541958624911366),(851,3209981195944173182996),(853,262470492037476332793191866409),(854,15385052987364913618985),(856,127008693756039),(858,6247244621162274576897001472032774),(859,136354073264332),(862,9150409305613543809165),(863,765085332285319247030309634092),(874,77380624437267988963786926),(887,1013427027301343385),(889,123708816695429),(891,548888),(903,1387168612170965012),(907,88515182559248),(908,38388006954230545581228102),(919,124834577955048838641868832),(924,4685909891718528278553),(925,1010197459362780702218998349890),(927,31133308234798268361678855),(928,175928370339857),(929,8301958157414907936913),(931,1121515616441466934),(932,886471457400942560273295024160),(933,30528955852337957577236509),(935,238718271262851104),(940,279245718563225617),(942,169328750534692),(943,138555176222816),(950,1148554256769794071),(951,11437553330685045284889),(956,14093884496543895789647),(957,136904230830164),(959,139654687866964),(961,1878047778421514260),(983,136349240836228),(993,732894054785826105828500078600),(1008,117110270566547),(1020,10330568516986596392967),(1030,1720444885033271358),(1031,1540282755446382614),(1032,208923115102330),(1033,10367642179909597126688),(1034,28412966809682178847457288),(1036,1387155418165714969),(1038,3383639),(1039,3383607),(1041,3416445),(1045,1139528367697477686),(1046,15089828501747556081668),(1047,26296165957176866208161800),(1049,3383679),(1050,954847243776589908),(1051,122060489056413),(1053,1387137824704405529),(1055,14563876948),(1056,14563311640),(1058,14563409944),(1060,1387190605624811561),(1061,29319919505397767626555414),(1065,986376289861664908),(1066,140200082071702),(1071,3514721),(1082,140752589619360),(1085,2072660),(1086,262470492037476332793191841836),(1087,2072628),(1090,7674638256169058181253),(1092,3416373),(1098,139104932765880),(1102,9150521906049991196817),(1104,8301994186211859808392),(1106,3383655),(1108,1148541614534819993),(1116,1720444885033402430),(1118,86321730322579),(1119,972861642219094161),(1128,118761551667336),(1129,954848891298914388),(1130,3449175),(1131,1724930340168548422),(1132,38387896201690914952200230),(1133,571987392802979862),(1134,141303955308668),(1135,169328482099236),(1136,26297272838396777641328665),(1139,1441221703438303264),(1140,2576128491667288936085707345477676),(1142,1013431975908941852),(1144,1860038328989663302),(1145,208915598770235),(1148,175928370511897),(1149,4686022494353596063769),(1152,136348636086288),(1155,1013431976244936864),(1160,1153045214363582624),(1161,28412966809694825110355993),(1163,7969822190145430036613),(1164,17114554525),(1166,1391682107537244198),(1173,1265558230038773780),(1181,2629913),(1189,140754199969945),(1200,14093884498192760496183),(1201,9445746394417134698656),(1205,314470321470415540720478142508),(1208,7969822190145161576581),(1210,101167351193623),(1225,1071978770998018193),(1226,1720444884831576111),(1229,16711950520),(1234,1396146124343336982),(1237,10330559509787811454981),(1240,63473212927221098099327446318045315116),(1241,13134550210374361849933),(1257,572024229194088480),(1265,16644784337),(1267,1157562007659970644),(1275,1116979029519540358),(1281,936845490053587077),(1283,1720444885033402462),(1288,8276094660117651752209828521984032),(1292,140754200207544),(1301,972878684850626695),(1309,12617964804669589348377),(1310,169328482099220),(1326,4501446951832146821140),(1330,1720444884832075831),(1337,1720497661725876279),(1338,1396185707164614678),(1343,175926021431321),(1344,1013431976446238880),(1354,68010047175511386971357332),(1355,140200014823574),(1385,8301827550826086908040),(1393,954848886466486293),(1402,1819524075560099884),(1406,115465033918169381509677135),(1408,8302007711856162185352),(1412,1387164214124453908),(1413,139103321718937),(1414,16980385945),(1415,140202833854624),(1417,140752589136025),(1419,14610384314611207356482),(1420,139103321694361),(1436,140200082071575),(1447,1008906931979452512),(1459,136351724003460),(1464,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715010 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c30282e30281 0x284147889d0536 0x204029805706be 0x61c372802301ca) (w 0x2c5c2ff85df0036 0x1f1406083d908a2 0x1f8c1e88193120e 0x1eb4231846708d2)) (q (w 0x116c38487d50fee 0x408d811d029e 0x20622582208047 0x1541af844b0611) (w 0x227418780068107 0x3b404186e50322 0x4a409180e901e2 0x1a9c3c987e10102))) (q (q (w 0x62c22d87f70f5a 0x24644f1846108ba 0x1c2408e84470f8a 0x1f5408d8023100a) (w 0x12c426340838002 0x8ac287856d0eba 0x18fc350882d0a66 0x18741ba821904e2)) (q (w 0x112c47c83210136 0x208c40e88a50c56 0x17442e785d71112 0xdd2044c4a30316) (w 0x49c41680a18896 0x27401587f10112 0x11740c587f70f5a 0x8c402891908c2)))) (q (q (q (w 0x1f142a687e90faa 0x408d811d088e 0x1c2404180b1017a 0x1d7435583208057) (w 0x175c444862b0896 0x2ce409340e58ba2 0x9140db811901ca 0x62c3fb87ad0056)) (q (w 0x8c402846108ba 0x1f142a687e90faa 0x1c24000811d088e 0x2861f880a08057) (w 0x14c050405180a2 0x20c0158051013a 0x1eb422e84611232 0x47438487d50fee))) (q (q (w 0x8c40280010236 0xac0b687e28057 0x116c08d8023100a 0x1cbc21e825c8047) (w 0x217c31384930706 0x1104302860d1112 0xae151830305fa 0x200a041c001060d)) (q (w 0x2863948083089e 0x189c36180c3140d 0x181444485b71066 0x1f142a687e90882) (w 0x156c151830308aa 0xf443fb87ad100a 0x20c40180a10fc6 0xa405c81c501e2))))) (q (q (q (q (w 0x43ea87290046 0x11fc09240838e12 0x2843f187290106 0xf54143889c8107) (w 0x2e6000811c8143 0x281c39784590bcd 0x16dc419885f0d86 0x112c22086050c1a)) (q (w 0x58c2ad830305fa 0x10ec3fb87ad100a 0x8c0c581c501e2 0x15343f480010faa) (w 0x1c2405c84470f8a 0x4a41da80808187 0x2060c5843b0cda 0x19cc58481c90641))) (q (q (w 0x175c2ec88890c56 0x23c2072c18b0ba2 0x17ec22586250432 0x10ec14d85470a76) (w 0x71407880e501da 0x24c24940e58316 0x1834444885f0c4e 0x15407287f08233)) (q (w 0x1fdc04081191612 0x30c48c809d0f5a 0x43ea818b0106 0x1f142a687e90046) (w 0x20638480b9088e 0x1e4c04081ef152d 0x71406180e90d4e 0x43ea80230316)))) (q (q (q (w 0x91442a40818e12 0x1e4c07480c30102 0x1f540c586a7038a 0x20601187090002) (w 0x189c0fb88890e1d 0x16ac2fb814b04ea 0x44a02ac05506be 0x1b941e8809d013e)) (q (w 0x17dc11e84f68187 0x30c122805706be 0x3c4026804f00aa 0x1eb40e2831701d2) (w 0x20c00087d50fee 0x86c3c980810fc6 0x1c2415182fd0606 0x13640280230172))) (q (q (w 0x1b9448080610185 0x1861f480fc80ab 0xf44042801d0931 0x1340c386e50326) (w 0x43ea86830f26 0x20c04087e30046 0x7605c88050e12 0x13da061c4f90735)) (q (w 0x1fa40db855d03f6 0xf6400e80e70186 0xf4402180610f8a 0x15412286e50326) (w 0x1f5440286830f26 0x1c2402681870002 0x2043f180b90046 0x13a435a401d8106)))))) (q (q (q (q (q (w 0x203c181865f0b6e 0x18413687c50ae6 0x3a40888117113a 0x15402d87f9003a) (w 0x1fdc3d686830f26 0x2043f183d10106 0x201401180010faa 0x1340c386e50172)) (q (w 0x99c041401d8e12 0x7600e80810fc6 0x19cc1f881011421 0x1764409834b103a) (w 0x10e09388150b9e 0x21ea026c62d0125 0x156384801d0182 0x3ec2d586250295))) (q (q (w 0x1fc408681ef020a 0x1e4c0c587f70f5a 0xed4028405b863a 0x86402180619096) (w 0x2f43fb87ad00b6 0x2014225843b0162 0x8c0c580010faa 0x1544018709003a)) (q (w 0xdd41f0814a8087 0x10c078882d0b56 0x1fdc3d680a10dca 0x112c21d80b1017a) (w 0x1e4c04187e10316 0x201402a8803063a 0x3043e280010faa 0x152a021c709003a)))) (q (q (q (w 0x2bd443e85ab1026 0xc0c17e804307b6 0x156c0b1843b0896 0x1eb40c580551006) (w 0x2c405e80230fee 0x3043e2854d0fd2 0x1f544028709003a 0x39c48340438002)) (q (w 0x1f8c1e882bd0326 0x1f1405780830086 0x10e384801d0182 0xd1c1a486210fe1) (w 0x1e4a02dc3b51096 0x1fc426b856503de 0x173c04483470082 0xdd4093881507e2))) (q (q (w 0x1eb4225805b00a2 0x15d405880bd0fee 0x1f540c580230876 0x200c2a687e90002) (w 0x1f1448c809d00aa 0x10c384801d0182 0x343d740418106 0x360ea806f03de)) (q (w 0x11ec35b85170cb1 0x23cc258875c80a3 0xc8404d82550bee 0x16dc411853711f2) (w 0x19cc33586690c5a 0xdd410c83b50926 0x343f880510702 0x168c1af87e10bc6))))) (q (q (q (q (w 0x3cc078882d0f26 0x1eb404e804101d2 0x10ec05880bd0fee 0x43ea818b0046) (w 0x154401854d0fd2 0x7406087c51232 0x3602180830e12 0x8e0fa893b0c9d)) (q (w 0x1d3c027826d00c9 0x552020c28b105e 0x227414284f70d7a 0x64402087930fc2) (w 0x20c48c89e3015e 0x340db82450086 0x3043e2854d0fd2 0x15400087d5003a))) (q (q (w 0x1db2020c7090316 0x1b9402c8023105e 0x3412281b70082 0x3043e2854d0fd2) (w 0x43ea8043003a 0x2052006c7090316 0x5b2011c43b00c2 0x343f182bd08e2)) (q (w 0x2bc06087c50086 0x363848083003a 0x15da00ec0130265 0x3dc051404191ae) (w 0x16dc2c08a3d0532 0x258422786cf0092 0x34090828b0172 0x10e00087d5100a)))) (q (q (q (w 0x6604580cd0031 0x41c0c787e10039 0xda00ec0d70512 0x7401bc729089e) (w 0x43ea80490f8a 0x760218793001a 0x20742e384d9007d 0xf8429d844d087a)) (q (w 0x1d043a586250c4e 0xfe0c2846304ee 0x33406d80350055 0xfc37288bf015e) (w 0x1f1441f854d0fd2 0x1fdc3d681850892 0x43ea880508c6 0x1e4c0068107003a))) (q (q (w 0x75c09a401d8086 0x1f1441f87e101ae 0x124015c18f020e 0x43ea801d0e52) (w 0x760218793001a 0x2dc4039833f06dd 0x63c48c819913c6 0x109400e803701ae)) (q (w 0x1243e2401d801a 0x43ea801d006b 0xf940158036803b 0x1f5401a801d001a) (w 0x6414a401d8002 0x1084143807715a6 0x24442564019832e 0x10842ca88a90cba))))))) (q (q (q (q (q (q (w 0x5bc24c402b832e 0xa1c03b8ad30032 0x2d40c186e507ae 0x2c34401802b100a) (w 0x10843c987f7032e 0x66006801d0fc6 0x39c42984ad0931 0x67421082af005e)) (q (w 0x4a015c0d70dde 0xac5b888a1117a 0x3406b801d0fc6 0x23b2009c0190e52) (w 0x28f4302883314e6 0x743f1800d015e 0x208c408852a8033 0x6b4309826d0a0a))) (q (q (w 0x6640748a7511b6 0x4c3e284550032 0x20142cd88030ab6 0xa2c0cb81bd10ea) (w 0x3421583d10f26 0x2c02009c01d0fc6 0x4c144842b00fa 0x4e00e87e3001a)) (q (w 0x126200cc8490fd1 0xaf2015c3d10856 0x11543e2854d0032 0x60c19086271112) (w 0x200c01580e704ee 0x3400981971616 0x1ca4372801d0fc6 0x53c1e888ec8033)))) (q (q (q (w 0xae006801d0fc6 0x1fa2017c2390175 0x1ac43f88091039e 0x1fdc3d680af13ee) (w 0x1f1400980010faa 0x10ac01580e7045a 0x3400e87e30032 0x4d406c81d6806b)) (q (w 0x9dc0178793006a 0x1bcc1168b710f8a 0x4c3d6802b01ce 0x67437288050856) (w 0x1f8c00c8b191006 0x1f1200cc00d003a 0x1ca4070845511a2 0x200c03c83d30856))) (q (q (w 0x1f8c00c81a11616 0x4f2015c00d003a 0x27da017ca2b13ee 0x7f4083813500c6) (w 0xf4c2158013005e 0x1f8c00c81a100f2 0x4e015800d003a 0x1f8c00981bd0019)) (q (w 0x6d41e2400d803a 0x6621782328027 0xdd200ec0ab0df9 0x19ac342812f0e92) (w 0x61c038402b8ba2 0x3cc34181ab08ce 0xd606987dc805f 0xde42a81110089))))) (q (q (q (q (w 0x8c404b89171069 0x45c01b403f831e 0x139c077403790aa 0x206407983fb0c0a) (w 0x11441ec82a70516 0x2c37d4043887e 0x1e0c25a829e8017 0x25ac36486bf0752)) (q (w 0xa3421f84510366 0xf642ad84a314ba 0x76448e8a3c80a3 0x150c00640558516) (w 0x16e00087b900b3 0x81c3ec847f092d 0x266c14187871032 0x9942ce842907a2))) (q (q (w 0xf94000800d0772 0xeac3ec406180b6 0xcbc1038365008e 0x1f340db801f053e) (w 0x167421483d10a82 0xf94060806104ca 0x43e783b900b6 0x1dea00fc00d000a)) (q (w 0x186c2d786cf0ac2 0x7c006876f0c32 0x16e22d8584808f 0x18600680590a51) (w 0x78432f804d0b75 0x244c1fc88151096 0x241c0821900b6 0x2c417c82ad0412)))) (q (q (q (w 0x3ac345843b017a 0x1f043dd87c90316 0xfec03080590f7e 0x1400f804701e6) (w 0x144c0064047801a 0x12945714047808e 0x3cc0d586950f92 0x11c02c800d003e)) (q (w 0x1340be84a0809b 0x11c006842907a2 0x280a023c00d0a26 0x8c1d986dd050e) (w 0x2f405882191096 0x44408b81c5008a 0x1c6c17c82c101d2 0x113c0b1843b0896))) (q (q (w 0x62c3cc87c108c6 0xd7419e83688047 0xab400180750012 0xac418a80370776) (w 0x1f24001c283000a 0x1efc21487bb0046 0x156429f85430f8e 0x1400080470506)) (q (w 0x10a011c00d003e 0xd43ef8453005e 0x111c01c83e50f12 0x34002801f0076) (w 0x64c3a38874806f 0x3422a865b0e2a 0xdc00f803b088e 0x10c02540478046)))))) (q (q (q (q (q (w 0xa2c40c860509ce 0x10e01d844707b2 0xec00684a5052d 0x8c0218797006e) (w 0x197a023c047003e 0xd2402883f3043e 0x1f7c3ed801b08d2 0xf9400280350f42)) (q (w 0x111c06083d90072 0xec21f800d0a82 0xa0c4cd801f0046 0x1f9a025c00d008e) (w 0x111c00080038006 0x11c00f80230076 0xa0c4cd804b001a 0x1b52025c00d008e))) (q (q (w 0x1ec143861f077a 0x5f4002806b07aa 0xa0c09085751336 0x12e025800d008e) (w 0xa0c025899b0005 0x8c01d8447008e 0xe006801f0002 0x8e3ca87390ebd)) (q (w 0xdc28980f30355 0x3400f80030b3a 0x1f7c0178788808f 0x8c023818b02fe) (w 0x7c001859d0b2e 0x164401b877f001a 0xbe00680030b3a 0xc2cb800104d1)))) (q (q (q (w 0x150c01a4037801a 0x1de41144047800a 0x16bc31686cd0642 0x86442583f90cbe) (w 0x156c07580bd0162 0x58c17e844b0876 0x1e644ba804b88c6 0x118c0b180590f82)) (q (w 0xdc00f8283088e 0x165c2ce802f008e 0x1c62026c00d0006 0x6c23485070692) (w 0x150c3dd83d9087e 0x11c02687a10fbe 0x34001859d0b2e 0x13da01bc037003e))) (q (q (w 0x1ec442809f169e 0x3e4035828707aa 0x48401b817d0316 0xbc14180030b3a) (w 0x47c3f3402f801a 0x16442ce802f11ba 0xe82001c00d0006 0x406e85971432)) (q (w 0x26c2017c00d000a 0x1b3c112843b0606 0x156c0b1844b0376 0x128c01183ad03b6) (w 0x1e2c2cb81b709b2 0x1e3c3c2854d1432 0x62c23184eb0092 0xbc006801f07f6))))) (q (q (q (q (w 0x8e0018121058e 0x1d7c44a899b0079 0xb742a687da806f 0x8c017899b0f12) (w 0x340908003058e 0x1e2404387ba807b 0xdc01e899b0fbe 0x4163802f0046)) (q (w 0x8e0018121001a 0x266c2a1853f0069 0xc00682c7000a 0xc8c034402f8242) (w 0x34011801f0086 0x8e02c802f0006 0x4011882b01a1 0x34163899b00b2))) (q (q (w 0x161a011c0030242 0x20b41ba85ab07c2 0x4c07680f10896 0x14a40c5804b0876) (w 0x1243df87c10f32 0x7c001800d000a 0xe1c38d401380b2 0x192c0db82071076)) (q (w 0x10a42a0853f0f7a 0x43dd83d10b3a 0x4c02c800d0006 0x10a40c985e8805f) (w 0xd439186e1006f 0xe402c800d000a 0xec060806d08aa 0xd6001801f005e)))) (q (q (q (w 0x11a428383490081 0x8f4361812a807b 0x2d3c14f80850b6e 0x13d200bc017036a) (w 0x20b42ae80330362 0x1a5c1ba83d90c92 0x30421f84510bea 0x1f0c50340338076)) (q (w 0x20cc0d185ef07e6 0x116c302860b103a 0x15c0da8017053e 0x115438f86df0066) (w 0x17d434b81cf00da 0xf642ad803d08a2 0x5e01d80c1087e 0x5f400b859d0b69))) (q (q (w 0x4c011800d0036 0xd401e8003087e 0xbc1ec803b0ab6 0xdc3714017803e) (w 0x17a200dc7df0e4a 0x1e8436c87170852 0x1154036801b002e 0x3040098003001a)) (q (w 0x4e00f802f0076 0x5e00285430f7d 0x6e00680130efd 0x32017c53f0019) (w 0x8414f40338a82 0xedc356873f08c2 0x6dc26c802b1112 0x241c080330f7a)))))))) (q (q (q (q (q (q (q (w 0x5c18a82b1055a 0x3400d85910046 0xbc325818b0876 0xc3e087990002) (w 0x1eea00bc059003e 0x5c02c87c902be 0x5e009800d0046 0x1ffc3da81cf0b49)) (q (w 0x3400180050fea 0x5c00f80c10026 0x73c01987da8027 0x57c3ee87df0f42) (w 0x3040118003000a 0x5c00f803b088e 0x234a001c00d0026 0x1bec00c89e7007e))) (q (q (w 0xc420800d00b2 0x1a042f7820a8027 0x237c124860b08d6 0x15043de81b709b2) (w 0x1efc3e0800b03b2 0x34002801300b2 0x4e0008003003a 0x156c46c845b0261)) (q (w 0x1f2200bc28b0602 0x15641e88017037a 0xb6443d81d90ebe 0x1efc37d800b085a) (w 0x4c012859d00b2 0x4001800d000a 0xec22380248017 0x4001801d0016)))) (q (q (q (w 0x3400181fe8027 0x28f41c584a08033 0x10a414182070dea 0x4c2ce899b07a2) (w 0x74005803b0e1a 0x6e00680030002 0xc00e80490015 0x1294375401f8002)) (q (w 0x3400d801308aa 0xc00e800b0076 0x167404a401b8002 0xd6400f8025108a) (w 0x1c1400c801b039e 0x2c37b80050e06 0x340008003003a 0x252c16880dc8033))) (q (q (w 0x2c01c80050fea 0x16740008003003a 0x3400c801305b2 0x31422880c6800b) (w 0xa2c02a84fb016e 0x4c006801905b2 0xec2ad83d9007a 0x4001801d0016)) (q (w 0x115458987148037 0x74005803b0036 0xb4400280010006 0x64009859d1296) (w 0x2c4c396401b801a 0x74005803b08aa 0x4c2ce80010006 0x5a00fc00d0032))))) (q (q (q (q (w 0x7c00d878f03b2 0x144a583d105a2 0xc00e800b0076 0x4c16c859d0002) (w 0x4c0de800d0032 0x7a415f40018032 0xaf4053808c8007 0x112002c193083a)) (q (w 0x403f400b80be 0x4e000887e801b 0xbc200bc00105cd 0x416d40198002) (w 0x7e00081ca8037 0x38a010c0010549 0x406540238002 0xae00082f4804b))) (q (q (w 0x2b2017c0010061 0x419440318002 0xd600083428067 0x80201bc00100b9) (w 0x406740398002 0xfe00082c8807b 0x352020c0010595 0x406f40438002)) (q (w 0x126000815a808f 0xb4a025c00103cd 0x40e3404d8002 0x156000815680a3) (w 0xb1200ac0010029 0x40e040578002 0x4d41b3800a8003 0x9409b400b8086)))) (q (q (q (w 0x183c01980ff008a 0x4e0098802804b 0x29d2019c0470089 0xa4415585e1014a) (w 0x1f12022c87d06ea 0x111c0154047802e 0xca023c0470fc6 0x340234033807a)) (q (w 0x12f427880a8808f 0x13642ad830d075e 0x1f1202cc1d90602 0x5d202dc017088e) (w 0x78a02ec05703da 0x64c008405f88ae 0x6400687e88023 0x16011800480c3))) (q (q (w 0x266a011c04b0ab1 0x25c413e40418082 0x65c08480350276 0xd60238415009a) (w 0x10541e8819712c5 0x12e02380390b36 0x1fc40b48a810011 0x13c3728277041a)) (q (w 0x17ac01881350016 0x11e400684150086 0x19ec1a38109032e 0x2400787288013) (w 0x1840258047001a 0x10c54a4009806a 0x43c01f87c50542 0x11c20a8793002e)))))) (q (q (q (q (q (w 0x260258009001a 0x74004800d0e11 0x123c047810a8013 0x123c0858337008e) (w 0x44150400b808e 0x3e02380270f8a 0x176441182410205 0x1b3c364862d0c36)) (q (w 0x34007800a8023 0x3c07a87d4801f 0x11543dc401d808e 0x11c2ce8023083e) (w 0x5fc02c40238e3a 0x1c740118047091e 0x1e74030800b003a 0x1043c383390fa2))) (q (q (w 0x3c02380090faa 0x1c2442280248013 0x134023848f032e 0x14023400b8e12) (w 0xc3402f89d2801f 0x243948029034e 0x156c18087ad0fee 0x594002801d80c2)) (q (w 0x240798121008e 0x22e2011c0610ab6 0x20cc19a82b3025a 0x29fc3944025903e) (w 0x1fc40128625001e 0xc040798023001f 0x241f783071006 0x8e00580570f26)))) (q (q (q (w 0xcd415984c51171 0x9e2013c81f1066 0x187418c86030296 0x1ae433c84591366) (w 0x128c0b280270c4a 0x156c18080f300c2 0x24341846708d2 0x14ac10780988063)) (q (w 0x134c1eb8287042a 0x23840c383470dca 0x5ac4ca825b11ce 0x11a415088b90a0a) (w 0x1144312868308ce 0x1eb401887f1004a 0x1e4c07983010fee 0x156c01187c500ae))) (q (q (w 0xfbc00583071006 0x6600c80470012 0x11451d81dd0699 0x1b2c30d88d50566) (w 0x18cc00c86cf0d92 0x1ae422c84510c82 0x119c01887f1004a 0xf64149868308d2)) (q (w 0x1eb43fb80230f8a 0x1842ad830101e6 0x241f783071006 0x6600580570f26) (w 0x1ca400e850911f5 0x3cc0908047000a 0x3cc007855b0012 0xfbc18388030602))))) (q (q (q (q (w 0x2c02b87930012 0x130c26088e0801f 0x23a430d82368047 0x8c532866f0d9e) (w 0x9c35c845908a2 0x156c18080f30946 0x2434183d900c2 0x11a4233837f0047)) (q (w 0x6400787c50d06 0x15c3c983071006 0x1fdc005800907de 0x8c018400f8f5a) (w 0x265430a89a48033 0x156c18c814b04f2 0x180c180800901e6 0x1ae422884590c3a))) (q (q (w 0x643f880250c4a 0xc04341846908ce 0x1eb43fb806101e6 0x5c3e2802b0ab6) (w 0x2d9a005c00b0012 0xcc01082c100a2 0xc017401980ba 0x6a401940038032)) (q (w 0x6c00f802116ce 0x1e4c00180670002 0x5c3e282a10016 0x11a000c00f0056) (w 0x9dc18c4003961a 0x1bcc5b888bf0dca 0x1ca402188ed01ce 0x116c476400b87a2)))) (q (q (q (w 0xc01c855b0af6 0xf443c987090602 0x18b4005400f808e 0x123c422800f0d9e) (w 0x1e4c3848301008e 0x5c3e284550002 0xdc38480030072 0x74a001c0470e12)) (q (w 0xc04014801d04de 0x50c3a185b28017 0xb2007c89d007a 0xbc0a28159106e) (w 0x264c007827f000e 0x2994372845b0a0a 0x442188683068e 0x143e2811507a2))) (q (q (w 0x200c2ad800b0326 0xfbc0238301060e 0x3cc09087f70002 0x1600480030f26) (w 0x54c4068afd0e75 0x18942d6881d1066 0xc7c05f80b301e2 0xf6413b87590862)) (q (w 0x156c4e940078076 0x32444e400b8076 0x3e024805516ce 0x3c017831102f1) (w 0x1c372800b08b6 0x64c00a87ad0fee 0x11c1e8803b0542 0x2e3178126800f))))))) (q (q (q (w 0x16ac199892b1355 0xf6407880ed0d46 0x18c402986a2801f 0x11a41a0400b8016) (w 0xbf457a800f0016 0xec2ad83db0606 0x1f1400380610012 0xc0028015002e)) (q (w 0x2400087f70f5a 0x16c0094001801a 0xc09f87e28007 0x1600087d5100a) (w 0x64c0008b0f1009 0x1ca400187e308fe 0x201400b87c50526 0x68001000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h46 h58 h59 h64 h79 h100 h116 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715010 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R Z2218 u105 105),Z3546⟩,⟨Z284,Z1220,Z2420,Z3783⟩,⟨Z541,(R u32 Z1560 32),(R u120 Z2795 120),Z3932⟩,⟨Z790,Z1905,(R (R Z3258 u123 123) u125 125),Z4051⟩⟩,⟨⟨(R u1 Z44 1),(R Z1039 u116 116),Z2262,Z3610⟩,⟨Z406,(R u122 Z1332 122),(R Z2487 u110 110),Z3824⟩,⟨Z565,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u120 Z2894 120),Z3953⟩,⟨Z821,(R u37 Z1972 37),Z3318,Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1080 21),(R u46 Z2336 46),Z3665⟩,⟨Z475,(R (R Z1390 u89 89) u123 123),Z2600,Z3878⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1754 100),(R u122 (R u121 Z2974 121) 122),Z3998⟩,⟨Z920,Z2046,Z3372,Z4118⟩⟩,⟨⟨Z173,(R u85 Z1157 85),Z2387,Z3746⟩,⟨Z503,(R Z1446 u96 96),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3911⟩,⟨(R u79 Z756 79),(R u100 Z1853 100),(R u57 Z3117 57),Z4023⟩,⟨Z956,(R u57 Z2080 57),Z3449,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1011 u28 28),Z2250,Z3566⟩,⟨Z293,(R Z1229 u96 96),(R u79 Z2426 79),Z3789⟩,⟨(R u79 Z545 79),(R Z1579 u15 15),Z2824,(R Z3937 u60 60)⟩,⟨Z795,(R u46 (R u37 Z1913 37) 46),(R Z3262 u123 123),Z4056⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1052 21),(R u100 Z2266 100),Z3616⟩,⟨(R u65 Z434 65),Z1352,Z2542,Z3835⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R u120 (R Z2907 u116 116) 120),(R Z3958 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),Z3323,Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1106 85),(R u46 Z2342 46),Z3689⟩,⟨Z486,Z1423,(R Z2616 u59 59),Z3882⟩,⟨Z651,Z1782,(R u122 (R u121 Z2978 121) 122),Z4002⟩,⟨Z925,(R u100 Z2050 100),Z3424,Z4123⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1168 85),Z2399,Z3758⟩,⟨Z512,(R u85 Z1481 85),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨(R u79 Z762 79),(R (R u100 Z1867 100) u116 116),Z3158,Z4032⟩,⟨Z967,(R u46 Z2135 46),Z3508,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1016,(R u100 Z2254 100),Z3572⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),(R u46 Z2439 46),Z3795⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),(R u120 Z2837 120),Z3943⟩,⟨(R u79 Z805 79),(R u101 Z1938 101),(R u120 Z3295 120),Z4060⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1064 85),Z2272,Z3632⟩,⟨Z462,(R (R Z1365 u28 28) u59 59),Z2554,Z3866⟩,⟨Z610,Z1729,(R u57 Z2923 57),Z3982⟩,⟨Z894,Z2009,Z3331,Z4099⟩⟩,⟨⟨Z146,(R u85 Z1112 85),(R u46 Z2346 46),Z3713⟩,⟨Z492,Z1430,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3895⟩,⟨Z705,(R u100 Z1797 100),(R u122 (R u121 Z2982 121) 122),(R Z4011 u60 60)⟩,⟨Z936,(R u120 (R u100 Z2054 100) 120),Z3433,Z4127⟩⟩,⟨⟨Z181,(R u32 Z1190 32),Z2411,Z3763⟩,⟨Z521,Z1543,Z2770,Z3922⟩,⟨(R u79 Z770 79),(R u37 Z1873 37),(R u122 Z3202 122),Z4037⟩,⟨Z972,Z2188,Z3515,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1029,(R u100 Z2258 100),Z3578⟩,⟨Z401,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2483 u110 110),Z3816⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u120 Z2841 120),Z3948⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),Z3302,Z4081⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1073 85),(R u46 Z2330 46),Z3645⟩,⟨Z471,Z1373,(R Z2563 u58 58),Z3873⟩,⟨Z615,(R u100 Z1749 100),(R u57 Z2927 57),Z3986⟩,⟨Z899,(R u100 Z2042 100),Z3341,Z4114⟩⟩,⟨⟨Z158,(R u21 Z1140 21),(R u46 Z2353 46),Z3719⟩,⟨Z499,Z1440,Z2651,Z3904⟩,⟨(R Z721 u110 110),Z1808,(R (R Z3103 u116 116) u123 123),Z4015⟩,⟨Z945,(R u57 Z2067 57),Z3439,Z4132⟩⟩,⟨⟨(R u100 Z185 100),(R Z1205 u56 56),(R u79 Z2415 79),Z3775⟩,⟨(R Z533 u15 15),Z1553,(R u120 Z2791 120),Z3927⟩,⟨(R u79 Z774 79),(R u101 Z1890 101),(R (R Z3233 u59 59) u64 64),Z4045⟩,⟨Z985,(R (R Z2195 u44 44) u59 59),Z3522,(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4165 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R (R Z2219 u105 105) u123 123),Z3550⟩,⟨Z287,(R u120 Z1221 120),(R u79 Z2421 79),Z3784⟩,⟨Z542,(R u32 Z1562 32),Z2804,Z3933⟩,⟨(R u32 Z791 32),(R u46 (R u37 Z1907 37) 46),(R (R Z3259 u123 123) u125 125),Z4052⟩⟩,⟨⟨(R u1 Z45 1),(R Z1040 u116 116),(R u100 Z2263 100),Z3613⟩,⟨(R u1 Z408 1),(R u122 Z1334 122),(R u57 Z2490 57),Z3825⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2900 120),Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3319,Z4086⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),(R u46 Z2339 46),Z3666⟩,⟨Z478,(R (R Z1391 u89 89) u123 123),Z2601,Z3879⟩,⟨(R u79 Z645 79),Z1756,(R u122 (R u121 Z2975 121) 122),Z3999⟩,⟨Z921,(R u120 Z2047 120),Z3401,Z4119⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1159 85),Z2388,Z3749⟩,⟨Z504,Z1447,(R u37 (R u21 Z2710 21) 37),Z3912⟩,⟨(R u79 Z757 79),(R u100 Z1859 100),(R u57 Z3118 57),Z4024⟩,⟨Z957,(R u57 Z2083 57),Z3500,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1013 u28 28),(R u100 Z2251 100),Z3568⟩,⟨(R u79 Z331 79),(R u57 Z1239 57),(R u79 Z2427 79),Z3791⟩,⟨Z546,(R u79 Z1591 79),Z2826,Z3938⟩,⟨(R u32 Z796 32),(R u101 Z1932 101),(R (R Z3263 u123 123) u125 125),Z4057⟩⟩,⟨⟨(R u65 Z65 65),(R u21 (R Z1059 u5 5) 21),(R u100 Z2267 100),Z3618⟩,⟨(R u65 Z443 65),Z1358,Z2545,Z3841⟩,⟨Z593,(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2908 u116 116) 120),Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3325,Z4094⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1107 85),(R u46 Z2343 46),Z3707⟩,⟨Z488,Z1424,(R Z2618 u59 59),Z3883⟩,⟨Z654,Z1785,(R u122 (R u121 Z2979 121) 122),Z4003⟩,⟨Z926,(R u120 Z2051 120),Z3427,Z4124⟩⟩,⟨⟨Z178,(R u85 Z1169 85),(R Z2404 u15 15),Z3759⟩,⟨Z515,(R (R Z1496 u89 89) u125 125),(R u101 (R u85 Z2736 85) 101),Z3918⟩,⟨(R u79 Z764 79),(R (R u100 Z1868 100) u116 116),(R u46 Z3166 46),Z4033⟩,⟨Z969,(R (R Z2141 u44 44) u58 58),Z3509,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,Z2255,Z3574⟩,⟨Z371,(R u57 Z1251 57),(R (R Z2460 u44 44) u64 64),Z3799⟩,⟨(R u79 Z551 79),Z1597,(R u120 Z2838 120),Z3944⟩,⟨(R u79 Z807 79),(R u101 Z1941 101),Z3296,(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1065 85),Z2276,Z3635⟩,⟨Z463,(R (R Z1366 u28 28) u59 59),Z2557,Z3868⟩,⟨Z612,Z1732,(R u57 Z2924 57),Z3983⟩,⟨Z896,Z2011,Z3333,Z4100⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R u46 Z2347 46),Z3715⟩,⟨Z496,Z1434,(R (R Z2643 u113 113) u116 116),Z3896⟩,⟨Z718,(R u100 Z1799 100),(R u122 Z3090 122),(R Z4012 u60 60)⟩,⟨Z941,(R u100 Z2055 100),Z3434,Z4128⟩⟩,⟨⟨(R u100 Z182 100),(R u32 Z1193 32),(R u79 Z2412 79),Z3764⟩,⟨Z522,Z1546,Z2771,Z3923⟩,⟨(R u79 Z771 79),(R u37 Z1879 37),(R (R Z3208 u110 110) u125 125),Z4039⟩,⟨Z980,(R (R Z2191 u44 44) u59 59),Z3517,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1032,Z2259,Z3579⟩,⟨Z403,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2484 u110 110),Z3817⟩,⟨(R u79 Z557 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2858,Z3950⟩,⟨Z814,(R u37 Z1961 37),(R u120 Z3304 120),Z4082⟩⟩,⟨⟨(R u1 Z92 1),(R u85 (R Z1075 u69 69) 85),(R u46 Z2332 46),Z3651⟩,⟨Z472,Z1375,(R Z2565 u58 58),Z3874⟩,⟨Z616,(R u100 Z1750 100),(R u57 Z2928 57),Z3995⟩,⟨Z901,(R u120 (R u100 Z2043 100) 120),Z3351,Z4115⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1142 21),Z2382,Z3721⟩,⟨Z500,(R Z1441 u96 96),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3905⟩,⟨(R Z723 u110 110),Z1811,(R u57 Z3106 57),Z4016⟩,⟨Z946,(R u57 Z2070 57),Z3443,Z4133⟩⟩,⟨⟨(R u100 Z186 100),Z1214,Z2416,Z3776⟩,⟨(R Z534 u15 15),(R u32 Z1554 32),(R u120 Z2792 120),Z3929⟩,⟨(R u79 Z775 79),(R u101 Z1894 101),(R (R Z3234 u59 59) u64 64),(R Z4047 u60 60)⟩,⟨Z988,(R Z2196 u59 59),Z3524,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R (R Z2220 u105 105) u123 123),Z3563⟩,⟨Z288,(R u120 Z1224 120),(R u79 Z2424 79),Z3786⟩,⟨(R u79 Z543 79),Z1566,Z2806,Z3934⟩,⟨(R u32 Z793 32),(R u46 (R u37 Z1910 37) 46),(R (R Z3260 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R u65 Z62 65),(R Z1041 u116 116),(R u100 Z2264 100),Z3614⟩,⟨(R u1 Z417 1),(R Z1335 u89 89),Z2511,Z3830⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u120 Z2905 120),Z3955⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3321,Z4088⟩⟩,⟨⟨(R u65 Z117 65),(R Z1102 u30 30),(R u46 Z2340 46),Z3668⟩,⟨Z479,(R (R Z1393 u89 89) u123 123),Z2613,Z3880⟩,⟨(R u79 Z647 79),Z1763,(R u122 (R u121 Z2976 121) 122),Z4000⟩,⟨Z922,(R u100 Z2048 100),Z3410,(R Z4121 u60 60)⟩⟩,⟨⟨Z175,(R u85 Z1166 85),Z2390,Z3752⟩,⟨Z506,(R Z1470 u30 30),(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩,⟨(R u79 Z760 79),(R (R u100 Z1865 100) u116 116),(R u57 Z3124 57),Z4025⟩,⟨Z959,Z2117,Z3505,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1014 u28 28),Z2252,Z3569⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),(R u79 Z2428 79),Z3792⟩,⟨Z547,Z1592,(R Z2829 u56 56),Z3939⟩,⟨(R u32 Z797 32),(R u101 Z1934 101),(R u120 Z3292 120),Z4058⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1060 85),Z2268,Z3619⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1363 u28 28) u59 59),Z2548,Z3854⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2910 u116 116) 120),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z3327,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),(R u46 Z2344 46),Z3708⟩,⟨Z489,Z1428,Z2639,Z3885⟩,⟨(R u79 Z660 79),(R Z1788 u36 36),(R u122 (R u121 Z2980 121) 122),Z4004⟩,⟨Z930,Z2052,Z3430,Z4125⟩⟩,⟨⟨Z179,Z1182,(R Z2406 u15 15),Z3760⟩,⟨Z516,Z1532,(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨(R u79 Z766 79),(R (R u100 Z1869 100) u116 116),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4034⟩,⟨Z970,(R (R Z2165 u105 105) u110 110),Z3510,Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1023,Z2256,Z3575⟩,⟨Z372,Z1288,Z2467,Z3800⟩,⟨Z554,(R u79 Z1598 79),(R u120 Z2839 120),Z3945⟩,⟨(R u79 Z808 79),(R Z1957 u110 110),(R u120 Z3298 120),Z4063⟩⟩,⟨⟨Z88,(R u85 Z1066 85),(R u46 (R u37 Z2278 37) 46),Z3639⟩,⟨Z465,(R Z1367 u59 59),Z2560,Z3870⟩,⟨Z613,(R Z1734 u36 36),(R u57 Z2925 57),Z3984⟩,⟨Z897,Z2020,Z3337,Z4101⟩⟩,⟨⟨Z152,(R u21 Z1131 21),(R u46 Z2348 46),Z3716⟩,⟨Z497,Z1435,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3899⟩,⟨(R Z719 u110 110),(R u100 Z1800 100),(R u122 Z3091 122),Z4013⟩,⟨Z943,(R u120 (R u100 Z2056 100) 120),Z3436,(R Z4130 u60 60)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1196 32),Z2413,Z3767⟩,⟨Z528,(R Z1547 u96 96),(R Z2776 u56 56),Z3924⟩,⟨(R u79 Z772 79),(R u37 (R Z1888 u5 5) 37),Z3211,Z4041⟩,⟨Z982,(R (R Z2193 u44 44) u59 59),Z3519,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1037 u116 116),(R u100 Z2260 100),Z3589⟩,⟨Z404,(R (R Z1312 u28 28) u58 58),(R Z2485 u110 110),Z3820⟩,⟨Z558,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u120 Z2888 120),Z3951⟩,⟨Z816,(R u37 Z1969 37),(R u120 Z3307 120),Z4083⟩⟩,⟨⟨(R u1 Z102 1),Z1076,(R u46 Z2333 46),Z3661⟩,⟨Z473,(R Z1388 u89 89),(R (R Z2590 u113 113) u116 116),Z3875⟩,⟨Z617,(R u100 Z1751 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3996⟩,⟨Z902,(R u100 Z2044 100),Z3353,Z4116⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1144 21),Z2383,Z3722⟩,⟨Z501,(R Z1442 u96 96),(R (R Z2669 u56 56) u60 60),Z3907⟩,⟨(R u79 Z751 79),Z1817,(R u57 Z3111 57),Z4017⟩,⟨Z953,(R u57 Z2074 57),Z3445,Z4134⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z1215 120),(R u79 Z2417 79),Z3778⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),(R u120 Z2793 120),Z3930⟩,⟨Z777,(R u101 Z1898 101),(R (R Z3236 u59 59) u64 64),Z4048⟩,⟨Z989,Z2201,Z3525,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4167,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1010 u28 28),(R Z2221 u123 123),Z3564⟩,⟨Z291,(R u120 Z1227 120),Z2425,Z3787⟩,⟨(R u79 Z544 79),Z1571,Z2823,Z3935⟩,⟨(R u32 Z794 32),(R u37 Z1911 37),(R Z3261 u125 125),Z4055⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1044 21),Z2265,Z3615⟩,⟨Z429,Z1341,Z2541,Z3833⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u120 (R Z2906 u116 116) 120),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),Z3322,Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1103 85),(R u46 Z2341 46),Z3670⟩,⟨Z481,Z1422,(R Z2615 u59 59),Z3881⟩,⟨(R u79 Z648 79),Z1765,(R u122 (R u121 Z2977 121) 122),Z4001⟩,⟨Z923,(R u120 (R u100 Z2049 100) 120),Z3412,Z4122⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1167 85),Z2394,Z3756⟩,⟨Z510,(R u85 Z1475 85),(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R u79 Z761 79),(R u100 Z1866 100),Z3129,(R Z4031 u60 60)⟩,⟨Z962,(R u46 Z2124 46),Z3506,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1015 u28 28),Z2253,Z3570⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),Z2435,Z3794⟩,⟨Z548,(R u79 Z1595 79),(R Z2830 u56 56),Z3942⟩,⟨(R u79 Z804 79),(R u101 Z1937 101),Z3293,Z4059⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1061 85),(R u100 Z2269 100),Z3620⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),Z2553,Z3861⟩,⟨Z607,Z1712,(R u120 (R Z2911 u116 116) 120),Z3981⟩,⟨Z883,(R u101 Z1998 101),Z3328,(R Z4098 u60 60)⟩⟩,⟨⟨Z141,(R u85 Z1110 85),(R u46 Z2345 46),Z3712⟩,⟨Z491,Z1429,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3886⟩,⟨Z671,(R u100 Z1796 100),(R u122 (R u121 Z2981 121) 122),Z4008⟩,⟨Z934,(R u120 Z2053 120),Z3432,Z4126⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1187 32),Z2409,Z3762⟩,⟨Z520,Z1536,Z2753,Z3921⟩,⟨(R u79 Z768 79),(R (R u100 Z1870 100) u116 116),(R u122 Z3197 122),Z4036⟩,⟨Z971,Z2170,Z3512,Z4149⟩⟩⟩,⟨⟨⟨Z35,Z1026,(R u100 Z2257 100),Z3577⟩,⟨Z396,Z1296,(R Z2482 u110 110),Z3810⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),(R u120 Z2840 120),Z3947⟩,⟨(R u79 Z810 79),Z1958,(R u120 Z3301 120),Z4064⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1068 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3641⟩,⟨Z469,Z1372,(R Z2562 u58 58),Z3871⟩,⟨Z614,(R Z1735 u36 36),(R u57 Z2926 57),Z3985⟩,⟨Z898,(R (R Z2034 u36 36) u56 56),Z3339,Z4102⟩⟩,⟨⟨Z155,(R u21 Z1133 21),(R u46 Z2349 46),Z3718⟩,⟨Z498,Z1436,(R (R Z2645 u116 116) u123 123),Z3901⟩,⟨(R Z720 u110 110),(R u100 Z1801 100),(R u122 Z3094 122),Z4014⟩,⟨Z944,(R u120 Z2057 120),Z3437,Z4131⟩⟩,⟨⟨Z184,(R u32 Z1199 32),Z2414,Z3773⟩,⟨Z532,(R Z1548 u96 96),(R Z2777 u56 56),Z3926⟩,⟨(R u79 Z773 79),(R u101 Z1889 101),(R (R Z3232 u59 59) u64 64),Z4042⟩,⟨Z983,(R (R Z2194 u44 44) u59 59),Z3521,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1038 u116 116),Z2261,Z3591⟩,⟨Z405,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2486,Z3823⟩,⟨Z562,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u120 Z2893 120),Z3952⟩,⟨Z818,(R u37 Z1970 37),Z3317,Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1077 21),(R u46 Z2335 46),Z3663⟩,⟨Z474,(R (R Z1389 u89 89) u123 123),Z2594,Z3876⟩,⟨(R (R Z640 u5 5) u15 15),(R u100 Z1753 100),(R u122 (R u121 Z2973 121) 122),Z3997⟩,⟨Z903,(R u120 Z2045 120),Z3359,Z4117⟩⟩,⟨⟨Z172,(R u85 Z1156 85),Z2385,Z3724⟩,⟨Z502,(R Z1443 u96 96),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3909⟩,⟨(R u79 Z753 79),(R u100 Z1849 100),(R u57 Z3112 57),Z4021⟩,⟨Z954,(R u57 Z2076 57),Z3446,Z4135⟩⟩,⟨⟨(R Z269 u5 5),(R u120 Z1218 120),(R u79 Z2418 79),Z3780⟩,⟨(R u79 Z539 79),(R u32 Z1558 32),(R u120 Z2794 120),Z3931⟩,⟨(R u32 Z789 32),(R u101 (R Z1904 u69 69) 101),(R Z3237 u59 59),Z4049⟩,⟨Z990,(R (R Z2217 u105 105) u123 123),Z3531,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
