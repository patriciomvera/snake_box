import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2635751 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288719377) (lf 7584129065) (lf 125356540198966)) (node (lf 82208726765350394861289480) (lf 69823216705591) (lf 1720444884026638398) (lf 82208726765350394861289480)) (node (lf 7969714099905612644488) (lf 14966972615) (lf 3506485) (lf 7969714099905612644488)) (node (lf 55528894341157) (lf 121510330736797) (lf 3383707) (lf 55528894341157))) (node (node (lf 10000343173) (lf 3691421747) (lf 110016382146554406048989228) (lf 17046683715)) (node (lf 15944596496389) (lf 565315) (lf 3195139) (lf 15944596496389)) (node (lf 51129237069845) (lf 132506252353741) (lf 3547567) (lf 51129237069845)) (node (lf 127004935774343) (lf 140202833862871) (lf 100065759117336) (lf 127004935774343))) (node (node (lf 1122313) (lf 105015777091751) (lf 62129856946225) (lf 125359358771296)) (node (lf 47830433718291) (lf 127008023044231) (lf 3227925) (lf 47830433718291)) (node (lf 999887088542466190) (lf 118761685827734) (lf 3318163) (lf 999887088542466190)) (node (lf 1532077) (lf 53332689952801) (lf 139648446742556) (lf 1532077))) (node (node (lf 9887797121270329483268) (lf 11585104751532957909018) (lf 2039929) (lf 16643981419)) (node (lf 118207768879239) (lf 7315628109) (lf 3195173) (lf 118207768879239)) (node (lf 10805780625) (lf 8255135771) (lf 3252619) (lf 10805780625)) (node (lf 8707709976289488437388) (lf 7449927719) (lf 14228455464) (lf 8707709976289488437388)))) (node (node (node (lf 1335429) (lf 7583703085) (lf 925737) (lf 139650191573046)) (node (lf 7674566190327676371080) (lf 140200551866551) (lf 1153061708313116862) (lf 7674566190327676371080)) (node (lf 7969822190145161560200) (lf 16040714383) (lf 3424567) (lf 7969822190145161560200)) (node (lf 99517145063557) (lf 53332690034775) (lf 83572547584016) (lf 99517145063557))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 1957999) (lf 15436775526)) (node (lf 10182728842672787832836) (lf 1630403) (lf 3293443) (lf 10182728842672787832836)) (node (lf 10478164982626875817996) (lf 1080987069898670284) (lf 3195211) (lf 10478164982626875817996)) (node (lf 26940786663461) (lf 17114603743) (lf 125354526933016) (lf 26940786663461))) (node (node (lf 2751602697) (lf 101167352037526) (lf 1153054011731607728) (lf 136354475212896)) (node (lf 47832446984211) (lf 745551) (lf 3326231) (lf 47832446984211)) (node (lf 999903581216882830) (lf 119311441764505) (lf 3490145) (lf 999903581216882830)) (node (lf 1417261) (lf 1585320401457250336) (lf 1736739) (lf 1417261))) (node (node (lf 95118293082253) (lf 104466222637210) (lf 140754200232120) (lf 136355548954736)) (node (lf 118209782145171) (lf 14832771277) (lf 3227943) (lf 118209782145171)) (node (lf 123705863938201) (lf 6510321755) (lf 3449251) (lf 123705863938201)) (node (lf 4228243495) (lf 130857387475110) (lf 11275165736) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 91882494582086001678942224) (lf 1007723) (lf 15033172035)) (node (lf 1543675923) (lf 17114325175) (lf 141304358904033) (lf 1543675923)) (node (lf 10537361555) (lf 5436448785) (lf 3391803) (lf 10537361555)) (node (lf 30239321546759) (lf 69825498701903) (lf 14228258832) (lf 30239321546759))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 140203907735783) (lf 16644735096)) (node (lf 86321931657349) (lf 117111747289221) (lf 3449251) (lf 86321931657349)) (node (lf 8117414157133615890572) (lf 1761367) (lf 3391821) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 140202699579599) (lf 139648178307096) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 136901614297241) (lf 679987) (lf 15772450916)) (node (lf 10256777044238822162438) (lf 1695939) (lf 3490073) (lf 10256777044238822162438)) (node (lf 2214830097) (lf 123709622493337) (lf 3244397) (lf 2214830097)) (node (lf 7315234829) (lf 9445746397716005191840) (lf 15302156388) (lf 7315234829))) (node (node (lf 1171471) (lf 103916332548252) (lf 208915397443676) (lf 1171471)) (node (lf 1253401) (lf 5436465223) (lf 3244331) (lf 1253401)) (node (lf 319523) (lf 6241755165) (lf 3219847) (lf 319523)) (node (lf 11879702695) (lf 7584145509) (lf 14228553780) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 7584194605) (lf 15435874371)) (node (lf 1220629) (lf 21475344432) (lf 141304291786976) (lf 1220629)) (node (lf 14698111123) (lf 62128917192721) (lf 3440961) (lf 14698111123)) (node (lf 88859811084653856798556166) (lf 123710025195735) (lf 136349106503696) (lf 88859811084653856798556166))) (node (node (lf 13355835527) (lf 34638307581975) (lf 140203773452495) (lf 126458199326806)) (node (lf 117110136316053) (lf 5839052807) (lf 3293453) (lf 117110136316053)) (node (lf 14966546575) (lf 1540282755446259734) (lf 3178845) (lf 14966546575)) (node (lf 385069) (lf 9371954918371161194702) (lf 117658213859356) (lf 385069))) (node (node (lf 92919001391241) (lf 1116994424628740248) (lf 2039989) (lf 131956831289446)) (node (lf 10268893319) (lf 1053962173398220994) (lf 3293467) (lf 10268893319)) (node (lf 6509830161) (lf 1117012018962530456) (lf 3342703) (lf 6509830161)) (node (lf 12684992677) (lf 1876069) (lf 16644333688) (lf 12684992677))) (node (node (lf 13892722831) (lf 8523341883) (lf 2089087) (lf 13892722831)) (node (lf 1261021641035644936) (lf 7449862223) (lf 3211569) (lf 1261021641035644936)) (node (lf 1351717) (lf 121510733455517) (lf 3441021) (lf 1351717)) (node (lf 16040583343) (lf 7584145449) (lf 13087719478) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 7583703087) (lf 991333) (lf 126456051843126)) (node (lf 82209907429036952849072136) (lf 69823216672815) (lf 140754603065566) (lf 82209907429036952849072136)) (node (lf 7969822190145161576596) (lf 16040714439) (lf 3522869) (lf 7969822190145161576596)) (node (lf 55528894275589) (lf 1008927827197264028) (lf 3408255) (lf 55528894275589))) (node (node (lf 11074084997) (lf 3959857203) (lf 132507057823917) (lf 14363033686)) (node (lf 29139004497941) (lf 581699) (lf 3227907) (lf 29139004497941)) (node (lf 51129505521685) (lf 123709085556881) (lf 3227973) (lf 51129505521685)) (node (lf 6715398561535624495238) (lf 15101321431) (lf 14228324376) (lf 6715398561535624495238))) (node (node (lf 1677795335) (lf 101717107859607) (lf 1153054011731837136) (lf 126458870415456)) (node (lf 30238247673863) (lf 963883583311200390) (lf 3293461) (lf 30238247673863)) (node (lf 999903581619568790) (lf 122060220711062) (lf 3375457) (lf 999903581619568790)) (node (lf 1925293) (lf 1585320401457348688) (lf 11275624488) (lf 1925293))) (node (node (lf 86321394720901) (lf 12819341499) (lf 3080313) (lf 16644923512)) (node (lf 118209782161559) (lf 7315496973) (lf 3227941) (lf 118209782161559)) (node (lf 15100813465) (lf 14967070875) (lf 3375481) (lf 15100813465)) (node (lf 3288719399) (lf 131407143297191) (lf 117659019165736) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 3288670225) (lf 991273) (lf 1736771)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 140203706269886) (lf 7674638256168252850316)) (node (lf 1269787) (lf 1712209) (lf 3506487) (lf 1269787)) (node (lf 8412526040113556504708) (lf 69825498701915) (lf 85771570872336) (lf 8412526040113556504708))) (node (node (lf 1543577607) (lf 1482805) (lf 69826572574823) (lf 1736811)) (node (lf 86321931657363) (lf 6778626117) (lf 3326211) (lf 86321931657363)) (node (lf 10478164982626875768844) (lf 6107619411) (lf 3244363) (lf 10478164982626875768844)) (node (lf 97318121824421) (lf 140202699612375) (lf 126454038577176) (lf 97318121824421))) (node (node (lf 2751668233) (lf 104465886920854) (lf 1153054011597390000) (lf 139653010145376)) (node (lf 47832446984199) (lf 12175328519692063703106) (lf 3375385) (lf 47832446984199)) (node (lf 1318945) (lf 136904298930391) (lf 3514795) (lf 1318945)) (node (lf 3288703013) (lf 1585320401323032608) (lf 1736867) (lf 3288703013))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 1040507) (lf 139654083887216)) (node (lf 12282159239) (lf 15906513101) (lf 3309863) (lf 12282159239)) (node (lf 123705863938193) (lf 6241869853) (lf 3506553) (lf 123705863938193)) (node (lf 7449468967) (lf 15503769766) (lf 131952670539816) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 1958123) (lf 15033983072)) (node (lf 1812127763) (lf 17114325167) (lf 141303956250849) (lf 1812127763)) (node (lf 12550643867) (lf 53331750395921) (lf 3277119) (lf 12550643867)) (node (lf 56628540153895) (lf 69825364451415) (lf 117657408552976) (lf 56628540153895))) (node (node (lf 11208302727) (lf 169328347742228) (lf 132507192058063) (lf 17047388286)) (node (lf 99516339658901) (lf 1630279) (lf 3514795) (lf 99516339658901)) (node (lf 12819112087) (lf 1540282755446358086) (lf 3359063) (lf 12819112087)) (node (lf 828755251310133384) (lf 14967038159) (lf 92369446043676) (lf 828755251310133384))) (node (node (lf 84122371432581) (lf 101716973658265) (lf 1666398938913718322) (lf 131956697071716)) (node (lf 10268893331) (lf 1794255) (lf 3522841) (lf 10268893331)) (node (lf 6509830173) (lf 136903762026649) (lf 3309933) (lf 6509830173)) (node (lf 11879686309) (lf 9445746397716005126304) (lf 15436374118) (lf 11879686309))) (node (node (lf 1216014783430647814) (lf 103915929829532) (lf 25502367852) (lf 1216014783430647814)) (node (lf 18143619768341) (lf 6376005711) (lf 3260715) (lf 18143619768341)) (node (lf 417827) (lf 12839366271999406604316) (lf 3375485) (lf 417827)) (node (lf 12819226791) (lf 8121016421) (lf 123157382692916) (lf 12819226791)))) (node (node (node (lf 2483134469) (lf 132503030833321) (lf 7315693645) (lf 16107724912)) (node (lf 15944596496403) (lf 21475344416) (lf 141303889133792) (lf 15944596496403)) (node (lf 14698373275) (lf 132506252353743) (lf 3473729) (lf 14698373275)) (node (lf 100617059377319) (lf 140202833862875) (lf 139647641436176) (lf 100617059377319))) (node (node (lf 11208417415) (lf 1396149973036711974) (lf 8855513644349823500462) (lf 131955757547606)) (node (lf 117108525670533) (lf 6912794631) (lf 3211535) (lf 117108525670533)) (node (lf 12819030159) (lf 122610110881991) (lf 3293533) (lf 12819030159)) (node (lf 483375) (lf 1843297) (lf 123155772080156) (lf 483375))) (node (node (lf 756688309476966532) (lf 1116994424494424216) (lf 1876181) (lf 136354877866086)) (node (lf 12282175639) (lf 1679437) (lf 3391773) (lf 12282175639)) (node (lf 10805813401) (lf 1117015867454570648) (lf 3482023) (lf 10805813401)) (node (lf 12684992653) (lf 7315693637) (lf 17046986878) (lf 12684992653))) (node (node (lf 11745222791) (lf 4228309039) (lf 1720444884832075870) (lf 11745222791)) (node (lf 1261025489527685128) (lf 14027448519) (lf 3375413) (lf 1261025489527685128)) (node (lf 29140078370853) (lf 123709890928845) (lf 3506557) (lf 29140078370853)) (node (lf 16040452239) (lf 991335) (lf 14228570166) (lf 16040452239))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 827433) (lf 131953610063926)) (node (lf 82209907429036952849055752) (lf 11732696719070832541742) (lf 140754603065534) (lf 82209907429036952849055752)) (node (lf 7969822186296669536392) (lf 13893165199) (lf 3359031) (lf 7969822186296669536392)) (node (lf 88255274378863047984037892) (lf 995415378645057692) (lf 3441023) (lf 88255274378863047984037892))) (node (node (lf 13221568645) (lf 3557187603) (lf 132507057627309) (lf 15034122336)) (node (lf 29138736029701) (lf 680003) (lf 3252619) (lf 29138736029701)) (node (lf 10477894764999764770828) (lf 132505178579089) (lf 3424585) (lf 10477894764999764770828)) (node (lf 8486285992611741450374) (lf 140202833862863) (lf 117657945423896) (lf 8486285992611741450374))) (node (node (lf 1677795333) (lf 855785096552431766) (lf 1153054011731837104) (lf 15033262176)) (node (lf 47830433718279) (lf 1035941177349128326) (lf 3211543) (lf 47830433718279)) (node (lf 999903581619568782) (lf 123709622509781) (lf 3408225) (lf 999903581619568782)) (node (lf 1925295) (lf 1585320401457348640) (lf 12080021539) (lf 1925295))) (node (node (lf 95117487743109) (lf 12685107355) (lf 17249018073) (lf 17046683755)) (node (lf 12282159251) (lf 100344827939109294114897932) (lf 3309861) (lf 12282159251)) (node (lf 15100813457) (lf 122060556427418) (lf 3408249) (lf 15100813457)) (node (lf 4228259887) (lf 15973802182) (lf 123156577386536) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 7583703081) (lf 893035) (lf 1736899)) (node (lf 7674638256168252850312) (lf 12819292335) (lf 141304358969585) (lf 7674638256168252850312)) (node (lf 1270064574820999186) (lf 6510223439) (lf 3522871) (lf 1270064574820999186)) (node (lf 1368103) (lf 53332690001999) (lf 92368640737296) (lf 1368103))) (node (node (lf 2617434119) (lf 169328347856932) (lf 69826438291535) (lf 1925332)) (node (lf 117108257235091) (lf 11953940561512599404548) (lf 3350935) (lf 117108257235091)) (node (lf 8117288054694580748428) (lf 5839151123) (lf 3293515) (lf 8117288054694580748428)) (node (lf 101716705222823) (lf 14967070935) (lf 10201423896) (lf 101716705222823))) (node (node (lf 84122371432583) (lf 101717107875993) (lf 1007699) (lf 126459138850916)) (node (lf 10256632912558071889926) (lf 1695949) (lf 3408153) (lf 10256632912558071889926)) (node (lf 2214830105) (lf 123709622509721) (lf 3539297) (lf 2214830105)) (node (lf 7315267629) (lf 9445746397716005191888) (lf 15033720928) (lf 7315267629))) (node (node (lf 112711552868493) (lf 103915996946589) (lf 1007707) (lf 139654620758136)) (node (lf 14429642887) (lf 8707854109071898083468) (lf 3162411) (lf 14429642887)) (node (lf 123705863905425) (lf 6510321741) (lf 3539321) (lf 123705863905425)) (node (lf 4228243471) (lf 130857387475110) (lf 136350717116456) (lf 4228243471)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 1941613) (lf 15301640259)) (node (lf 10134659219) (lf 1144019321196298414) (lf 141304291852528) (lf 10134659219)) (node (lf 14698127515) (lf 7584096337) (lf 3375425) (lf 14698127515)) (node (lf 56628540203047) (lf 69825364418639) (lf 123154966773776) (lf 56628540203047))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 132507192058031) (lf 123159664394326)) (node (lf 117108525703317) (lf 5839118407) (lf 3547567) (lf 117108525703317)) (node (lf 14966841505) (lf 1540282755446358038) (lf 3424599) (lf 14966841505)) (node (lf 828759099802173576) (lf 17114587351) (lf 100066027552796) (lf 828759099802173576))) (node (node (lf 92918464454789) (lf 136901614182553) (lf 2040037) (lf 136354743648356)) (node (lf 100615582834835) (lf 1925327) (lf 3195163) (lf 100615582834835)) (node (lf 2214797329) (lf 136904298930329) (lf 3211631) (lf 2214797329)) (node (lf 12685025453) (lf 9445746397715736690848) (lf 16107462768) (lf 12685025453))) (node (node (lf 9731956871) (lf 1564735) (lf 25502367836) (lf 9731956871)) (node (lf 10330320810210796666888) (lf 7449747535) (lf 3309867) (lf 10330320810210796666888)) (node (lf 1351843) (lf 123709890978005) (lf 3391869) (lf 1351843)) (node (lf 11745419407) (lf 843877) (lf 125356405981236) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 132503030833297) (lf 7315693613) (lf 16643981379)) (node (lf 29138736029715) (lf 175926021586976) (lf 3162371) (lf 29138736029715)) (node (lf 981886983818403986) (lf 123709085573265) (lf 3506497) (lf 981886983818403986)) (node (lf 127005338443943) (lf 15101321435) (lf 10939990040) (lf 127005338443943))) (node (node (lf 13355901063) (lf 1396149973036711958) (lf 9372022478413690945710) (lf 136353804124246)) (node (lf 1237015) (lf 56630687948871) (lf 3457297) (lf 1237015)) (node (lf 14966513807) (lf 122060287959238) (lf 3342685) (lf 14966513807)) (node (lf 10994736881380318609442) (lf 53332690051153) (lf 126454307012636) (lf 10994736881380318609442))) (node (node (lf 1155085) (lf 4228341787) (lf 1876149) (lf 139653412798566)) (node (lf 14429659287) (lf 6241787981) (lf 3490077) (lf 14429659287)) (node (lf 10805813393) (lf 6376104027) (lf 3359091) (lf 10805813393)) (node (lf 15906349229) (lf 7315693605) (lf 100066832859176) (lf 15906349229))) (node (node (lf 13892968591) (lf 8523341879) (lf 1720444884832075838) (lf 13892968591)) (node (lf 1261025489527668744) (lf 14966989007) (lf 3391797) (lf 1261025489527668744)) (node (lf 29139809902597) (lf 123709890928797) (lf 3539325) (lf 29139809902597)) (node (lf 1450033) (lf 843817) (lf 117659958689846) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 3288702993) (lf 991345) (lf 136351656640566)) (node (lf 6493974569610265067656) (lf 12819325111) (lf 140754602934462) (lf 6493974569610265067656)) (node (lf 7969822190145161576584) (lf 14966972559) (lf 3408183) (lf 7969822190145161576584)) (node (lf 95119098552453) (lf 1826911) (lf 3539327) (lf 95119098552453))) (node (node (lf 13221601413) (lf 3959873587) (lf 1067481769849749676) (lf 15302557796)) (node (lf 29139004465157) (lf 811075) (lf 3260675) (lf 29139004465157)) (node (lf 10478164982626875818004) (lf 132506252353681) (lf 3162443) (lf 10478164982626875818004)) (node (lf 1384489) (lf 15101321423) (lf 123155503644696) (lf 1384489))) (node (node (lf 1677860873) (lf 104465954168982) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 47832447000599) (lf 1477224662940811272) (lf 3277079) (lf 47832447000599)) (node (lf 999903581619536014) (lf 136903762043093) (lf 3440993) (lf 999903581619536014)) (node (lf 1053944579064430754) (lf 12986944728738600452128) (lf 12215148598) (lf 1053944579064430754))) (node (node (lf 112709673787525) (lf 12819325083) (lf 17249018041) (lf 17047576702)) (node (lf 14429642899) (lf 14027432133) (lf 3211559) (lf 14429642899)) (node (lf 88521223381137) (lf 1810525) (lf 3424633) (lf 88521223381137)) (node (lf 7449485359) (lf 15973802150) (lf 125355600674856) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 909419) (lf 14362001475)) (node (lf 7674638256168252833928) (lf 140200551833775) (lf 141304358969569) (lf 7674638256168252833928)) (node (lf 1270064576834265106) (lf 6510223437) (lf 3359035) (lf 1270064576834265106)) (node (lf 30239724216359) (lf 69825498701911) (lf 100065222246416) (lf 30239724216359))) (node (node (lf 4765048839) (lf 169328347856916) (lf 110620845065368920025317422) (lf 16107864176)) (node (lf 117108525670547) (lf 125908377247941) (lf 3416479) (lf 117108525670547)) (node (lf 8117414157133615939732) (lf 990910679573102740) (lf 3342667) (lf 8117414157133615939732)) (node (lf 828759099802173604) (lf 17114587355) (lf 136349643374616) (lf 828759099802173604))) (node (node (lf 92918464454791) (lf 136901614297257) (lf 1007667) (lf 15301697636)) (node (lf 10256777027746147745798) (lf 1679555) (lf 3424537) (lf 10256777027746147745798)) (node (lf 53328528777241) (lf 136903762043033) (lf 3178861) (lf 53328528777241)) (node (lf 7315234853) (lf 8302034753247350751392) (lf 15301640227) (lf 7315234853))) (node (node (lf 112710479093893) (lf 103916332548268) (lf 1007675) (lf 112710479093893)) (node (lf 14429905047) (lf 1695823) (lf 3195179) (lf 14429905047)) (node (lf 303139) (lf 6510321693) (lf 3187075) (lf 303139)) (node (lf 7449600047) (lf 130857387475110) (lf 139649252048936) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 132503030849681) (lf 7584194661) (lf 15302418532)) (node (lf 84672462880915) (lf 175926021586976) (lf 141304291852512) (lf 84672462880915)) (node (lf 12550627475) (lf 6510223377) (lf 3408193) (lf 12550627475)) (node (lf 56628540137479) (lf 12913288357932669026382) (lf 131951059927056) (lf 56628540137479))) (node (node (lf 11208351879) (lf 1499191) (lf 140203907735759) (lf 125358687682646)) (node (lf 117108257235077) (lf 6912925767) (lf 3383707) (lf 117108257235077)) (node (lf 10403111055) (lf 1540278906820018198) (lf 3490135) (lf 10403111055)) (node (lf 828759099802157192) (lf 17114587343) (lf 14228357148) (lf 828759099802157192))) (node (node (lf 92919001325701) (lf 1116994424628740264) (lf 2040021) (lf 139653278580836)) (node (lf 118207768879251) (lf 1794243) (lf 3244315) (lf 118207768879251)) (node (lf 6509830169) (lf 1117015867454570708) (lf 3285391) (lf 6509830169)) (node (lf 15906250925) (lf 9445746396616225063072) (lf 16643981347) (lf 15906250925))) (node (node (lf 11745239183) (lf 4228341815) (lf 25502253148) (lf 11745239183)) (node (lf 1261025489527685140) (lf 6375989319) (lf 3326251) (lf 1261025489527685140)) (node (lf 1368227) (lf 123709890977949) (lf 3416479) (lf 1368227)) (node (lf 12819226767) (lf 925799) (lf 136351522422836) (lf 12819226767)))) (node (node (node (lf 9463472261) (lf 132503030800529) (lf 7315497005) (lf 16644595832)) (node (lf 29139004465171) (lf 21475229728) (lf 3187075) (lf 29139004465171)) (node (lf 1286173) (lf 132505178595473) (lf 3522881) (lf 1286173)) (node (lf 127005875314855) (lf 123710025162959) (lf 92369177608216) (lf 127005875314855))) (node (node (lf 13356032135) (lf 1396146124410372118) (lf 1974385) (lf 139652339056726)) (node (lf 30238247673875) (lf 127008023109831) (lf 3178773) (lf 30238247673875)) (node (lf 855771900466610318) (lf 122060287959190) (lf 3211615) (lf 855771900466610318)) (node (lf 1433773) (lf 53332690051105) (lf 136349911810076) (lf 1433773))) (node (node (lf 42333143965709) (lf 8254873627) (lf 1745077) (lf 16108052592)) (node (lf 100615582834823) (lf 7315529805) (lf 3178789) (lf 100615582834823)) (node (lf 15100813469) (lf 6376087579) (lf 3391859) (lf 15100813469)) (node (lf 15906218125) (lf 1892455) (lf 13087604776) (lf 15906218125))) (node (node (lf 927837190414786694) (lf 8523341871) (lf 1720444884831944766) (lf 927837190414786694)) (node (lf 6789122479188201341064) (lf 14027448463) (lf 3424565) (lf 6789122479188201341064)) (node (lf 55528894308389) (lf 123709890863261) (lf 3359103) (lf 55528894308389)) (node (lf 3288719401) (lf 925797) (lf 123157516910646) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcca337c2b70665 0x151a15ec2bd071a 0x11fa2a3c4cf0ad2 0x113423f467188d6) (w 0x12dc29983388ce7 0xcf233ac0fb0996 0x160429943b18762 0x19e62c085048cef)) (q (w 0x151433dc5770ae9 0x10ae215847c8cfb 0x19fe19a86770995 0x142c23f844f0479) (w 0x14dc25884b30b0a 0x114419a46818a6a 0x1a16110823c8d07 0x15fa343c0dd067d))) (q (q (w 0x36400b46898b02 0x1a36031868b81a6 0x1144347c0a3045d 0x1a4e2bb84da8d23) (w 0x16042b146958a8a 0x145a34bc4630afe 0x136e26d86998aee 0x150a34dc5710a51)) (q (w 0xf242bf869d8b02 0x12dc2ae84528d3f 0x13fe2b484fe8abb 0x912350c67909f5) (w 0xa4412346a38522 0x1a7634e85328d4b 0x12dc27d46a78666 0x1aae2a585488d53)))) (q (q (q (w 0x1abe1e486ad8a3a 0x43a358c69909f9 0xcfa087c36104be 0x113423d425f8746) (w 0x1ace13e847e86c3 0x135235ac5810a29 0x131406644d58ae2 0x1ade33c8514819b)) (q (w 0x33a35cc15b027d 0x56c0a044c5898a 0x8c611082308d77 0x14b226ec4b309b9) (w 0x6f416584f50a82 0x1afe13a82468d7b 0x13de0de84ad09ed 0x118c27e85770ac9))) (q (q (w 0xcca118c2310d83 0xed434346c38ce6 0x132625684c88d8b 0x5a363c57709f9) (w 0x140230fc5d90c3e 0xa240e346c98a96 0x1ad635a857e8513 0x159a365c6b1053d)) (q (w 0x402366c5190ad2 0x13d40de46cf82d2 0x58c1d483d489eb 0x1b4e181843c8da3) (w 0xa6a36ac6730669 0x141411f46b78d6e 0x13fc2bc44b7896e 0x15e236bc22f09ff))))) (q (q (q (q (w 0x13fc23a45798ad2 0x15ca36dc2330db3 0x9f423a823b0cf2 0x2ac00b46dd88d6) (w 0x1adc11d46df8162 0x1a642ba46e184fa 0xa7a371c29b0d33 0xee2372c591041e)) (q (w 0x54c370436386c6 0xb2c34d85548773 0x14dc361469b885e 0x142c25884b30b0a) (w 0x9f41c7823b0a12 0x16142b485348963 0x113c22886b30666 0x1492258c38f0962))) (q (q (w 0x15a428445258ad2 0x11fc11d85098b0a 0x13c42b084a28a6b 0x15d423a4585800a) (w 0x19f423a46c3895e 0x8b2374c3cb0dcf 0xe3c19946eb8442 0x1bbe110823a8ddb)) (q (w 0x51c0a082670529 0xa5625684aa84cf 0x14da255c4570b45 0x1bba256c50b0a96) (w 0x19f41e5450b84fa 0x19f61da84828a6f 0x1bc61e286ad0535 0x11d2353c6a70789)))) (q (q (q (w 0x1ac414d46f38dc6 0xf2a37bc22f0deb 0x1bee0ab86f9862a 0x111417d842505b1) (w 0xf1237ec2a90892 0x90424246e78dce 0x11240eb84428483 0x11a419d848283af)) (q (w 0x1bfe22b86228677 0x75c21347018cfa 0xc0416141d78886 0xaa4381c4830887) (w 0x68a382c331007e 0x1c12383c1f1035a 0x1c061f1870107c6 0xa7c382c69908e5))) (q (q (w 0x8840ab86e08e13 0xce4256823e8e17 0x1772256c0c70442 0x12c430245dd8812) (w 0x1c3e20c84728e1b 0x134a388c44108e5 0xeb419f44d3896a 0x17ec11086e08e27)) (q (w 0x55c20285e1033e 0xc641e44715831a 0x115438a86268633 0x18cc22b84590be2) (w 0x1c0638084ab08ae 0x128e25284a30009 0x111422482eb084d 0x12960898142884f)))))) (q (q (q (q (q (w 0x143238ac4f70ab1 0x12d4281450d896a 0x140e2c281bc896b 0x194a278c4f10379) (w 0xb2a2c2c409080a 0x9ac0e3452b8a56 0x1a6423b426b84da 0x1a661c3848a84db)) (q (w 0xd9238bc3ff0bcd 0x1c6e1d78719822a 0x1c7627e85770999 0x21a2f5c3ff0bd5) (w 0x151c1e5471f8272 0x1274002472181fa 0x53c1e2449d893e 0x1c8e05e8338893f))) (q (q (w 0xf12392c2910915 0x147425985490d32 0x15a426744b3853e 0x1c1a2b4c519099f) (w 0xaa4161469982ee 0x10bc13c87148e0f 0x7be23d847f03de 0x8fa38ac04501f9)) (q (w 0x114411f47278442 0x14ce2828533066e 0x1ca6235827d0de5 0x91a395c4550c4d) (w 0x29407e472d88ce 0x115420286268e5f 0x123438586328e63 0x1ade35b86ee8e17)))) (q (q (q (w 0x18bc22a83ff0c4d 0x67c2fd870b0e67 0x17c438087310bc2 0x1c0622c84ab031a) (w 0x11d2385c0690115 0x15d4398c22f089e 0x8ba257c4af09fa 0xf2227ec4d10d92)) (q (w 0x22a2bac3390d3a 0x101431b46c9843a 0x1cde08880968e6b 0xa2c24540af815e) (w 0x1c0622b87008e73 0x15ee2bd85010e61 0x2222eec5dd0c09 0x1004317460580a6))) (q (q (w 0x1c3431d47318c4e 0x16434680888c77 0x12c42fd426784ce 0x164a346c2b3031a) (w 0x54c0ac85b904ce 0x164c02c808c84cf 0x99c14e81fd041e 0x99c0a586e084cf)) (q (w 0x142c28285810a2a 0x1a342fe822104fa 0xc1417d830102ee 0x11e401f82a90586) (w 0x99e0c682b30c76 0x40a1dcc2210771 0x164e36f850582b6 0x18cc159818d0961))))) (q (q (q (q (w 0x16da258c4570c46 0x18cc06e85930772 0xfc1548177031a 0x12c4232846708ae) (w 0xee622b85fb0e02 0x12c61b781530de5 0x115c13a85930b6e 0x1196154846708ca)) (q (w 0x1cb4232846b0c65 0x8b2232c45701b6 0x11941dc44678dea 0xee6380803f02ee) (w 0x152c18b85490795 0x1196105829f0a3a 0x9ba2c9c0630c09 0x7d403f426584ca))) (q (q (w 0x1a2c088814080ff 0xbec1828593002e 0xa7a0fac2a90602 0xf2c2a4854b0a3a) (w 0x1526105829e84df 0xfc15483050585 0x181622683328b73 0x5642db81f50b21)) (q (w 0x12ca31dc14b02a6 0x16442db820f06de 0x1b92259c16102b6 0x4742c081f50a2a) (w 0x51405e80d30a66 0x1adc13a84b3028e 0x18bc16182d30c76 0xacc0bb818d08ae)))) (q (q (q (w 0x16e439c803f0552 0xee4246870107c6 0x17ec06d86a4823b 0x17720fac70108ae) (w 0x4740fa825104aa 0x1bfc1dc848d0e02 0x47601f82a90886 0xee408e834f0d89)) (q (w 0x115c2f8411d8e02 0x47608e81f588b2 0x70613881c104e5 0x68c2f882670c65) (w 0x120c0eb803f02ee 0xb54166830105f6 0x11a422a834f0586 0x68c12a845908ae))) (q (q (w 0xf8c01f82a902ee 0x17820ebc11d0e02 0x11543138267880a 0x67c139c45704e3) (w 0xb5623586b28587 0x109c39843b9871e 0x115c2f0845708aa 0x6fc0e281f1033a)) (q (w 0xf8c08e82c303ae 0x1004213866a823b 0x68c2f78657037e 0x94412a869908aa) (w 0x192c333835508d2 0xcec38141bf82ee 0x68a0ebc2a9038b 0x7cc0eb825104aa))))))) (q (q (q (q (q (q (w 0xfc0bb81bf090a 0x6fe350822e8347 0x75e1f183a90905 0x17fc31a84ad0be5) (w 0x120c1c381d70b4e 0x47422c82b3031a 0x1b5c23941d787c6 0xf8c33e81d683e3)) (q (w 0xaa40e283e30482 0x18ca0e2c3e3007e 0x68c0e281d788ae 0x191a0d1c3e3023a) (w 0x53414f41c58812 0x90622b862483e7 0x4740d181d7091e 0x112417584448347))) (q (q (w 0xbae03b808c8587 0xcf219dc39f0679 0xea424344278732 0x1116354857e8887) (w 0x112618d839f07a9 0xf42242c37f07ad 0x11ca256c39906ee 0x124c23444b3882e)) (q (w 0x15fe15983ea8a67 0x11d42b3c5790acd 0x16e61a2833e8af3 0x122eec03507d5) (w 0x1dc0a34295852a 0xa2614782888bdf 0xa3e106820b0b2d 0x23a28fc5210a3d)))) (q (q (q (w 0x11ac23a4521864e 0x17ce235847c8b2f 0x121a31dc275090d 0x1fa333c1c70516) (w 0x104c21e4037806e 0x10ee209843a80ff 0x692162c2a90589 0x5d40c541a582ee)) (q (w 0x62e20986d282eb 0x662209c40d0841 0xa84156417182e2 0xa86207842e8333) (w 0x164a0c2c16f0309 0x70c37e42ad82ce 0x108625480048387 0x12217c4a10009))) (q (q (w 0x13b40de4005894e 0x128627781bc887b 0x9820dec4f30379 0x144413044a78a1e) (w 0x12a629382ca84c3 0xb2a276c5290595 0x14bc16544ef8a5a 0xb9629882e48597)) (q (w 0x129a229c55f08a5 0x15dc13044a78b02 0xb962bb82e484c3 0x12f2229c57708a5) (w 0x152c26844bd8ab6 0x10f62b7843c89a3 0x1382254c56f0951 0x15c421744e18ae2))))) (q (q (q (q (w 0x12862b884a0885f 0x1302276c57109d9 0x158427144c18ac2 0x13a62b084e889c7) (w 0x12279c5610a45 0x155c0de40058aae 0x12e62a084b8837b 0x1362261c5410985)) (q (w 0x150429d44d98a82 0x10862a084208a1f 0x5a277c54109dd 0xaa400b42d185a2) (w 0xb3e16780168553 0x5a16bc2d7002d 0x185c00b45118bbe 0x149e30680168a47))) (q (q (w 0x5a294c61b002d 0x184c00b452d8bf2 0x5600a82d8802f 0xb62005c00b05b1) (w 0x170c28840118022 0x14462e8852285b3 0x14a2291c5cb0a4d 0x171c29645298baa)) (q (w 0x5e2e680168a5b 0x140e11282230a05 0x2c00880150c3d 0x12bc28b452f8cc6) (w 0x14ee0cf83ea8a63 0x15062c3850d0479 0x152e0d981d302e9 0x128a2abc289048d)))) (q (q (q (w 0xcd419c832d0572 0x17c18882e48ab7 0x17e20d83710556 0x1802155c4030cad) (w 0x100c31342e58806 0xe9418d83cc8623 0x158620185f48abf 0x8b22b7c6cd08c5)) (q (w 0x2fc25145718d96 0x1426380d08aef 0x164e106829e8b03 0x44404bc0e7012d) (w 0x171e114823c8b87 0x14ba2e5c3b5090d 0x10822efc3b3075a 0x64411f45f58136))) (q (q (w 0x15de06185768bf3 0x1806206841108e5 0x1836313846b0965 0x11d2238c41108e1) (w 0x3b430f461388de 0x79c23e461781ce 0x1324165461b83ca 0x11c620684708993)) (q (w 0x172a335c4d30ad9 0x103c23d45cb8522 0xbd423d467d8822 0xa6a345c3910792) (w 0x44288468d84f2 0x11da34cc00b002a 0x10c424d46a1839a 0x92a354c4870916)))))) (q (q (q (q (q (w 0xc7c04546cb81de 0x154c20946cd80f2 0x156415046d389de 0x7fc10284f48ab3) (w 0x1454344847e8daf 0xa1628982848dbf 0xa6a289c6df0535 0x3f236fc4cf0a32)) (q (w 0x57404445698ad2 0xb4c03c831f0706 0x1b8e37185968707 0x120a372c46b0dcd) (w 0x1bd624686f38862 0xa6a37ec293090d 0xe2c29546ff8e0a 0xafc1f647018722))) (q (q (w 0xed431943ed8866 0x1c0e35683c48867 0x1a9207ac4d101e9 0xc4c1e5470581de) (w 0x1c361b783c48627 0x197c00a80110a51 0x145433c823c8e5b 0x1064136829e8e63)) (q (w 0x120c0fc843a84db 0x11ac23d41f9890e 0x120e03581308833 0x1cee10b80770115) (w 0x8ea39ec075010d 0x8fa39fc27b032a 0x13c42108577032e 0x100c2f3474189ea)))) (q (q (q (w 0x23400f808a8e87 0x1d16103829e803f 0x118a3a3c3ab0679 0x68c1f347498aca) (w 0xf220d1c47907ca 0xd4162474b862e 0xd3406e825e806b 0x177601985dc84bf)) (q (w 0x1a761e2869d0669 0x160a3a6c0e3067d 0xdbc338846b0d86 0xcfc18082c48d87) (w 0x113434e474f8682 0x14dc23b469d8dce 0xf9408e83e68a6f 0x2c402980fe823b))) (q (q (w 0x1a86350829e8ea3 0x1d4e235869708f9 0x158a3aac0c7066d 0x88411e84630cf2) (w 0x1d66110822e8eaf 0x1a1a3adc14f0795 0x28c07b4687869e 0xe3c13e86808ebb)) (q (w 0x1c46388847c8ebf 0x145c2c185730532 0xa9411084530aba 0xa9e13e846b054e) (w 0x51a229c4030c29 0xd24362407d80fa 0x182c22d84528abb 0x18561d2848888a7))))) (q (q (q (q (w 0x124436846c5886e 0x1f61d3807c8da3 0xd023b0c31d07a9 0x18723b1c33f0602) (w 0xa6a3b2c45308ae 0x1d9430547678e62 0x1da613e847c8ecb 0xcfa3b5c16507a9)) (q (w 0xfaa01ec33d007a 0x3b41a141a18342 0xee01d83408edb 0x1dbe110827d0479) (w 0x6823b8c04701f5 0x1a5c35941a18582 0x15ac231469788d6 0x1dd61d083cc8ee7))) (q (q (w 0x3da2b7c56f053d 0x9f414c4777829a 0xdfc0af83ce8ef3 0x1df6063876e8ef7) (w 0x12023b5c3a90ed5 0x1ac04744818d3e 0x54c14d477f864a 0xcf23c1c2750f03)) (q (w 0x67c1244785858a 0x1e26148824a8f0f 0x40a3c5c03f0589 0x2c4291478d82c6) (w 0xefc29a478f8156 0x9f423586e10dba 0xb841ae82ca8a6b 0xa0414186bc8f23)))) (q (q (q (w 0xfec20386588503 0x98e13181c68507 0x196632f800b0e59 0x612281c503045d) (w 0x108427180cb0bf2 0x11da32fc4f509e2 0xc2421d472d839e 0x1cb411641fb83f6)) (q (w 0xcda21dc67b0d8e 0x143433b823f005e 0x1cb6065856d0ac6 0x5be0b781730459) (w 0x3da0b9c36f0dcd 0x19ac07e46df8dbe 0x13443b9466b88c6 0x100c2e7477381ee))) (q (q (w 0x173e22c85d708ba 0x1e4e193816d0119 0x11f21b0c3610669 0x121a3cac27d0a12) (w 0xc5c1e547978922 0xf9c18187068f33 0x1714363816e8f37 0x1e6c29d416f8b9e)) (q (w 0x476218811c8a77 0x68a0b7c16f0e91 0x5bc2eb41a38862 0x17161aa846882df) (w 0xf4229dc19f0a75 0x1b0411645cf8752 0x172622b85c88baf 0x5ba282c0dd0a09)))))))) (q (q (q (q (q (q (q (w 0x12442af416f8b92 0x172620687908abf 0xe0a006c00d0e9d 0x8241364383859a) (w 0x5bc05085f484db 0xc5420b85368143 0x1a6632886988beb 0xe5e276853f072d)) (q (w 0x8fa19bc2b7066d 0x194a114c0c90452 0x5a276c4070806 0x14d200bc0d901a6) (w 0xdfc1e945358442 0x15e4231453f8642 0x1b060aa87448af3 0x884398c7310531))) (q (q (w 0x76c131474584fa 0x1aec096812f03ee 0xb4067412f8286 0xa62067c23d0476) (w 0xf120edc57d0a3e 0x7ba0fbc3c905ba 0x5bc24e41ef82de 0x160b780048477)) (q (w 0xa52131c16f085d 0x5bc251429582de 0x10860b7842085bb 0x13da217c16f09e9) (w 0x5bc278449d82de 0x10f60b7843c8947 0x6f2250c16f0941 0x5bc2ad41bd82de)))) (q (q (q (w 0x13d60b7858089e3 0x1b5a27bc16f0d79 0x5bc2bb455b82de 0x16060b787408aef) (w 0x140a140c16f0501 0x5bc32f450382de 0x197e18684f682df 0x1aee2d783490c79)) (q (w 0x1aec1a383530b49 0x188c1a785a2868f 0x2ac058861e86a7 0x108427581708d77) (w 0x11841a3835289d7 0x61421084e486a7 0xa7c13b855a8d7b 0x54c38646d78536))) (q (q (w 0x6d401181ae8e1b 0x77c0ee81308047 0x12a429c837283bb 0x8bc00e86bc83bf) (w 0xad419944a9845a 0x98c0664539872a 0x6f60de8284819b 0xa161c683890a55)) (q (w 0x1af611080c70479 0x9223a0c2c10ed9 0x254084474981c6 0x64c3774095820e) (w 0x10ae235842a8327 0x1c8a3a7c0b70211 0x1d52391c24b0566 0xcd23b6c23f08a2))))) (q (q (q (q (w 0x37c38347918192 0x1e7e1be83d28f3b 0xa623d0c0db0489 0x36c12447a38d62) (w 0x131613184c48f4b 0x1e9e13a80bd0495 0x110a3d4c4e30945 0xd408047ab8522)) (q (w 0xfc01d40358682 0x1eb623584728077 0x12a23d7c4570c59 0x64c117823d0122) (w 0x1c3c25981970442 0x12d4286846b0a16 0x10ac2c1867b0b0e 0x1c0c14f419384fa))) (q (q (w 0x142e2b4829e8857 0xb5434086830a81 0x8b22a0c27d018e 0x76c259456982fe) (w 0xe601c82c483b7 0x11ea259c2230459 0xf3a2c1c391085a 0x1a061be83a3068a)) (q (w 0x156a2a7c43d0a9d 0x39405747038842 0x128c0c882dc815f 0x30406282948e1f) (w 0x1ece0ab829a8f63 0x16e224fc36f093d 0x9e421747b581de 0xda432f47b784fe)))) (q (q (q (w 0xdb418783ca8cbf 0xc4e1b683128f73 0x128a3ddc0cb05b9 0x6a437747bd84ee) (w 0x1426341a98532 0x116c3284005819e 0x1ebc331862d0806 0xa442488488819f)) (q (w 0x11ca263c4310752 0x11bc239462d883a 0x198e0c082328ca3 0xf92066c7650199) (w 0x24406647af8862 0x1ce0f68072819b 0x7b60a383090915 0x171a184c43107cd))) (q (q (w 0x33c0e345c78192 0x9ae067826a838f 0x199a144c0cf0511 0x33c2ab4667819e) (w 0x2e067800a8aaf 0x52008c0cf0021 0x33c0974015819e 0x4be13d842e819f)) (q (w 0x155a140c281072d 0x5416c439781b6 0xa4c0e342d98016 0x1efe227822c8aaf) (w 0x5842c547c188ea 0x164084458b82b6 0x1f0e03b80868213 0x71a26fc4df0309)))))) (q (q (q (q (q (w 0xc62143c28d050e 0x444067431982b2 0x1f1624886f2819f 0xb623e3c1810459) (w 0x7a40b842d98022 0x7a611485c702e3 0x33e00980d3019d 0xf4a3e4c1cf0459)) (q (w 0x12940e343d38636 0x186c14c47cb850e 0x1e3606d878c8c37 0x1f3607580e50c3d) (w 0x16623cdc79b07d5 0x36430f47cf808e 0x10d41f340d381a6 0x1f461bb852e886b))) (q (q (w 0x14ba3ccc1590f31 0xebc29743a7874e 0x2cc13582348fa7 0x8d613f86708167) (w 0x74c3cd800702e9 0x520bac1b3036a 0x6d20d9c37706fe 0x1bf433341d38a96)) (q (w 0x14ce1aa853284d7 0x14ba1bfc37f0fa1 0x1f4a2a5c39b074a 0x9fc30d4667876e) (w 0x1bf602180f88c37 0x16623e8c42907d1 0x1a0c11747d382aa 0x153e2a784128d07)))) (q (q (q (w 0x14ba252c28b0949 0xa4430347d58636 0x1f6619083d68faf 0x67c29d85dd02e9) (w 0x4540964175849e 0x5d622a81748a77 0x6122eec2b30fa1 0x9dc09747a98f52)) (q (w 0x1f46143824a825f 0xf523edc50d0edd 0x12d411947dd86aa 0x1f8638e80f88fbf) (w 0x19a203dc07b038d 0x8ca3f1c65507fe 0x85c17547e58e3a 0xa2e145855685d7))) (q (q (w 0x91a2abc3fd0cb5 0x88c27b47e7850e 0x1fae20286408fd3 0x142e025814d0a15) (w 0x8b2357c6af053d 0x1e8c11747ed82f6 0x187a3f7c22104fa 0x102433447f1809a)) (q (w 0x1e3e05a878e8fe7 0x1a023a6c3490e99 0xc0f4468182be 0x7be33e81ee83d3) (w 0x16a2067c0ab019d 0x11c07e467d880a 0x9542e2404782aa 0x1fd603187cc8b8b))))) (q (q (q (q (w 0x1f2a1d3c39d074d 0x19522f7c2870bde 0x12dc26547f787ea 0x1fe608a8142896f) (w 0x1d0a3fdc0530201 0xfec32647438816 0x19dc2bf86ec8c9b 0x1ff61fd86428aff)) (q (w 0x19023ffc3fb0c05 0x100c32648018806 0x5dc18485da8c9b 0x191e20386468bb7) (w 0x167a401c1d70cd9 0x19fc07b467d8cfa 0x140a33fc32d0182 0x198e33182330306))) (q (q (w 0xa6a402c0c50669 0x151c07b48078f6e 0x1f9c0bb82488a8f 0x202603c81468fcf) (w 0x1e40a382fd0119 0x202e1ff865485fb 0xa6a406c4570bf5 0x1e9e0a687770f4e)) (q (w 0x9d4214872307d1 0x15fc226867308f6 0xfa63448677071e 0xd8223dc223045d) (w 0x19dc34483390bba 0x8cc0e5829e86c3 0x8fc01783388aff 0xa94199402f8196)))) (q (q (q (w 0xae433a45dd8546 0x101c31746738086 0x19ce06286728ceb 0x5be0bf817b02dd) (w 0xa8e15182a50dd9 0x1dbc3af85090da9 0x1dc2152c38f04fa 0x9e42ad450982aa)) (q (w 0x5ba36ac29f0536 0x1e6a0b7c7650442 0xcd2376c00f02ee 0x2a2391c3930656) (w 0x1d7e3b2823b097e 0xcd23b8c32d0f21 0x3363af80cd065a 0x1abe18a820d0d5d))) (q (q (w 0x17e2044c0750111 0x12742ac45f98196 0x1e463d185688ab3 0x1a8a3d1c2210ad1) (w 0x6c0c246a381b6 0x3dc38e8758901f 0x1b1c33b86829023 0x1a0e07b84cd0996)) (q (w 0xbf409f8363028d 0x1f9407e42fd80ee 0xe6c37943638146 0x204e06388108fcb) (w 0x1af240ac0a3008d 0x87c0da41bf837e 0x9fc0ff829c902f 0x206610b81c6853b))))))) (q (q (q (q (q (q (w 0x4ba40dc7710ebd 0x207614f829b0412 0xf2240fc04d01fd 0x10a42234821861a) (w 0x85e10b82fc888f 0x1eea17ec01d0ebd 0x9dc25047bb8192 0x1d76063875c9047)) (q (w 0x2096052809d0529 0x19723d3c0a30f4d 0xfec2d5482787f6 0x28438a84209053) (w 0x1c56048875e8143 0x15a2415c15308cd 0x15a60a9829f0d62 0x32c27581830459))) (q (q (w 0x12d437785c7047a 0x71a0c1c2210a1a 0x115c31541c38386 0x1ac63c5824489d7) (w 0x18023c5c3450679 0x20b623185650cf6 0x20b641684eb0cc1 0x1d7a0c7c18f0e1d)) (q (w 0x1d9416e852b06d6 0x1a242be871086d7 0x8bc3f784fb096a 0x8b2387c46b0442) (w 0x88428684b502de 0x1d7e00e87a882df 0x1822b4c20d0ad1 0x38c125406185c6)))) (q (q (q (w 0xd041d982c485c7 0x1fbe1b785f48f53 0xb12417c4030c6d 0xac07e4831807a) (w 0x1d861cf87609067 0xf9238dc3790e35 0x1cc241ac439057e 0xfc1844731825e)) (q (w 0x206c066403f8f5e 0x206e1b482ca819b 0x148a154c2a90679 0x11ac0ed483788ae) (w 0x1e1c13841db84fa 0x1caa128c0db04a2 0x944138c62907ea 0x1cae1fa862684a3))) (q (q (w 0x99a41cc3ff0c5d 0x18a4198845902ea 0x6fa0bac6270e56 0x1a4419b41bf8442) (w 0x133426586c70cee 0x1742133c0a30eee 0x20da2e8c3ff08aa 0x176400780090026)) (q (w 0x175620385d49077 0x17523bdc3230ef5 0x14b413e85d58bb6 0x24009827505c6) (w 0x1752171c177001e 0x5dc1f384290ea6 0x174c37685d305c6 0x77e17081de82ef))))) (q (q (q (q (w 0x16740bbc3fb02ed 0x1ea43a642e39076 0x187a296c34901c6 0xdf4197459d880e) (w 0x17561d085b88ba7 0x16722edc2e907a1 0x3c00980090ba2 0x1bb61ba83d08ba3)) (q (w 0x3bc3c447538732 0x83c0aa829e8f53 0x9f43888778907b 0xe4c402471188d6) (w 0x2741b984210656 0x143e28780a50146 0x1d9a402c0ef0bdd 0x115434c483f8442))) (q (q (w 0xb5c16782d107fe 0xd442e942d18ba2 0xb46168859c85af 0x98a1ccc3990079) (w 0x19ec3e04263813a 0x15342a284b50b3b 0x15260ac85488ba3 0x13da2cec6c70b39)) (q (w 0x5341b145d386e2 0x23c17f808686c7 0x1be62e886f885ff 0x4ba3e0c20d0531) (w 0xc342ba4841840e 0x12dc07d4575871a 0x18ca25bc043032e 0xde4005484388b6)))) (q (q (q (w 0xafc19d48458702 0x200c42182aa857f 0x1f661bd87d88677 0x175a401c1cd0add) (w 0x7940de45d78442 0x211e088812c9087 0x4c2067c15b019d 0xa7a132c12d04ca)) (q (w 0x124c1e6484982a2 0x2d416b484b8636 0x53405186f685af 0xbe423e484d8442) (w 0xb4344836b05aa 0xdc428a801d013e 0xa6c23386f70ece 0x11ac11086e10e52))) (q (q (w 0x1b921b5c27d109a 0x3bc3c346e5871e 0x3b407382a88f0f 0x116c2b040e7867e) (w 0xaa62a383ca81db 0xb722a3c8310e8d 0x15e22b0c0450086 0xfc383474788d6)) (q (w 0xbec1d8403f8f5e 0xaf615e84f68763 0x222037c06f05d9 0x574402404d809a) (w 0xb0616083408e0f 0x17da074c0e90491 0x1b3a076c0ed08ae 0xde438c45f7816a)))))) (q (q (q (q (q (w 0x1c662bb852a8d9f 0x5ca29dc3790a75 0x294131480588d6 0x29400c823084c7) (w 0x54c0b942318e5e 0x16412a881682e7 0x1c02881d2902f 0x1e1a784590f36)) (q (w 0x74e158806705d9 0x1a6a168c2d10a51 0x79c22082f906ba 0x147c14c847f08fa) (w 0x18042b186890ada 0x165c235847305c2 0x13da176c5650cf6 0xa6c23b81e505be))) (q (q (w 0xb7e3508613053e 0xf2206cc0d9103d 0x7de0fb83c50cbe 0x5c611e8171047d) (w 0x110614c81cd08e5 0x11fe1ba837b0a5d 0x182294c1130289 0x5dc41d406183a2)) (q (w 0x7461d187b482ef 0x17da1d6c3ad0d0d 0xa9c0c945f786a2 0x7b61db81ec8327) (w 0x17ba153c40f0ab1 0xad42ba455982ba 0x13c62ee84f08aeb 0x12da01ac7630069)))) (q (q (q (w 0x56423244b78186 0xb7e23882de88cb 0x121a238c4910fc9 0xea43e242898512) (w 0xb4600582d08bbb 0x11d22f7c27d05d9 0xa232fc46d06ba 0xb9c132813103b2)) (q (w 0xe8401e413185d2 0xcd417b8280807b 0x19e433b87550d7a 0xe7c1e741d9818e) (w 0x56c3fc4281863a 0xe7437642e7875e 0x3d607a850085ef 0x41a084c16d0211))) (q (q (w 0x10a43b4431d81ba 0xddc1b2433587ce 0x147c0d44365822a 0xebc24341a98a1a) (w 0x3660b080d886ef 0x17c2280c20f1091 0xe3c2a040ed81da 0x1a1e158832e8be3)) (q (w 0x121235ec21d1031 0xe8c1e6448582be 0x1d560a987ee8ddb 0x9be0a9836f04dd) (w 0xcae1c4832b0d4d 0x1b2a353c0690d91 0xdbc3ad46c984ea 0x2c605887fa8eb7))))) (q (q (q (q (w 0xf2a3a5c1590e95 0x9ec21e479b85be 0x1a5e1c78696887b 0xe237ec0c30df9) (w 0xe941e94039860a 0xe961a28752860b 0x404081805904ad 0x171c13d87bc87a7)) (q (w 0x139427184c30152 0x332261c01d030a 0x56414d402f805e 0x13960ab856e819b) (w 0x6a625a81a90dd5 0x1a1a229c4530c39 0x384160437b86f6 0xb062bb870081c3))) (q (q (w 0x4fa1b2c39d06c9 0x91209fc143060e 0x8ca018c0330062 0x16da019c7ad039e) (w 0x17441e2430786de 0xebe1d787f88b8f 0x121a2e8c44f08e5 0x55c2fa439b8736)) (q (w 0xc8e19183d6890f 0x7c6228844d03e1 0x1faa1ebc5d1045d 0x5d431145d188aa) (w 0x189a0bac45508ae 0x115c2f045f588ae 0x1e1c0ba880c8ea7 0x5d6139880d049e)))) (q (q (q (w 0x9ce3d986b50ce1 0x1d9a2b4c2210ad1 0x28c27e46b5825e 0x1a1a27ec2210eba) (w 0x18ba343c00b108a 0xae419c475d88ae 0x11bc25342b98196 0x78c0c14339821a)) (q (w 0x27c26241838532 0xb441586f7003a 0xcd20f1c6e10ece 0x1b742b9818d0d12) (w 0x12aa19ac46b0b2e 0x4242c844c584aa 0x1c3c0ed8099041e 0x9f423c875d0932))) (q (q (w 0x115c22a862702ea 0x1412084c4c50956 0x124c31283070f1e 0xd4c0d083350212) (w 0x115c0ba82210c46 0x16420d0c4c50956 0x161c40b851f019a 0x189429a83b9031a)) (q (w 0x422066c27d0926 0x684066849906aa 0x11e4255845702ea 0x18940c68534819b) (w 0x115423485c5000e 0x12ac22b8175019a 0x68c3994007898a 0x1e22b800703ae))))))))) (q (q (q (q (q (q (q (q (w 0x32c066c01d0841 0x8b411787c7025e 0x12d4377823f0452 0x42611087650a1a) (w 0x19f4003c00703e9 0x9f40eb41a188aa 0x176c3ee41db82ea 0x10e430a423f86aa)) (q (w 0xb6420086988933 0xea40b1823f0cb2 0xe6c0d184550932 0x7121cdc275091e) (w 0x76c1cd85e50346 0x17920e2c0070342 0x104a0edc0070ba2 0x154c0dc81ff0f22))) (q (q (w 0xb8417c84ef0d36 0x11cc16a847d06ba 0x5b414782968373 0x145c2e7816d8296) (w 0x68c32987a30d8e 0x7fe1aa8175091e 0x161c2cb86010371 0x1d9423581a90afa)) (q (w 0xd7c25341b98442 0xa3e17c82a70d36 0xa5e21c82fb07dd 0xa5c32c83750c5d) (w 0x6341d487dd047e 0x19e428b816d0dde 0x194c3d184fb0d8e 0x75c0d1848f03fe)))) (q (q (q (w 0xf7c0ba81c50372 0x1d4c22a81a103b6 0x179a0b6c1f5000e 0x115438b41a188aa) (w 0x8f4048818e83b7 0x8843b2846f0dde 0x12fc09080a883ff 0x2440c7823b04c2)) (q (w 0x1d94377823d0322 0x8bc116817d03fe 0x19e411086c70fda 0x8bc0be81ff08ea) (w 0x1b1c33d87ed045a 0x145428b864f0cf2 0x8840ed87c10802 0x5b422a845901da))) (q (q (w 0x48600381c502ea 0x1320b6c45f01d9 0x9f40dc404d82c2 0x7160d181d68323) (w 0x75a0edc4550be9 0x4840ba827d023a 0x76c1ec873483ff 0x161211dc0070bc6)) (q (w 0xffc0ed423d87b2 0x17ac11e81da847f 0x60a11ec1db000e 0x14d40dc85870a3e) (w 0xf7c0e287650772 0x8ec0ed812102ea 0x8f40fa81ff047e 0x4e405580968307))))) (q (q (q (q (w 0xcfc026808b059e 0xb64058832500d6 0xfb41a783ad01ba 0x6342cf858d0b66) (w 0xb8c1ef85350372 0x52c3c0843f0306 0xa640fe829b02b2 0x7fc22c80ed0242)) (q (w 0x22e0ba8007047a 0xa3a04bc1a30479 0x11f43e382db03d6 0x1a2436382d90ce2) (w 0x145428b83ed075a 0x22c0c685e90b3e 0x75c23585350372 0x11640768221012e))) (q (q (w 0x5d4003876507be 0x7fc21f81830242 0x6e40d0408b847a 0x1c1ef845901da) (w 0x8f40ff843f02ea 0x1e11e81c50116 0x22e03b82930289 0x25e00a801105a1)) (q (w 0x25a055c16b0645 0x5ac05584ad0ec2 0x11ac3ca876e8157 0x48622d86408163) (w 0x9f40eb811d1071 0x10cc37a411d82ea 0x18bc37f846b03ae 0x88423383ff07ba)))) (q (q (q (w 0x7d4003815702ea 0x115422b8627023a 0xd9c0a583d0823b 0x88413e8335107e) (w 0x124c1d1833f017a 0x4e61a581f502ea 0x1bfc2be80f30fb5 0x18bc20b870f0c1a)) (q (w 0x11ac09c827d0c4e 0x4e60fa800702ea 0x75c0d188390c4d 0x115412084570272) (w 0x47622b8623023a 0x4e623984ff0eb1 0x7620a2c56101f5 0x1d6409c84fb08da))) (q (q (w 0x11ca09cc76503e2 0xb842cb41838f92 0x79c33d869b08e6 0x2c42838393072a) (w 0x1d943a2877d0a82 0x7d41ef846b018e 0x13ac003823f02ea 0x1d740d1811d03ae)) (q (w 0x11ac3844007847e 0xf540b48384823b 0x5d616982cd079a 0x1bda0d0c27d107d) (w 0x10f20d1c22104fa 0x36c3a841b984ee 0x106c29541c582ba 0x29c39682dd0952)))))) (q (q (q (q (q (w 0x11dc226846d013e 0x88421d85790eb2 0x159433d856d096a 0x15e4178860483af) (w 0x7662b1867703ae 0xb7a0edc3b71011 0xe7c42541eb8cbe 0x7fe1da826a83e3)) (q (w 0x208211dc3690655 0x79415e423d871a 0x1ecc14f84510446 0x1474117857f06d2) (w 0x134436384af0cee 0x8fe0ab84cd0996 0x133411f836d095d 0xb4c1d58546847f))) (q (q (w 0x15fc3f4822e84d7 0xa3e14d829f03ca 0xa4e23683690dcd 0x11dc350841b0985) (w 0x143433d84af0b3a 0xf2c2a685450a3e 0x54c22786f6852f 0x2dc1bd42998962)) (q (w 0x28c2bf42bd86a2 0x72c3df42cd829a 0xb3e401829f08e6 0x3b2168c3fb0c51) (w 0x117407640b98172 0x94e12980ec85ab 0x96a0c4c18901d9 0x8ac12c425b8456)))) (q (q (q (w 0x95e115825684b3 0x3b20e0c22b0381 0x8ac13240b38166 0x4c6115813081db) (w 0x23a115c22b07a5 0x1c3144265864a 0x8ca171c63105b3 0xe0404b42f182f6)) (q (w 0x75c231409786f2 0x7641e141d786de 0x104435581d7071a 0xdbc23185790ad6) (w 0x14c42c941d78eca 0x17b410681f283b3 0x26c33f42f98cd2 0x1b1c33d83d68137))) (q (q (w 0x4e609c863c85f7 0x185c16283e30045 0x17541a2803d067a 0x8dc17782590272) (w 0xbe410481bd09ee 0x110c24584910cd2 0x7940fe827501e2 0xbec28b829b03e6)) (q (w 0x11b4208814d0146 0x18c430e837108de 0x1924235866d0752 0x12d42be847706de) (w 0x1594231844f0d1e 0x14fa011c0a305f6 0xbb4231413982be 0x11cc17084128413))))) (q (q (q (q (w 0x1a2c27b42f988ea 0xcae0dc84de8647 0x12ba19ac3fb0c71 0x53c27e433d86de) (w 0xcce3488332829f 0x1b1c092801b0465 0x116c3a1401b8d26 0xd5624886c4824b)) (q (w 0x4c603580530261 0xda40e6868d0645 0x55c30d856f06da 0x147c235859708e6) (w 0x1aac2b186890ada 0x17b2191c4630ad6 0x4962f0812508ae 0xb121aec1cb0dd5))) (q (q (w 0xd2c162c4270732 0x1a12169c00705a6 0x7aa1afc6ef005a 0xff417141eb85e6) (w 0x139c13d882286eb 0xc04881710d0a 0x33c30f40038442 0x154027861e8123)) (q (w 0xf7c1044171824a 0x1d7c2ce42098eca 0xdee33d8613095e 0x1a3a1c2c5ef08c5) (w 0x9ec1bd43998442 0x1594286843b0dde 0x1ae21bdc2210ada 0x4fe0ad813f006e)))) (q (q (q (w 0x1e6a1cdc1611011 0x159433d856d0a3e 0x4921cfc56b0d56 0xb5432041b7836e) (w 0x14409243ab8806 0x1c06b800c80a3 0x6343b6400d869e 0x31c1f283e70566)) (q (w 0x19dc2b6850d0862 0x81424e40d78ac6 0xa7414d829f04f2 0xb340f28502853b) (w 0xac28f84b50536 0x19ac3b9856f0ada 0x1c521d6c0a308c6 0x1d5c1af83c3803a))) (q (q (w 0xfdc203865a86bf 0xeac0fa864887a3 0x16240ab859483eb 0x5540ac85a68757) (w 0xe9c035808887a7 0x1a9c14385590062 0xc619385d900ea 0x2262df814d0b5d)) (q (w 0x14421ebc4910ee9 0xf4c1d543dd8806 0xf4e0b387508757 0x1cda182c4910609) (w 0x2ec34343e381ca 0x7e600381f88177 0x1aa21f2c40d0a9d 0x103c34d43ed800e))))))) (q (q (q (q (q (q (w 0x100620686d287df 0x186a00dc0a70035 0x884398440d88d6 0x95612a8124881f) (w 0x864092441188d2 0x86e10d81248433 0x4920c3c1870249 0x87c092424f849e)) (q (w 0x6ae0d58124843f 0x49210ac2150249 0x6b409242138426 0x16602c8124835b) (w 0x49202bc0570249 0x13c092405580aa 0x6260c48124809f 0x492126c24d0249))) (q (q (w 0x674092419b8336 0x67e0cf8124833b 0x492129c2530249 0x6d409241af835e) (w 0x4960d88124836b 0x16a0d2c1a70349 0x69c12d405b834e 0x69e0d382568363)) (q (w 0x95e0bc85d702d9 0x148c12dc45b07b9 0x96c0bb852687bb 0x96e12a853282ef) (w 0x5dc209c8370c3d 0x118c2b3832282ef 0x20dc1ee861e884f 0x554360880687bb)))) (q (q (q (w 0xdb420f85368873 0x1084165812f061e 0x27425b8575052a 0x197c1cf4295814a) (w 0xf2c17985650cf6 0x1482179c56b0d56 0x18c10f843d82d6 0x11360cf81248887)) (q (w 0x93402b80e907b9 0x1166126874881d3 0x19410c8055011d 0x15b400c87de88bb) (w 0x28c23183ad0cd6 0x9921d6c14d0033 0x28c4084265843e 0x117e2d785bf0112))) (q (q (w 0x11b610d8215038d 0x188a0f8c34b03e1 0x1d40d244758746 0x86010805a834b) (w 0x25408380df07b9 0xd8405e8248812b 0x740c240df833e 0x128411184b3045e)) (q (w 0x1d8c358422389c2 0x67c22c43418682 0x13bc3dd840e86c3 0xe04157832e881f) (w 0xcbe0718340855f 0x10421a0c27507d9 0x1d3c04a4411891a 0x3a60cf80e888b3))))) (q (q (q (q (w 0x444089807b0825 0x192203dc143028e 0x1e9223ec24107f6 0x190c24cc19f049a) (w 0x35412444a788fa 0x356028805707ba 0x904324840b094d 0x12ae22d8624894f)) (q (w 0x1944388841b07dd 0x6ee23587690376 0x1da4388840d054d 0x6ec13e846b0882) (w 0x19043598393072a 0x147c33d86890956 0x118c2b685650ac6 0x11ac23e84a70bfe))) (q (q (w 0x6ee12086490c22 0xf9a05cc0b90c49 0x67c3fe42a7833e 0xfbc06a81b487df) (w 0x3561208649049a 0x19241fd83090c85 0x6ec32581b58482 0xcc412b835687df)) (q (w 0x5c08282410c92 0x5e42eb80b90312 0x2e61208649036e 0x21242dd8111027d) (w 0x9d406584a9040e 0x88437787270212 0x7d41ee80170b2a 0x2e4028805700b2)))) (q (q (q (w 0x12d428f86450c22 0x15b4286818d0452 0x5e120864908c6 0xdec16781230785) (w 0x1c9c08480cb0952 0x94c11085d70eb2 0xfbc0c68229002e 0x147c28684b50cf6)) (q (w 0x17fc231856d0aca 0x3c4322861101aa 0x4fa00bc2410c92 0x44c1458727017a) (w 0x143442485bb0166 0x1734231856d0a3e 0x90432481bb0c96 0x17fa059c18d0b2a))) (q (q (w 0x6b40d580b3072e 0x7f40dd864b0b9a 0x11b410f8215036a 0x192c00b821b0b9a) (w 0x904324840b0376 0x2ce17083e4802f 0x191a05cc19f07d5 0x5e1208649002e)) (q (w 0x1a406ac04f0e79 0x2bc2ac84130432 0x1f84119412382ba 0x6260ce8434827f) (w 0x2c008801507b9 0x108c10d844a8017 0x5618d81748023 0xf61d0803d0f09)))))) (q (q (q (q (q (w 0xd143c584890606 0x1f6400541758742 0x69603b81a4833b 0xd1422483a50339) (w 0x6ae0c68726833b 0x146028805707b9 0x154202bc01d0655 0x2a0c2c18509c6)) (q (w 0xf120dac1ed075e 0x1aac305830705e6 0x71404a41b78ad6 0xcaa04ac059049a) (w 0x175c167829b07e6 0x6160c282f88377 0x12441aa83770015 0x7b603c800a838b))) (q (q (w 0x434237822704c1 0x84427c84d50942 0x2400783dc821b 0x126c2e540098026) (w 0x11ec1f282fa801f 0x11bc0c284b28027 0xc4c00980a5037a 0x79411184f90422)) (q (w 0x15ac35584e50536 0x19ec25a8157059e 0x118c2b6851f0aca 0xb9c0ed800a830b) (w 0x54c0db41f582c2 0xefc21d41b78b6e 0x15b425a851f059e 0x11da108c5650cf6)))) (q (q (q (w 0x84401742158836 0x158c33b850d0986 0x1d642eb801d0442 0x846231856d096a) (w 0x2a111c19f0f51 0xe8437942278642 0x10c415342298922 0x1a410c808e84a7)) (q (w 0x6e425f425782ba 0x15b428680a906be 0xe001801d08c6 0xb420c0c2110302) (w 0x1643bf41b98446 0x51c23683e7006e 0x56c41a8739036a 0x3741af82750866))) (q (q (w 0x1434004847901e2 0x47c25a87590bae 0x118c218856d036e 0x19d431281b90bf6) (w 0x15dc0d5403785a2 0x9dc0fe84a3035e 0x1ecc27282cf04f6 0xdc2d1825902ae)) (q (w 0x175c3ac8179003a 0x147c28684b50cf6 0x17ec231856d0aca 0x182c31584610372) (w 0x94c33a40378c4a 0x6043ac41ab85a2 0xf7c0c0c1d70bae 0x188c312862b05a2))))) (q (q (q (q (w 0x15b425a850d006e 0x3c40d585fb08c6 0x6d406b85a2836b 0x188c0d585fb08c6) (w 0xde1688675006e 0xb4401b85dd0ce9 0xdc16a8310806f 0x59c24140378816)) (q (w 0x6ae11087ec82cf 0x7d20dac3a10f2d 0xd7c2eb41b781b6 0x7d62ae80368373) (w 0xcba0dcc1b90eb1 0xf720fec349049a 0x13c02a812d0222 0x87c3bf838100d6))) (q (q (w 0x7d60fa8828809f 0x1aac386836f05e5 0x100c19542618ad6 0x1ffc11885d705cf) (w 0x147c0ab87b3059e 0x18042b684b509a6 0xbce23185650cf6 0x2c13a84370915)) (q (w 0xeac079804f0d0a 0x29438d81bb0296 0xe643ac85bb0132 0x180417986430bfe) (w 0x147c28684b50cf6 0xdc231856d0aca 0x6ee0fa80f10506 0x6ee0dd82d50c99)))) (q (q (q (w 0x663b280190b69 0xda0fac15304c1 0x62130c4ed08b6 0x13b200cc5b5029a) (w 0xc3ac428388b6 0x12d428685d703ea 0xd043d940038ada 0x147c33d86010006)) (q (w 0x1d94231856d0aca 0x116c17281c907be 0x6242188739038e 0x2401b81bb04c2) (w 0x5b401b845b1002 0x61441441bb806e 0x10fc23c87fd0806 0x20b401b874d04c2))) (q (q (w 0x98412981bb046e 0x6ee01b816d0376 0x6742ea813302e9 0x6ec099c2290922) (w 0xed4205803704c2 0x59e05a816682eb 0x23205bc0b702ed 0x2360ae877f03da)) (q (w 0x2a0bbc059043e 0x87c3bf808d063e 0x182c3158322833b 0x168c23185650cf6) (w 0x6ee0ba863306c2 0x5d4319860b0bdd 0x18a40dd85fb08c6 0xa7416541bb87f6)))))))) (q (q (q (q (q (q (q (w 0x7b61c5830f0782 0x18c034828b00f5 0x56c18e42298012 0x954006805104c3) (w 0x95402c8260801b 0x147c25a857e84ab 0x6760ae819c84c3 0x11c07e85990082)) (q (w 0xc342168480808f 0x133c419429d8722 0x1b7c112851901a2 0x1662068c6f70536) (w 0x5de185831702ee 0x20b414e84c901a1 0x168c1a9825481a3 0xcc40ac81570b22))) (q (q (w 0xb8c1fb862e844b 0x147c26987a684ab 0x6e00d851685e7 0xbe6318855d0b5d) (w 0xc4e3ac871d008d 0x196c318845b0fed 0x6bc0c686b6863b 0x55c110846702f2)) (q (w 0xeec30382590682 0x1ce4236822301e2 0xbe418e8431076a 0xd20d7c0090cda) (w 0xd1c05a80dd02b6 0x1c6201ac3310b5e 0x68c0d0829d014a 0xb0a111c15704fa)))) (q (q (q (w 0x91c0cd81ad00fe 0xecc13982750496 0xd423c83870bbe 0xfd4200407f81de) (w 0xa1c14e86ff0392 0x240ab846b04ea 0x66c0c581c2835b 0x454004846d0496)) (q (w 0xe40d681490226 0x181c077807f0686 0x198432d80350446 0xe623c843f0c3a) (w 0x1c4c05d85c307b9 0x2d406e80e10ec6 0x1fe19885af068e 0x68413980a50581))) (q (q (w 0x3760ab827d0346 0xc2c24082750495 0x1094161844b0852 0x52607783870bbe) (w 0x146429283db058d 0x1b2c13a87b30dfe 0x10402a8599062e 0xacc2098187089a)) (q (w 0x19540a483430e82 0x3bc3e8845b0436 0x374303819f015e 0x198401c807f02ae) (w 0xe6004846b0c3a 0xeec0d78479092e 0xdbc2df836906da 0x116c3f141498c62))))) (q (q (q (q (w 0x66e0cf86ca8317 0x105c0d1c45b0ca9 0x6be0c58630835b 0x115c12a41498292) (w 0x93c38241c38292 0x160426b83388437 0x740ca86790aee 0x1adc37b8515017e)) (q (w 0x88414d883f08ce 0x10cc0ff81c90c76 0x18ac1b4821b0bf6 0x123418382250c16) (w 0x241b784570c66 0x168c1a98410832b 0x115c1718633032a 0x6560a481c30662))) (q (q (w 0x6620e1c6bf04e5 0x149415d82c707ea 0x27428c856105ba 0x1afc06887b3014a) (w 0x70c1de870109e6 0x3742fd824f01de 0x18ac1b4836d0662 0xd4c00640d18c16)) (q (w 0xb8c11280d10b46 0xcc40ca8457060e 0x10140d1400d8292 0xd603f803481a3) (w 0xdd203fc0d10c61 0x36006807f08ae 0x115c06ec3f90c5d 0x2c19084848293)))) (q (q (q (w 0xd2c0f8849305a6 0x89a0cac4570c4a 0x3bc19f419985a6 0xcc40c985fb08ea) (w 0xec40fc41a38696 0x70e24783a1079a 0x18941a581a30c66 0x65422b82e30c5e)) (q (w 0x70a0cac00d06ce 0x11d41e641a38696 0x124c169800b0642 0x3741a5833103e2) (w 0xf5c1b5863281bb 0x2c12783210bf6 0x7c424982d308d2 0x189a0e1c34b0c56))) (q (q (w 0x70c317845507e2 0x16dc2d1814d01ba 0x37622b82e30c4a 0x68c1e6884b0331) (w 0x5361a5848f0742 0x654006836701b9 0x2c19086ec81bb 0xd3c0f8849305a6)) (q (w 0x115c31441498292 0x52612080070292 0x18ca0cac25b0eb9 0xb8c12885fb0326) (w 0x5340a4819508ae 0x341b380dd0482 0x5260e8860681bb 0x157c24886f30079)))))) (q (q (q (q (q (w 0xc6c162852e829b 0xd141ef86810642 0x37400686490c62 0x39c36780ba8327) (w 0x64c32d82bf0746 0x343248631068a 0x47205dc00901ba 0x16640aa820f035a)) (q (w 0x2ec33484950156 0xd142d7836708f2 0x37400686490c62 0x19b4099818a8177) (w 0x3432486310176 0xf4433440bb81ba 0x124409c800a81cf 0x2ea0c5c15f060a))) (q (q (w 0x3406e864904be 0xdac0a486308177 0x16fc330800d0c92 0x2ec04480dd0176) (w 0x53433640bb81ba 0x3432483a30176 0x18c205dc36701ba 0x3432480bb068a)) (q (w 0x97c06e81af01ba 0x3600680dd0c92 0xc84005847104d5 0x18c205dc3d70abe) (w 0x84c3e140dd8aba 0xc3434f8582829b 0x65636c87588327 0x6661c083790015)))) (q (q (q (w 0x16643e783170e41 0x6b6366852e8347 0x114210812f0535 0x98407e86fd017e) (w 0x147c18a81570552 0x70e37d854d09a6 0x9b437c832b0f65 0x147c0e180a5090e)) (q (w 0x198400686fb0a9a 0x192433481570c3a 0x19ec2cb41c38b5e 0x192433486fb0a8a) (w 0x3c33641f1801a 0x16bc0e1860703e2 0x7cc0e6812e801f 0x145c26680230142))) (q (q (w 0xcf40ca80c3017e 0x1984006845f0532 0x16fc05181570c3a 0xcf426640a18b5e) (w 0x49c26e857a817f 0x3419884f50126 0x3f401580450c3a 0x28c0ab80bf0eee)) (q (w 0x19242d785bf0142 0x55c00687288057 0x133438d80468127 0x7ac1e540a1895e) (w 0x19ec28e854d078a 0x2fe26684d109a6 0x2c30b82290d99 0x574046804f00aa))))) (q (q (q (q (w 0xe1c185821f0e36 0x1e641e283cb0b32 0x30e0ab8055801a 0x16041da83ed0cb5) (w 0x1ecc309827504f6 0x147c286867b0876 0x274061854d0a8a 0x19b40508099014a)) (q (w 0x1874330800d0126 0x18c4110864902ae 0xe2c18780388127 0x125c23586e70dd2) (w 0x19240ab800d08f2 0xc2c12b87068073 0x1041e283cb070e 0x68c25780fd0a8a))) (q (q (w 0x3430e8157017e 0x1a8442140a18012 0x19ec3d9829f0c26 0x1542a685450a3e) (w 0x19b40ab8661001a 0x192401c80a10132 0xac31880930c0e 0x7b2007c5af001e)) (q (w 0x1b9c2be830d0a3e 0xae23585970dd2 0x3e31880d1001d 0xe605180f50eb1) (w 0xa1a02ac009038d 0x243e540938012 0x30e00487d08143 0xa2a07ac0090ab1)))) (q (q (q (w 0x24144415d8012 0x68e00486bc832b 0x48a03dc00900f5 0x408740098012) (w 0x203c36d802300c2 0x128c25c84d909c6 0xa6c101825d085e 0x49c095850103e6)) (q (w 0x12bc13684dd0a2e 0x198400683d90af6 0x16bc05180890cd2 0x6334880b0b7e) (w 0xe843bd83650015 0x5ac0558281092a 0x15f428f883d0b32 0x116c32a841708ee))) (q (q (w 0x4318834506fa 0x16bc007800d0cd2 0x19841b581488003 0x2e2df8089001e) (w 0x2c011c1330cd9 0x1860008631001e 0x1d643b780f30e51 0x143425a81d10c0e)) (q (w 0x2ec33685970afa 0x3c006834506fa 0x184055c6310b5e 0x1f5c0da40018002) (w 0x19b42ea80bd0072 0x18c40ec800b0cd2 0x342df80890146 0x16bc000804b001e))))))) (q (q (q (q (q (q (w 0x2ac3f980008017 0x2b402840018016 0x54c330836a8017 0x3c06e866c801f) (w 0x1924007c5bf0002 0xe41b086068073 0x18607380398002 0x116c30385690ca9)) (q (w 0x1aac1e383870e9a 0x83414f851d0c62 0x4006831500c2 0x19242df81530cd2) (w 0x2ae2ae866c80c3 0x18405dc25f0001 0x27c053800480c3 0x143425a87590442))) (q (q (w 0x165c36e857d032e 0x8c002c22104fa 0x3c430e800d0662 0x8e03085bf0002) (w 0xe8424880150079 0xcc401180050cda 0x16fc078861d001a 0x3c324834d00c2)) (q (w 0x1b0a002c0010cb6 0xe1c01d85bf0d92 0x1d3419880f1068e 0x1430380010a5a) (w 0x18c432480010156 0x19b42ae8000800b 0x1601c8004801f 0x198430e800d0055)))) (q (q (q (w 0x192400285bf02a6 0x1605d8631001e 0x1400080f10069 0xf4c30f40018c62) (w 0xba4048400581b2 0x95c17f83290262 0x3635d82190452 0x12bc2ce80570535)) (q (w 0xf2c2a685450a3e 0x14242cd400f84da 0x115c39582d8802b 0x6000802388aa) (w 0x51a015c3fd0321 0xa1201ac243034a 0x1a0a01cc3bf028a 0x19cc2ba82cb104a))) (q (q (w 0x127c3dc82848077 0xcf407e85450ac2 0x28c13380c1047e 0x431e86610c3a) (w 0x1cba01ec5af02ae 0x1ec44128045047e 0x19cc1b682cb0076 0x11ac1c786e50326)) (q (w 0xa5441f405782ae 0x6bc1108313018e 0x8ec02b866d0e36 0x431e8157056e) (w 0x16bc318861d0cc2 0x18632d803d0b7e 0xabc29784370e49 0x6743e740918e36))))) (q (q (q (q (w 0x8fc023409f8082 0x6bc31e86610c3a 0x16fc2d781570002 0x199c0484047807a) (w 0x5c40ce4091855e 0x26404887f68157 0x1c6c0308607008e 0x18c411d80570cda)) (q (w 0x198430e803d0b7e 0x19240ab835b035e 0x18f432d82b70b5e 0x15f416f403d8002) (w 0x8f43ad82f30712 0x145c2a2819f093e 0x53c1b7833d0c0e 0x16bc0ab861d0146))) (q (q (w 0x7da023c0010c7a 0x2f42a180c30392 0xdb40cf803b07d2 0x9fc13c86070526) (w 0x17c41c786e504e6 0x16bc0ab86610c3a 0x2fa02bc0010c7a 0x4bc07d84ef06da)) (q (w 0x187430380c7107e 0x55c000863d0cc2 0x1540e482a70b5e 0xe241c681890e72) (w 0x10c4000863d070e 0xdb401d4061835e 0x187430380c70d3a 0x55c149863d0cc2)))) (q (q (q (w 0x18415385af0002 0x19b4218871b013e 0x16bc31881af00ae 0x192401e80470b7e) (w 0x19dc199403b80fe 0x3f426684cb0d8e 0x18f42df80890146 0x174a01ec5af0002)) (q (w 0xe542cb840d059a 0x132c344867b0726 0x28c23d84d10a3a 0x1fda023c4cd0d8e) (w 0x196c0e283210022 0x177424881950522 0x198430e80470cda 0x181c1c3803b035e))) (q (q (w 0x18f42df80a31026 0x462d780010112 0xdc42bd84dd0255 0x15e1c983950a56) (w 0x654148806d0389 0x17402b866d0922 0xc9c10f8561011e 0x1664060804102ca)) (q (w 0x4440a80f701fa 0xec0d786610c3a 0x28c4098607070e 0x4044863d0b7e) (w 0x1c6c0c540118b5e 0x18c4336805786fa 0x18f430380c70342 0xec2d78001035e)))))) (q (q (q (q (q (w 0x17240e6849c80c3 0xa3403e407f853e 0x1b8c2e486fe80fb 0x1f405081c90f6e) (w 0xb2c16d86cf0a5e 0x3143d886310842 0x3ec397809d017a 0x16bc330861d01fa)) (q (w 0xe1c030803b02be 0x18f41ca839308d6 0x103403f407d8002 0x14742cb84730d1a) (w 0x132c268867b0d12 0x11ac1ca807d099a 0x431e86610c3a 0xa4409c81c480fb))) (q (q (w 0x1f34050407f8922 0x110c193825705d6 0x19b403e80410f9e 0x6bc2d7806100fe) (w 0xec008815f070e 0x2740c1810c811f 0x6fc0f386c70cf6 0x9f43a280b10a0e)) (q (w 0x11ac11080c70efa 0x2bc36780aa8123 0x127204fc1af0c62 0x11ec2e481cf081a) (w 0x12bc17d86890a3a 0x133426584d10d8e 0xf3a050c0f9027e 0x1e400481b306b2)))) (q (q (q (w 0x95c385845d02e2 0x27c303400981ea 0x18f433083930122 0x47c1c38001087e) (w 0x23c0aa85990022 0xd62048c1af0b5e 0x12443b580ab8f3e 0x19b205dc32702be)) (q (w 0x5542cc80bb0122 0x6bc2d78001011e 0x4600883870076 0x3f2047c0ab07a9) (w 0x16fc04480a3008e 0x431e86610c3a 0x11e2d780110096 0x11ac2cb81df08e5))) (q (q (w 0x3b43fa80f48123 0x14bc0e9805a8157 0x774046807900ea 0x1b3c055821d0e16) (w 0xe1c04c863106fa 0x5542cc832702be 0xec025804700fa 0x10fc008802b0c0e)) (q (w 0x14ba046c5af035e 0x4b4012811500de 0xdfc010805b03ba 0x1c2c0348079087a) (w 0x3d40188021843a 0x181c04680a1017a 0x5542cc83270056 0xe54023815f00fa))))) (q (q (q (q (w 0x10fc31e86610c3a 0xe1c01d8001035e 0x440d885af0096 0x181c2638556804b) (w 0x16fc04480a31026 0x16bc00880010c7a 0xec0d780250cda 0x2ec3e980608023)) (q (w 0x19b4008802b80fe 0x6bc2d78001004a 0x7ba008c3870076 0xad4061866d0392) (w 0x196c01e819f098e 0x1a44347866f089e 0x132c36386770d12 0x3f430380bd099a))) (q (q (w 0x22405188130d06 0x6bc21f863d0b7e 0x4401d85af0002 0x15fc33180b2804b) (w 0x1b1c25782fb0a3a 0xf607e84cd09a2 0x20404282f500e5 0x146c34484bd0832)) (q (w 0x10bc21c82070a2a 0x11ac289827904fe 0x27c02783a6808f 0x3b402e80470b32) (w 0x12ec1be842f0392 0x27413186310842 0x9e401e8099014a 0x1874339851304fe)))) (q (q (q (w 0x57c0d7843f0cc2 0x181c235803b004a 0x18f42d780110a82 0x5c422140478002) (w 0x22027c0e50f9a 0x2bc318400982be 0x241d3877f02e2 0x1664193821f009e)) (q (w 0x1504303804702aa 0x16bc00081af0c7a 0xec012815f0022 0xae1d4802a8013) (w 0x16bc00080090cda 0x26012803b035e 0x142c0be82790e05 0xd8c04d86730a26))) (q (q (w 0x18742df80890146 0x2400885af0cc2 0x9623580010c7a 0x10641fe82c90541) (w 0x107c344859d06e6 0x47428a851702f6 0x14f42ad86d50f6e 0x98c41284210aaa)) (q (w 0x9e401e80a5013a 0x11ac339851304fe 0x8d40bf8012807b 0x1a24178823305c2) (w 0x132c36384af05f6 0x57c0104013899a 0xc43f38021864e 0x4c07c403182be)))))))))) (q (q (q (w 0x4b41be86308027 0x15408980130132 0x1f3401080630e76 0xc9c01880bd01d6) (w 0x57c01e81550b32 0x15043038025023e 0x10fc31e86610c3a 0xeec2d78001035e)) (q (w 0x240d880110076 0x204c3d586068013 0x18f42df80890146 0x19b424885af0002) (w 0xec0d780090027 0x16bc000802a8043 0x24336803b035e 0x105422340098042))) (q (w 0x15f42c384730832 0x144c21087b704c2 0x16fc04480a30136 0x10c00886610c3a) (w 0x87c01d8327008a 0x2402581af0f9e 0x11ac000863d0b5e 0x43))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429388853),(1,513165916040399436829324204202987924815896),(2,5030493191096055084262149191770232),(3,2040039),(4,1116976278525091848),(5,959350843269783592),(6,12806807955375152413734704155871307415658083868781158909517864),(7,18777495623497251484594150645281652768),(8,1116976278525435957),(9,614091105567917876040250097717),(10,10331320674755994132502),(11,123155570753623),(12,55011880721610457481650201),(13,11843048403695915188229),(15,7674638256168252850309),(16,9150287705673214918709),(17,249),(23,56830784599541309136064328824661385220),(25,14020912674527034843156),(26,4665503911648129457602633107906601),(27,17114497145),(28,381133865190024197486707170961054335418386),(29,1117015863091724341),(31,1148550411634524366),(38,936832844864520327),(39,5030634336813379387233452826755112),(40,84122438541352),(42,12483674284),(43,9408924968812025651357),(44,84122371432488),(47,1878056575118319633),(61,549702807765541160559204925560),(69,9408839372927153684625),(71,5192910944804581848723144618254488),(72,940872817162803912073542123548),(73,12819292332),(74,65288746488183215440928808),(75,1080985420899664029),(87,117110270566547),(88,572017629507002390),(89,33853944789828779494457388),(91,959350843269857414),(92,127006882062376),(97,100616858026134),(102,14942159957622517809158),(103,999920074092650643),(104,136353737015337),(105,1116976830361927800),(106,6493974569610130808872),(107,113950667423650901215600665),(108,828746454008995975),(111,1022608294705032899583736995880),(112,1040450275608043655),(115,136355549855864),(116,69823399006939383589814312),(118,66497266479428222669914165),(122,8191178622027387027601),(132,130870131137938629398536230),(144,123159597318240),(146,792724804889280552),(151,1819512527802261548),(166,6457081081462711713832),(174,17114325164),(179,66498779315121293119135889),(182,1744948),(183,71946615422695656987404639681611186180),(185,67076719624221),(186,17114521721),(187,5030634334696799954184574713077800),(192,422001312714235450117059392069860711530520),(193,14020912671778255814701),(194,20937795382505075874286921663490883609),(195,95118829854760),(199,2150098843603716459575852614696964),(204,121510330744989),(205,1040449724174753832),(206,8892312514568165326888),(207,127005875298344),(209,132503634845841),(211,1116994424627699753),(212,1950092727203307561),(213,1387138925357015081),(214,5030634334698534051732288294715512),(215,16644964472),(219,77076548127799228436258961),(220,767615916109437416138644619288),(221,968390476238168104),(222,38085074311363111413989420),(224,12684853301),(232,123709488275639),(235,36573585103536239895969821),(237,9408771827179080302737),(241,172879561029736284283962170484824893267992),(244,93702598165064096694992915),(247,945824577910313307724025806892),(250,207264451936285),(253,131957436235919),(254,69521167687164059169529896),(260,127002116825150),(264,20106723619282167172917925877398077464),(266,208913988026445),(267,42207877481547381159018757182532493448),(268,97318390079528),(271,132503030603816),(276,631416521322197803319407255672),(277,5030572426814613989120105539313717),(280,84629271732816998652125189),(286,1585320400987480096),(294,101717107744808),(297,1148550411634270248),(299,7674624743720103247912),(303,15101255833),(306,72845344517507293060857896),(311,53331683049501),(312,16711991508),(321,16107872377),(322,119687567288493311217205314),(327,53175367076025051668119190957466058772),(329,53332622925856),(331,1182071540368375069880947228587697766123405336),(337,1540300898059345987),(338,4685909891718528278550),(339,130857387352104),(341,139653278580857),(342,7674552683927042113669),(348,1540282755446136839),(350,1013427027905290373),(357,15053020595190753755202),(359,114859760166772154950852640),(360,15436775545),(362,1876020),(363,1013427027301343385),(370,125356540370998),(371,299613528365819289657567125508),(374,1697926885352685630),(379,9445746396066469290144),(382,1365185175439622160390),(383,7637744768020833730696),(388,140203907670182),(392,15302557817),(396,1585329197751713809),(401,114852638881378329361399833),(405,262473513798528459466831339524),(410,126458199482454),(411,1540287703248683030),(413,2080894),(416,1148544913606688831),(430,1387138925357047853),(437,4685950406522854178845),(449,72846045768535756489457800),(450,572023679975178295),(461,8191286718313780134033),(463,113944837581409748345438240),(467,1117016417612955768),(470,4464589483685653487641),(476,1720444883154165815),(481,1365185175439756402694),(494,9798992004),(497,100615851245715),(498,33853944789819433645621292),(502,1148544913606688958),(518,210028196782127),(519,4426842216587482886860787967758909355703238660),(531,4686017988557764313113),(533,436900847075852320),(546,3137845),(553,2031683),(556,65289853400928323191906440),(558,7674624745369370665000),(562,53332488298513),(563,279252317310844960),(573,169328750534676),(575,9150598491986426708088),(588,127005875183656),(590,1842030525603495980),(594,9408839379524223475862),(596,6247229765881803170348101124898822),(599,229254348840980),(600,67076719362077),(602,3547445),(606,3481873),(608,3252501),(617,3547417),(621,2629917),(626,66526963433497),(628,3252519),(630,16107995257),(631,14942340130748496445506),(632,14648255077280829849604),(635,262470492037476332793191841836),(644,153933305790481),(646,3547447),(647,551314261484843848226273820464185927213077),(655,3547457),(660,8191210155471317213326),(661,14610298737421724516418),(663,1117012568181407864),(666,572010482681421862),(667,486442092244631584),(668,1540300897388216399),(669,8080633258976881049740),(672,572008835561480217),(676,175928370339857),(677,9408956494009484279928),(696,238718271262851104),(698,436896997912608790),(709,88520953921552),(718,229254348840996),(732,1013431976379195542),(739,3579091739245717782560),(747,66524144902180),(750,140203907670241),(759,1697926885352685623),(761,210015244632126),(763,8301994186211859808392),(764,11437373169107428777991),(768,3113067),(783,1116972980930379896),(790,208915397386285),(806,15436906617),(815,25502146651),(819,1148554259388268664),(827,3383639),(828,3383607),(829,3416445),(832,1013428127954239645),(836,3383679),(842,2892061),(843,572023679639806007),(846,3579091739247999451158),(849,1148519072331514009),(850,140200082071702),(851,72845455256526777952116878),(853,3514721),(854,2892097),(855,508960090515382304),(858,122105418738546643319390230),(859,279253417023815712),(860,7010469897823791005838),(861,9150292209824074612856),(865,572010485298741277),(867,3416373),(868,118209782267967),(870,8892262985418631422092),(872,9408924968811622957209),(875,14906410421715883860000),(884,549492487027818528),(885,169328482099236),(888,436900847075967008),(902,193520556818461),(909,140202431127709),(911,67404108418090684514402440),(913,1540300897656692758),(923,86321730322579),(927,1396172513025081391),(931,8523817052),(933,193520556818449),(934,999917329071923353),(938,62129185759261),(940,169328482099220),(946,67),(952,1540282755446136851),(956,175930383720496),(959,72845344589573134576918664),(961,175934679031837),(964,140200014823574),(966,8302007711856162185364),(969,72846082459332233862955144),(972,193520556802065),(974,7896134314484615553175),(976,855785096552431769),(982,25502408812),(983,140203907670214),(984,15089828501747556081668),(985,175928370511897),(987,1819524075560099884),(988,193520556679200),(989,14647106643980540108804),(995,1387164214124494893),(999,1116971880478351369),(1002,74962293160180313788874872),(1004,77380144799408472895103136),(1016,74959046177398833338679416),(1023,126456051998774),(1026,572010485298495517),(1037,123314344747336098625716290),(1038,14906410425567597223968),(1043,139653412798585),(1046,107),(1047,125358687854678),(1055,279253417023766550),(1056,14905446627756126642193),(1059,8117288054694178087052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635751,get4 s2635751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x95c027839d01e9 0x15043038021033a 0x10400880010c7a 0x243e783270096) (w 0x460d7803b0b5e 0x4e01d81af0026 0x5ac3bf854b011d 0x4433684910026)) (q (w 0x1f3c0258327043e 0x401d80090082 0x30a004c1af0b5e 0x2bc1ee4011833e) (w 0x3fc05a83568027 0x9602880fe8043 0x59a015c0d300f5 0x32c1e14031812e))) (q (q (w 0x12d41528759045a 0x9f41dc86c30b0e 0xe3c00480f10442 0xee000863d0cda) (w 0x1abc01ec24d01bd 0xe3c0a983c90a86 0x36c0104041862a 0x16642c5809500b2)) (q (w 0x93401e85430632 0xfdc32d83bb071e 0x10420485bf0c7a 0x2433483f70cb6) (w 0x18f401d86070cda 0x67c12440218002 0x2b405b4041849a 0x2012022c0750087)))) (q (q (q (w 0x18f4336838f02a6 0x2bc01240478002 0x2d412680db02b6 0xec3038631004b) (w 0x12e02385bf0012 0x13e3a586ad0a91 0x66202dc0530fe1 0x1dfc0d640618706)) (q (w 0x2d429d80ed043a 0xa3410b406f8012 0xeec030806e80e7 0x1d408986b880c3) (w 0x1a430f809300aa 0x16c039806100c6 0x162c06d8631015e 0xe3c004804f0b32))) (q (q (w 0x18f401d86070cda 0x12c01083bb0002 0xcaa010c0470b7e 0x167402f829b014e) (w 0x11bc27b851f095e 0x81c100854d0a8a 0xdbc13787990dd2 0x181c0a986610c3a)) (q (w 0x431e838d0712 0xac4194403b862e 0x1940c382ff0052 0x3a014c21908ba) (w 0xdbc0a983150eaa 0x11e0338264801f 0xc2c0f084150a6d 0x12e22e8065030e))))) (q (q (q (q (w 0x14bc03b811b00a9 0x5841cd81470286 0xf2c34a812880bf 0x7c043830b00ba) (w 0x15200fc10b026e 0x17c00f808b04d2 0x584023804b02ba 0x7e10f836f00b2)) (q (w 0x42c09484db0535 0x51c0a0805d04ea 0x992023c07501aa 0x46402a852f00da) (w 0x51c0a18077022e 0x12e02c81610736 0x1adc0bc818d0249 0xf74025827508ce))) (q (q (w 0x87c00f80d3008e 0x7041b7800f0cd2 0xec2cc816100b2 0x840048661070e) (w 0x181c1108153023e 0x12d408484a8801f 0x32406582390396 0x1bc421585c70a9a)) (q (w 0x3c1b7870d0d3a 0x8840a986610c3a 0x3e000863d0c0e 0xff441f83410cb5) (w 0x7e0a983bb0042 0x13bc3dd801b0dad 0x46429782db050a 0x42c02180ff00b6)))) (q (q (q (w 0xe6c0a3814300ea 0xe1c0a986610c3a 0x431e838d0712 0x6e05e800902c2) (w 0x724237817d031d 0x57425884670d6e 0x7c064801b04ea 0xe1c1b784650b32)) (q (w 0x54c01086610c3a 0x18f430386310442 0x6e00781a70002 0x32413d817d02dd) (w 0x1bc42e3846f0a9a 0xdbc0b9870d0d3a 0x1984303800f0036 0x3e0a980010c7a))) (q (q (w 0x6e06d824d0d49 0x1a943c4803f0069 0x11942cc816103b6 0xa44204866906de) (w 0x84007801b01b6 0x6f200fc0010012 0x10ac23781e5040a 0xe1c1b781730de2)) (q (w 0x3c11b801b003e 0x8423c80090cc2 0xfb4073400f82a6 0x7e1dd83870042) (w 0x32436383ff0951 0x20fc0e48517005a 0x9d40ae829b0d6e 0x884010861d003e)))))) (q (q (q (q (q (w 0x431e86690c0e 0x18c0a68054803f 0x14a40a380d30052 0xa605a805902b6) (w 0x122401483ed03f5 0x3c2df86310936 0xa600483bb0042 0x354043813b0019)) (q (w 0x360ae80690432 0x5642cc80590052 0x841dd8387003e 0x2400785bf02b6) (w 0x1bac066881c803f 0x19dc3b882b90eb2 0x15342a1851f096a 0x18f4330861d0792))) (q (q (w 0x181c33483150002 0xa42cc401f803e 0x56c006801f02b2 0x7c0ac859900b2) (w 0xeec010800f0b7e 0x75438f400d8012 0xe04018812d01da 0x18c4035815b016a)) (q (w 0x1640068667076e 0x2400f81590b32 0x6c00785bf0042 0x19a420480210012) (w 0xa6c420829e801b 0xcb419b81e88037 0x1bac00e87bb0152 0x19e433b86c70eb2)))) (q (q (q (w 0x13a400d85150a2e 0xe2414284ef0982 0xdb414b401b871a 0xa602c819c803f) (w 0x1bac3b882b905f9 0x150c25a86770eb2 0x166400d83c90a9a 0x1c6c0bb801f0052)) (q (w 0x2407886610c3a 0x3400785bf0042 0x6e31880010c7a 0x5ec0be840f0509) (w 0x82c232857106da 0x7e1c683890442 0x1d6437583c30d69 0x19e436385f90356))) (q (q (w 0x88436b85150a2e 0x1a9c13a802a805b 0xc7c03c81a9055a 0xb6c3dc852f0a9a) (w 0xe3400f859909de 0x56c30e83870712 0x3400d802d0e36 0x3c30380210b7e)) (q (w 0x431e800901e2 0x211c002401f8cc2 0x14bc0cc80bd00d6 0x2d40ad82ef0aea) (w 0x32c1e184ae8057 0x1ee434e85c70a8a 0x166401584ef06da 0xb400f804f0526))))) (q (q (q (q (w 0x3c4330861d0e36 0x16fc00d81a70012 0x4010863d001e 0x18c200dc6310c0e) (w 0x8400480290e36 0x1664006800f0b7e 0x66200fc01b02b2 0x129406781a30d9a)) (q (w 0x1605a8229000a 0x24029806300c1 0x340ac85990296 0x4b2014c00f0b7e) (w 0x444333806b0702 0xa4069861f000a 0x8400480b501b2 0x52c006800f0b7e))) (q (q (w 0x69c00d81590b32 0x94002c631003e 0x6e004800f0b7e 0x51c25e80710105) (w 0x13c2a483870a36 0x7e02483170416 0x6dc02d806b00c1 0x36c057801f0b32)) (q (w 0x14004815b0522 0x8400785bf001a 0x4a00dc6310036 0xc94035804d0052) (w 0x140108291036e 0x1664006800f0b7e 0x4e004801b02b2 0xd5c08083e300b5)))) (q (q (q (w 0xc9402686bb0026 0xa4406d81b700d6 0x6c0a581590b32 0x3c2df800d000a) (w 0x401083bb0012 0x1e4c022822a8003 0x58c1a8821f00b2 0x1f6417b87d4800b)) (q (w 0x58c1a884910da2 0x1e423f83ce801b 0x1643c98005027a 0x5442cc8327043e) (w 0x58c006866d06d6 0xd440d786070cc2 0x1600480010c92 0xe9c29d87d5079d))) (q (q (w 0x5a41a882bd004e 0x3605a82d706fa 0x34c2fb873700a1 0x2d40008649001a) (w 0x6bc00285bf0012 0x2c22c40058c62 0xd4412681630f1a 0x19240028631001b)) (q (w 0x18c406880090002 0x9c2002c4570003 0x60028001000e 0x2002c3890525) (w 0x101c00040078816 0x3e00c80008013 0x18ba009c3ad0001 0x2600480010506))))))) (q (q (q (q (q (q (w 0x188a00cc4030001 0x6e00086250376 0x7e32e81750c71 0x862fe81750c11) (w 0x9e01f83010f5d 0x1d94014c3850001 0xb620e87ac8057 0xac41684270bfd)) (q (w 0x109a018c0010eca 0x1eca01ac001105a 0x1864307819f0d92 0x118c2b6851f006a) (w 0x100c1f240358002 0x3bc00881c90077 0x9e4239874705c2 0x190c31a82ed04fe))) (q (q (w 0x10fc01880350c22 0x159433d846b0012 0xc6003800108c6 0xc9c05e85090b1d) (w 0x17ec1d186810b72 0x15b42698009001e 0x20b42fe800108c6 0x3e01887650052)) (q (w 0xbb413a819b0c51 0x423181d10c16 0x12d4019803a8053 0x1a242b6851f081a) (w 0x11ac23982e10ac6 0x1d1c23185650cf6 0x197c0f740338002 0x127429e83730592)))) (q (q (q (w 0x9e422d86370c5a 0x188c30782ed0026 0x1d1c20682e10052 0x10fc007882d08e6) (w 0x15b428f846b0012 0x158c34485650cf6 0xc41dd800108c6 0xca007c0010816)) (q (w 0x118c2b684b508f6 0x18b409040298002 0xc8c28786250f6e 0x18042b1867705da) (w 0x11ac239874705c2 0x423185650cf6 0xc415186108063 0x118c2b186770052))) (q (q (w 0x242014c43f0002 0x3cc22887230a72 0x143c3db82cf0306 0xbb400982790066) (w 0x19dc2b684b50a3e 0x1d1c17086010ac6 0x159433d846b08e6 0xeec229800108c6)) (q (w 0x421f84610052 0xb9a007c009001e 0x19ec3d982310c02 0x15940e5851f09a6) (w 0x118c2eb84e50ada 0xaaa014c1570002 0xc2431f403182ea 0x840cf845b0062))))) (q (q (q (q (w 0x400f801b0052 0x18d40ba864a8037 0x6e000801b0043 0x1a0405e83270029) (w 0x18cc2e084d30b72 0x423180130ada 0x18fc1d186650c42 0x400f801b0bba)) (q (w 0x400780090816 0x406b8462802b 0x1ec401c84f08037 0xe7c29580a5013a) (w 0x8f43dc828f0596 0x18643218157000a 0x15b425a84d30a3e 0x15ac35585630cee))) (q (q (w 0x118c2b2867b0c02 0x100c0c240058002 0x159433d86010052 0x17fa014c00108c6) (w 0x10c4014801b054e 0x2421f80050676 0x16f2002c015001e 0x18a400983a900ae)) (q (w 0xcea009c65d0c32 0x1400985dd001e 0x19ec300800f0012 0x102c00084630aca) (w 0x1600083fb0002 0x42007c35d0ef1 0x72400785a101de 0x9e40598472801f)))) (q (q (q (w 0x11ac3a382ed04fe 0x19ec2018765087e 0x16c400484630aca 0x1400085a502ea) (w 0x15b428f84b5001e 0x16940ba85b108c6 0x3e00285ab0002 0xec016845b0b51)) (q (w 0x103413c82e10b46 0x10fc17687470f5a 0x147c00280090eca 0x1a242b2867b0ada) (w 0x4600084630ac6 0x2400185dd0b4d 0x118c2d585ad0eca 0x400280110b62))) (q (q (w 0x57401383ec8007 0x168400181c90bba 0xcc400885b104a6 0x1400485ab001e) (w 0x4205800107f6 0x195c0ba86368007 0x2605c85fa800b 0x102007c36d1035)) (q (w 0x126400140118f3a 0x190c12f86388027 0x18fa009c0030026 0xe142ff4015870a) (w 0x1d941c2401b8042 0x5d415582e50043 0x441780130002 0x116c01b8014804f)))))) (q (q (q (q (q (w 0x9c3b280010bfa 0x97c00140158026 0x400a87650036 0x67c3d040138026) (w 0xbb42fe8275049a 0x18e400187650bde 0x400682e4802b 0x4c00180170006)) (q (w 0x3424c85fa801b 0xaaa006c02b0006 0x5c00680010bba 0x427680130006) (w 0x2c083400d88b6 0xa005c0030206 0x2415383030022 0x8431940098bf6))) (q (q (w 0x40068009006e 0x1934004c0130662 0x24314845b0002 0xc24c85fc8013) (w 0x38c0748104801b 0x38402182e5049a 0x4001800d0692 0x116c172400d88b6)) (q (w 0x1e0c2e040118002 0x36c01286a3048a 0x4231856d0a3e 0x440cf8003049a) (w 0xb92008c3df0012 0x116c008838f007a 0x2423185630006 0x36000800d07be)))) (q (q (q (w 0x143400180f10301 0x24231856d096a 0x19ec30080118002 0x41ef84630aca) (w 0x640024017801a 0x16000801708b6 0x3c411683c3045d 0x82400040178006)) (q (w 0x16006800504fa 0x3c43b2815303c5 0x3613e82210006 0x143400180f1005d) (w 0x8b400e85630cee 0x15b425a8221045e 0x18ca00cc00108c6 0x6e00080370d2e))) (q (q (w 0xdc00d80150c7d 0x141ef800908c6 0x2400281bb0002 0x18ca00dc00107be) (w 0x17ea00ec001006e 0x6c0018563007a 0xf7c004838f000a 0x1400e800108c6)) (q (w 0x6c00a84628037 0xf7c002801d0002 0xf7c00480050376 0x3c10a40058002) (w 0xe341c4849d09de 0x6e400c8277025e 0x1d9439f82110f8e 0x1434110800301e2))))) (q (q (q (q (w 0x159433d856d096a 0x4400081d708c6 0x118c2b2867b0c02 0xfec000400f8002) (w 0x3c00ac0090023 0x3c1fd801e801f 0x16f2007c001000a 0x2423181f5004a)) (q (w 0x1400187650c06 0x41fd80098002 0x1a5c3ff400f801e 0x540078001000a) (w 0x3c11b8008801f 0x400283350022 0x26000800505a2 0x3e3b285ef0c05))) (q (q (w 0x5a008c3fb0025 0xf8405885f3088a 0x4e13e8221032e 0x34009800f08c5) (w 0x1400483310a6a 0x2419880110002 0x400287ff0002 0x240ba8005104e)) (q (w 0x4d43a6400d8002 0x6ec1a4800b03fa 0x38c1268001000a 0x440048003001a) (w 0x1c00483310002 0xb52001c16d0003 0xc18840018002 0xc31840018002)))) (w 0x230002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h42 h44 h52 h58 h59 h62 h64 h79 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2635751 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1190 32),(R u52 Z2660 52),Z4057⟩,⟨Z374,Z1566,(R (R Z3236 u59 59) u64 64),Z374⟩,⟨Z613,(R u101 Z1995 101),Z3569,Z613⟩,⟨Z901,Z2373,Z3881,Z901⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2776,Z4101⟩,⟨Z470,(R u37 (R u1 Z1666 1) 37),Z3319,Z470⟩,⟨Z678,Z2051,Z3620,Z678⟩,⟨Z972,Z2414,Z3924,Z972⟩⟩,⟨⟨Z141,Z1372,Z2863,Z4133⟩,⟨Z516,Z1811,Z3415,Z516⟩,⟨(R u79 Z772 79),(R (R Z2220 u105 105) u123 123),Z3756,(R u79 Z772 79)⟩,⟨(R u85 Z1062 85),Z2444,Z3960,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1470 u30 30),Z3052,Z4156⟩,⟨Z547,(R u37 Z1913 37),Z3489,Z547⟩,⟨(R u79 Z808 79),(R u37 Z2296 37),Z3854,(R u79 Z808 79)⟩,⟨Z1128,(R u52 Z2601 52),(R Z4023 u42 42),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1197 32),(R u52 (R u36 Z2666 36) 52),Z4064⟩,⟨Z401,Z1592,(R Z3261 u125 125),Z401⟩,⟨Z617,(R u101 Z2000 101),Z3575,Z617⟩,⟨Z923,Z2383,Z3895,Z923⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2806,(R Z4117 u42 42)⟩,⟨(R Z481 u42 42),(R u101 (R u65 Z1698 65) 101),Z3325,(R Z481 u42 42)⟩,⟨(R Z695 u30 30),(R Z2058 u100 100),Z3663,(R Z695 u30 30)⟩,⟨Z990,(R u79 Z2418 79),Z3932,Z990⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1391 u89 89) u123 123),(R Z2910 u116 116),Z4138⟩,⟨Z528,(R u37 Z1879 37),Z3430,Z528⟩,⟨(R u79 Z776 79),Z2253,Z3762,(R u79 Z776 79)⟩,⟨Z1076,(R (R Z2460 u44 44) u64 64),(R Z3995 u42 42),Z1076⟩⟩,⟨⟨Z287,(R (R Z1496 u89 89) u125 125),(R (R Z3103 u116 116) u123 123),Z4162⟩,⟨Z554,(R u101 Z1933 101),Z3501,Z554⟩,⟨Z816,(R u62 Z2332 62),Z3861,Z816⟩,⟨(R u21 Z1140 21),(R (R Z2643 u113 113) u116 116),Z4028,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1205,(R u37 (R u21 Z2720 21) 37),Z4085⟩,⟨(R u1 Z408 1),(R u79 Z1598 79),Z3298,(R u1 Z408 1)⟩,⟨(R u79 Z645 79),(R u36 Z2024 36),Z3591,(R u79 Z645 79)⟩,⟨Z944,Z2390,(R Z3907 u42 42),Z944⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),Z2837,(R Z4121 u42 42)⟩,⟨Z496,Z1756,Z3333,Z496⟩,⟨Z723,Z2170,Z3672,Z723⟩,⟨(R Z1038 u116 116),Z2425,Z3939,(R Z1038 u116 116)⟩⟩,⟨⟨Z175,Z1430,(R u57 Z2928 57),Z4143⟩,⟨(R Z538 u15 15),(R u101 Z1894 101),Z3437,(R Z538 u15 15)⟩,⟨(R u32 Z791 32),Z2262,Z3813,(R u32 Z791 32)⟩,⟨(R u21 Z1086 21),Z2484,Z4002,(R u21 Z1086 21)⟩⟩,⟨⟨Z300,(R (R Z1549 u96 96) u126 126),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z300⟩,⟨Z565,(R u37 Z1959 37),Z3521,Z565⟩,⟨(R u21 (R u1 Z842 1) 21),(R u62 Z2349 62),Z3868,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1156 85),(R u52 Z2648 52),(R Z4039 u42 42),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,(R u62 Z2768 62),Z4089⟩,⟨Z459,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z3314 u96 96) u126 126),Z459⟩,⟨(R u79 Z657 79),Z2031,Z3616,(R u79 Z657 79)⟩,⟨Z959,Z2409,Z3915,Z959⟩⟩,⟨⟨(R u65 Z127 65),Z1358,Z2849,Z4126⟩,⟨Z501,(R u36 Z1774 36),Z3378,Z501⟩,⟨(R u79 Z765 79),(R (R Z2195 u44 44) u59 59),Z3742,(R u79 Z765 79)⟩,⟨(R u21 Z1044 21),Z2429,Z3951,(R u21 Z1044 21)⟩⟩,⟨⟨Z184,(R Z1443 u96 96),(R u122 (R u121 Z2976 121) 122),Z4150⟩,⟨(R u79 Z543 79),(R u101 (R Z1904 u69 69) 101),Z3447,(R u79 Z543 79)⟩,⟨(R u32 Z797 32),(R Z2273 u100 100),Z3825,(R u32 Z797 32)⟩,⟨(R u85 Z1107 85),Z2541,Z4012,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1557 32),Z3211,(R u79 Z335 79)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1972 37),Z3546,(R (R Z589 u28 28) u44 44)⟩,⟨Z883,Z2362,Z3876,Z883⟩,⟨(R u85 Z1170 85),(R u52 Z2654 52),Z4052,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1191 32),(R u52 (R u36 Z2661 36) 52),Z4058⟩,⟨Z378,Z1571,(R (R Z3258 u123 123) u125 125),Z378⟩,⟨Z614,(R u101 Z1996 101),Z3570,Z614⟩,⟨Z903,(R Z2379 u126 126),Z3882,Z903⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2792,(R Z4114 u42 42)⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),Z3321,Z471⟩,⟨Z684,Z2052,Z3635,Z684⟩,⟨Z983,(R u79 Z2415 79),(R Z3929 u42 42),Z983⟩⟩,⟨⟨(R u36 Z150 36),Z1375,(R Z2906 u116 116),Z4134⟩,⟨Z520,(R Z1813 u100 100),Z3418,Z520⟩,⟨(R u79 Z773 79),(R (R Z2222 u105 105) u123 123),Z3758,(R u79 Z773 79)⟩,⟨(R u85 Z1064 85),(R (R Z2456 u44 44) u64 64),Z3982,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,(R u85 Z1475 85),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4157⟩,⟨Z548,(R u37 Z1915 37),Z3491,Z548⟩,⟨(R u79 Z810 79),(R u101 Z2317 101),Z3858,(R u79 Z810 79)⟩,⟨(R u21 Z1130 21),Z2639,Z4024,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1199 32),(R u52 (R u36 Z2667 36) 52),(R Z4081 u42 42)⟩,⟨Z403,(R u79 Z1595 79),(R (R Z3263 u123 123) u125 125),Z403⟩,⟨Z618,Z2011,Z3578,Z618⟩,⟨Z934,Z2385,Z3896,Z934⟩⟩,⟨⟨(R u1 Z90 1),Z1288,Z2811,(R Z4118 u42 42)⟩,⟨Z486,(R u36 Z1724 36),Z3327,Z486⟩,⟨(R Z697 u30 30),(R u57 Z2076 57),Z3665,(R Z697 u30 30)⟩,⟨Z1016,Z2420,Z3933,Z1016⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1393 u89 89) u123 123),(R Z2911 u116 116),Z4140⟩,⟨Z532,(R u37 (R Z1888 u5 5) 37),Z3432,Z532⟩,⟨Z777,Z2255,Z3763,Z777⟩,⟨(R u21 Z1077 21),(R (R Z2461 u44 44) u64 64),(R Z3996 u42 42),(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1532,(R u62 (R u57 Z3106 57) 62),Z4164⟩,⟨(R u79 Z555 79),(R u101 Z1934 101),Z3505,(R u79 Z555 79)⟩,⟨Z818,(R u62 Z2339 62),Z3863,Z818⟩,⟨(R u21 Z1142 21),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4030,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨(R u1 Z417 1),(R u79 Z1599 79),Z3307,(R u1 Z417 1)⟩,⟨(R u79 Z647 79),Z2026,Z3610,(R u79 Z647 79)⟩,⟨Z945,Z2394,Z3908,Z945⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2838,(R Z4123 u42 42)⟩,⟨Z497,Z1765,Z3337,Z497⟩,⟨(R u79 Z756 79),(R (R Z2191 u44 44) u59 59),Z3716,(R u79 Z756 79)⟩,⟨(R Z1039 u116 116),(R u79 Z2426 79),Z3943,(R Z1039 u116 116)⟩⟩,⟨⟨Z178,Z1434,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4144⟩,⟨(R u79 Z539 79),(R u101 Z1895 101),Z3439,(R u79 Z539 79)⟩,⟨(R u32 Z793 32),Z2265,Z3816,(R u32 Z793 32)⟩,⟨(R u85 Z1103 85),Z2485,Z4004,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1552 u96 96) u126 126),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R (R Z326 u5 5) u15 15)⟩,⟨Z566,(R u37 Z1960 37),Z3522,Z566⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2351 u42 42),Z3873,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R u52 Z2649 52),Z4041,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1221,(R u62 Z2770 62),Z4096⟩,⟨Z460,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z3316 u96 96) u126 126),Z460⟩,⟨(R u79 Z660 79),Z2045,Z3617,(R u79 Z660 79)⟩,⟨Z967,Z2411,Z3917,Z967⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u59 59),Z2855,Z4129⟩,⟨Z503,(R u36 Z1775 36),Z3384,Z503⟩,⟨(R u79 Z767 79),Z2201,Z3747,(R u79 Z767 79)⟩,⟨(R u21 Z1050 21),Z2435,Z3952,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z191 u100 100),(R Z1446 u96 96),(R u122 (R u121 Z2980 121) 122),Z4151⟩,⟨(R u79 Z544 79),Z1905,Z3452,(R u79 Z544 79)⟩,⟨(R u79 Z804 79),(R Z2274 u100 100),Z3830,(R u79 Z804 79)⟩,⟨(R u85 Z1110 85),(R u52 Z2553 52),Z4016,(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1558 32),(R (R Z3232 u59 59) u64 64),(R u79 Z343 79)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1985 101),Z3563,(R (R Z590 u28 28) u44 44)⟩,⟨Z894,Z2366,Z3878,Z894⟩,⟨(R u85 Z1171 85),(R u52 (R u36 Z2655 36) 52),(R Z4054 u42 42),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1193 32),(R u52 (R u36 Z2663 36) 52),Z4061⟩,⟨Z379,(R Z1579 u15 15),(R (R Z3259 u123 123) u125 125),Z379⟩,⟨Z615,(R u101 Z1997 101),Z3572,Z615⟩,⟨Z906,(R Z2380 u126 126),Z3883,Z906⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2795,(R Z4115 u42 42)⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),Z3322,Z473⟩,⟨(R Z692 u30 30),Z2053,Z3654,(R Z692 u30 30)⟩,⟨Z985,Z2416,Z3930,Z985⟩⟩,⟨⟨(R u36 Z156 36),(R Z1388 u89 89),(R Z2907 u116 116),Z4135⟩,⟨Z521,(R Z1814 u100 100),Z3424,Z521⟩,⟨(R u79 Z774 79),Z2250,Z3759,(R u79 Z774 79)⟩,⟨(R u85 Z1068 85),(R (R Z2458 u44 44) u64 64),Z3983,(R u85 Z1068 85)⟩⟩,⟨⟨Z285,(R u85 Z1481 85),(R u122 Z3090 122),Z4160⟩,⟨(R u79 Z550 79),Z1931,Z3495,(R u79 Z550 79)⟩,⟨(R u79 Z812 79),(R (R Z2325 u105 105) u125 125),Z3859,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4025,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),(R u37 (R u21 Z2710 21) 37),(R Z4082 u42 42)⟩,⟨Z404,(R u79 Z1596 79),Z3295,Z404⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z2016 36),Z3579,(R (R Z640 u5 5) u15 15)⟩,⟨Z936,Z2387,Z3900,Z936⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2823,(R Z4119 u42 42)⟩,⟨Z489,(R Z1737 u42 42),Z3328,Z489⟩,⟨Z719,(R u57 Z2080 57),Z3668,Z719⟩,⟨Z1020,(R u79 Z2421 79),Z3934,Z1020⟩⟩,⟨⟨Z172,Z1428,(R u57 Z2924 57),Z4141⟩,⟨(R Z533 u15 15),(R u101 Z1889 101),Z3433,(R Z533 u15 15)⟩,⟨(R u32 Z789 32),Z2256,Z3764,(R u32 Z789 32)⟩,⟨(R u21 Z1080 21),Z2482,Z4000,(R u21 Z1080 21)⟩⟩,⟨⟨Z289,Z1543,(R u62 (R u57 Z3111 57) 62),Z4166⟩,⟨(R u79 Z556 79),Z1957,Z3517,(R u79 Z556 79)⟩,⟨Z821,(R u62 Z2343 62),Z3864,Z821⟩,⟨(R u21 Z1143 21),(R (R Z2645 u116 116) u123 123),Z4031,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,Z2753,Z4087⟩,⟨(R u65 Z434 65),(R Z1601 u96 96),(R (R Z3312 u96 96) u126 126),(R u65 Z434 65)⟩,⟨(R u79 Z648 79),(R u36 Z2028 36),Z3614,(R u79 Z648 79)⟩,⟨Z954,Z2399,Z3909,Z954⟩⟩,⟨⟨(R u65 Z118 65),(R Z1335 u89 89),Z2839,Z4124⟩,⟨Z498,(R u36 Z1770 36),Z3339,Z498⟩,⟨(R u79 Z760 79),(R (R Z2193 u44 44) u59 59),Z3719,(R u79 Z760 79)⟩,⟨(R Z1040 u116 116),(R u79 Z2427 79),Z3945,(R Z1040 u116 116)⟩⟩,⟨⟨Z179,Z1440,(R u122 (R u121 Z2974 121) 122),Z4145⟩,⟨Z541,(R u101 Z1896 101),Z3443,Z541⟩,⟨(R u32 Z794 32),Z2268,Z3820,(R u32 Z794 32)⟩,⟨(R u85 Z1104 85),Z2486,Z4010,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1553,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R u79 Z331 79)⟩,⟨(R Z586 u28 28),(R u37 Z1961 37),Z3524,(R Z586 u28 28)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2356,Z3874,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1167 85),(R u52 (R u36 Z2650 36) 52),Z4042,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1224,(R u62 Z2771 62),Z4097⟩,⟨Z462,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3317,Z462⟩,⟨(R Z669 u69 69),Z2046,Z3618,(R Z669 u69 69)⟩,⟨Z969,(R u79 Z2412 79),Z3921,Z969⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u59 59),Z2858,Z4130⟩,⟨Z512,Z1782,Z3395,Z512⟩,⟨(R u79 Z768 79),(R (R Z2217 u105 105) u123 123),Z3749,(R u79 Z768 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2437,Z3954,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z247,(R u21 Z1461 21),(R u122 (R u121 Z2981 121) 122),Z4153⟩,⟨(R u79 Z545 79),(R u37 Z1907 37),Z3456,(R u79 Z545 79)⟩,⟨(R u79 Z805 79),(R u37 Z2278 37),Z3833,(R u79 Z805 79)⟩,⟨(R u85 Z1111 85),(R u52 Z2554 52),Z4018,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1560 32),(R (R Z3233 u59 59) u64 64),(R u79 Z346 79)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1986 101),Z3564,(R (R Z591 u28 28) u44 44)⟩,⟨Z897,Z2368,Z3879,Z897⟩,⟨Z1182,(R u52 (R u36 Z2657 36) 52),Z4055,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1196 32),(R u52 (R u36 Z2664 36) 52),Z4062⟩,⟨Z400,(R u79 Z1591 79),(R (R Z3260 u123 123) u125 125),Z400⟩,⟨Z616,(R u101 Z1999 101),Z3574,Z616⟩,⟨Z921,Z2382,Z3886,Z921⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1248 57),(R Z2804 u126 126),(R Z4116 u42 42)⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z3323,Z476⟩,⟨(R Z694 u30 30),Z2057,Z3661,(R Z694 u30 30)⟩,⟨Z989,(R u79 Z2417 79),Z3931,Z989⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1390 u89 89) u123 123),(R Z2908 u116 116),Z4137⟩,⟨Z522,(R (R u36 Z1840 36) u44 44),Z3427,Z522⟩,⟨(R u79 Z775 79),Z2252,Z3760,(R u79 Z775 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2459 u64 64),Z3986,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z286,(R u85 Z1487 85),(R u122 Z3091 122),Z4161⟩,⟨(R u79 Z551 79),(R u101 Z1932 101),Z3500,(R u79 Z551 79)⟩,⟨Z814,Z2329,Z3860,Z814⟩,⟨(R u21 Z1133 21),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4026,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),(R u37 (R u21 Z2716 21) 37),Z4083⟩,⟨Z405,Z1597,Z3296,Z405⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z2022 36),Z3589,(R (R Z644 u5 5) u15 15)⟩,⟨Z941,Z2388,Z3902,Z941⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2829,(R Z4120 u42 42)⟩,⟨Z492,Z1755,Z3331,Z492⟩,⟨Z720,(R Z2165 u105 105),Z3670,Z720⟩,⟨(R Z1037 u116 116),(R u79 Z2424 79),Z3937,(R Z1037 u116 116)⟩⟩,⟨⟨Z173,Z1429,(R u57 Z2925 57),Z4142⟩,⟨(R Z534 u15 15),(R u101 Z1890 101),Z3434,(R Z534 u15 15)⟩,⟨Z790,Z2259,Z3810,Z790⟩,⟨(R u21 Z1083 21),Z2483,Z4001,(R u21 Z1083 21)⟩⟩,⟨⟨Z291,(R (R Z1548 u96 96) u126 126),(R u62 (R u57 Z3112 57) 62),Z291⟩,⟨(R u79 Z557 79),Z1958,Z3519,(R u79 Z557 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u62 Z2345 62),Z3866,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1144 21),(R (R Z2646 u113 113) u123 123),Z4033,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1218,(R u62 Z2764 62),Z4088⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z3313 u96 96) u126 126),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z656 79),(R u36 Z2029 36),Z3615,(R u79 Z656 79)⟩,⟨Z956,(R Z2406 u15 15),Z3914,Z956⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2840,Z4125⟩,⟨Z500,(R u36 Z1773 36),Z3341,Z500⟩,⟨(R u79 Z761 79),(R (R Z2194 u44 44) u59 59),Z3722,(R u79 Z761 79)⟩,⟨(R Z1041 u116 116),(R u79 Z2428 79),(R Z3950 u42 42),(R Z1041 u116 116)⟩⟩,⟨⟨Z181,(R Z1442 u96 96),(R u122 (R u121 Z2975 121) 122),Z4147⟩,⟨Z542,(R u101 Z1898 101),Z3445,Z542⟩,⟨(R u32 Z796 32),(R Z2270 u100 100),Z3823,(R u32 Z796 32)⟩,⟨(R u85 Z1106 85),Z2487,Z4011,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1554 32),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u79 Z334 79)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1969 37),Z3525,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2359,Z3875,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1169 85),(R u52 (R u36 Z2653 36) 52),Z4047,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1227,(R u62 Z2773 62),Z4098⟩,⟨Z465,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z3318,Z465⟩,⟨Z671,Z2047,Z3619,Z671⟩,⟨Z971,Z2413,Z3922,Z971⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1365 u28 28) u59 59),Z2859,Z4132⟩,⟨Z515,Z1808,Z3412,Z515⟩,⟨(R u79 Z771 79),(R (R Z2219 u105 105) u123 123),Z3752,(R u79 Z771 79)⟩,⟨(R u85 Z1060 85),Z2439,Z3958,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,(R u21 Z1467 21),(R u122 (R u121 Z2982 121) 122),Z4155⟩,⟨Z546,(R u37 Z1908 37),Z3488,Z546⟩,⟨(R u79 Z807 79),(R u37 Z2291 37),Z3835,(R u79 Z807 79)⟩,⟨(R u85 Z1112 85),Z2594,Z4021,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1562 32),(R (R Z3234 u59 59) u64 64),(R Z349 u69 69)⟩,⟨Z612,(R u101 Z1988 101),Z3566,Z612⟩,⟨Z898,Z2370,Z3880,Z898⟩,⟨(R u32 Z1187 32),(R u52 (R u36 Z2659 36) 52),Z4056,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
