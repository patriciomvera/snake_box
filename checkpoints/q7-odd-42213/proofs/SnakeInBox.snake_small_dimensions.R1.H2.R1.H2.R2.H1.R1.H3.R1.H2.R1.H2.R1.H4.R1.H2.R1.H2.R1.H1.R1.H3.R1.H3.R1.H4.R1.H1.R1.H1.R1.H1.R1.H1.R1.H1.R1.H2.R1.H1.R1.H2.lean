import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2742721 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 9298167940976811278492) (lf 3178861)) (node (lf 42333143965709) (lf 12685107355) (lf 132506789404901) (lf 138550679928886)) (node (lf 18143619768341) (lf 40136872591368) (lf 62129789599792) (lf 18143619768341)) (node (lf 125906229469349) (lf 62128917192721) (lf 141304224686305) (lf 125906229469349))) (node (node (lf 10000375941) (lf 11216124826914795126800) (lf 8523604055) (lf 125353990062096)) (node (lf 10403094675) (lf 139100905971885) (lf 136904835670185) (lf 139651399532616)) (node (lf 119859250954395) (lf 14631420108) (lf 679987) (lf 119859250954395)) (node (lf 100617059377319) (lf 132506252353681) (lf 3211529) (lf 100617059377319))) (node (node (lf 10134610055) (lf 32988906012692) (lf 53332488618016) (lf 92369446043676)) (node (lf 99516339658901) (lf 1613893) (lf 139104396091621) (lf 139653278580836)) (node (lf 6375858209) (lf 15906480269) (lf 8389615675) (lf 6375858209)) (node (lf 8560118009301034123428) (lf 51682885550102) (lf 3326251) (lf 8560118009301034123428))) (node (node (lf 79790579942186610048679940) (lf 34088551759894) (lf 59380406452260) (lf 123156577386536)) (node (lf 5838675991) (lf 47833655336967) (lf 13503521126143398363182) (lf 5838675991)) (node (lf 123705863905425) (lf 13893165199) (lf 139104060407996) (lf 123705863905425)) (node (lf 7315234853) (lf 53332555702301) (lf 3342663) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 6510338139) (lf 3260783)) (node (lf 113809185431687) (lf 68723570860061) (lf 132506789404873) (lf 1835104)) (node (lf 17593863946248) (lf 110514274869385) (lf 141303419314353) (lf 17593863946248)) (node (lf 1026919682631049348) (lf 123709085573321) (lf 1157564759124345056) (lf 1026919682631049348))) (node (node (lf 13221666949) (lf 132503030833321) (lf 123710025162959) (lf 85772107743256)) (node (lf 29138736029715) (lf 1135011022429847708) (lf 1941613) (lf 136353804124246)) (node (lf 51129505521685) (lf 7315529805) (lf 2040023) (lf 51129505521685)) (node (lf 1035927981531660455) (lf 1522266157846519826) (lf 3227941) (lf 1035927981531660455))) (node (node (lf 1122313) (lf 101716973625493) (lf 1013431976714698912) (lf 109961632350236)) (node (lf 12147957909) (lf 1459221259950268420) (lf 139104127590573) (lf 136355548954736)) (node (lf 2214830105) (lf 7449747535) (lf 2072701) (lf 2214830105)) (node (lf 385069) (lf 6241869907) (lf 3178813) (lf 385069))) (node (node (lf 92919001325703) (lf 136901614297269) (lf 129757943210148) (lf 1474612)) (node (lf 3691175955) (lf 12027664488512367419398) (lf 140203907735759) (lf 3691175955)) (node (lf 29140078370853) (lf 1712209) (lf 69826438225983) (lf 29140078370853)) (node (lf 12685025453) (lf 12839492372788972978204) (lf 3260747) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 69825498701903) (lf 3252619)) (node (lf 7674638247921714299016) (lf 68723570745373) (lf 132506789388489) (lf 2031736)) (node (lf 720660063086346376) (lf 1044945627757707400) (lf 9445818464107209818288) (lf 720660063086346376)) (node (lf 30239321546759) (lf 132505178595473) (lf 3195139) (lf 30239321546759))) (node (node (lf 2617319431) (lf 3959857203) (lf 1843297) (lf 117657945423896)) (node (lf 29138736029701) (lf 8523341883) (lf 68727060930637) (lf 126458870415456)) (node (lf 2213753419977885646860) (lf 3984911095072614285324) (lf 2089143) (lf 2213753419977885646860)) (node (lf 26391030841380) (lf 1605780) (lf 3227943) (lf 26391030841380))) (node (node (lf 40134925950983) (lf 103366241058964) (lf 1153045214430625952) (lf 126454307012636)) (node (lf 12147925125) (lf 125907571875973) (lf 1957999) (lf 139654620758136)) (node (lf 6509830161) (lf 7449862223) (lf 68727664771132) (lf 6509830161)) (node (lf 1433773) (lf 14967087323) (lf 3350935) (lf 1433773))) (node (node (lf 92918464454789) (lf 136901614280857) (lf 61029808365639) (lf 139650057355316)) (node (lf 5838921751) (lf 113812943986823) (lf 1144045712428351662) (lf 5838921751)) (node (lf 55528088969221) (lf 53331750395977) (lf 69826371108926) (lf 55528088969221)) (node (lf 11611185293) (lf 14832853149) (lf 3293521) (lf 11611185293)))) (node (node (node (lf 4630814725) (lf 62125695688745) (lf 6376087639) (lf 85771570872336)) (node (lf 3422724115) (lf 103916399665309) (lf 128108474212521) (lf 123158724870216)) (node (lf 828750302635262088) (lf 181425459019852) (lf 1007699) (lf 828750302635262088)) (node (lf 56628540137479) (lf 132506252353741) (lf 3293443) (lf 56628540137479))) (node (node (lf 4765048839) (lf 1482805) (lf 436900847076114464) (lf 131951596797976)) (node (lf 99516071190675) (lf 8523341871) (lf 68726792429613) (lf 139653010145376)) (node (lf 121506572181645) (lf 15906480325) (lf 2039929) (lf 121506572181645)) (node (lf 97318121808009) (lf 47834326425623) (lf 3195179) (lf 97318121808009))) (node (node (lf 22541666230281) (lf 34638307581975) (lf 59930162274341) (lf 139648446742556)) (node (lf 30238247673875) (lf 1630279) (lf 69826572574799) (lf 30238247673875)) (node (lf 53328528744465) (lf 14966989007) (lf 139104127525053) (lf 53328528744465)) (node (lf 3288703013) (lf 68725987057755) (lf 3342661) (lf 3288703013))) (node (node (lf 92919001391241) (lf 4228358203) (lf 60480052543526) (lf 123157516910646)) (node (lf 100615582834823) (lf 1035945575865442438) (lf 62129722499121) (lf 100615582834823)) (node (lf 10773132750418941878276) (lf 53331750395921) (lf 141304359002337) (lf 10773132750418941878276)) (node (lf 15906218125) (lf 139103322218701) (lf 3318163) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 1826911) (lf 3309933)) (node (lf 24740957888517) (lf 1548349) (lf 128108608659657) (lf 139650191573046)) (node (lf 13745439023113) (lf 43985364631560) (lf 62129655382064) (lf 13745439023113)) (node (lf 125906229436549) (lf 101553310987325458780586000) (lf 141303956250849) (lf 125906229436549))) (node (node (lf 11074117765) (lf 132503030849705) (lf 8523604047) (lf 126453501706256)) (node (lf 84672462880915) (lf 139100905971869) (lf 9150666052579048063144) (lf 123159664394326)) (node (lf 1286173) (lf 1679437) (lf 67076786634802) (lf 1286173)) (node (lf 127005338443943) (lf 8855446076609906966672) (lf 3178773) (lf 127005338443943))) (node (node (lf 13355835527) (lf 29140413874196) (lf 123710025212065) (lf 98966515908636)) (node (lf 10537345173) (lf 55530505183301) (lf 139104396091597) (lf 131956831289446)) (node (lf 4228079639) (lf 1695823) (lf 8523833435) (lf 4228079639)) (node (lf 8560081976655523119240) (lf 14967038103) (lf 3178801) (lf 8560081976655523119240))) (node (node (lf 79791760605864921497911300) (lf 855785096552431766) (lf 130307766132933) (lf 138549740404776)) (node (lf 30238247673863) (lf 56629748359175) (lf 13503584177088541343790) (lf 30238247673863)) (node (lf 88521156264080) (lf 16040845519) (lf 1153060608667254972) (lf 88521156264080)) (node (lf 7315365933) (lf 68725987057693) (lf 3162443) (lf 7315365933)))) (node (node (node (lf 9798992004) (lf 7449600047) (lf 53332690001999) (lf 3285391)) (node (lf 1187857) (lf 33538661785629) (lf 132506789404841) (lf 1867876)) (node (lf 17593863929864) (lf 114912455614601) (lf 9445818464107210014928) (lf 17593863929864)) (node (lf 1368103) (lf 132505178595529) (lf 1157564758855909600) (lf 1368103))) (node (node (lf 13221798021) (lf 797232803100295312) (lf 140202833862863) (lf 100065759117336)) (node (lf 29139004465171) (lf 1564735) (lf 68727060930661) (lf 138552827412566)) (node (lf 51131384602653) (lf 6241755205) (lf 2039991) (lf 51131384602653)) (node (lf 1035927981531652230) (lf 14832672917) (lf 3309861) (lf 1035927981531652230))) (node (node (lf 13745036271623) (lf 103366442524836) (lf 1153045214564941984) (lf 117658213859356)) (node (lf 99516339626117) (lf 13758963909) (lf 1080994217999302828) (lf 138554572243056)) (node (lf 6509830173) (lf 6375989319) (lf 68726792364093) (lf 6509830173)) (node (lf 483373) (lf 8255152219) (lf 3244349) (lf 483373))) (node (node (lf 110511187370119) (lf 101717107875993) (lf 127558718357668) (lf 123157382692916)) (node (lf 5838659603) (lf 12027736546106405347334) (lf 140203907735727) (lf 5838659603)) (node (lf 55528357437477) (lf 53331750412361) (lf 69827176546398) (lf 55528357437477)) (node (lf 11879686285) (lf 15101305051) (lf 3293515) (lf 11879686285)))) (node (node (node (lf 4630585349) (lf 11879702671) (lf 6510338127) (lf 3187075)) (node (lf 7674638256168252850312) (lf 11658617006051033448476) (lf 132506789388457) (lf 2064508)) (node (lf 828750302635278484) (lf 1044949476249747592) (lf 9445818464106941382832) (lf 828750302635278484)) (node (lf 56628540153895) (lf 123709085556937) (lf 3227907) (lf 56628540153895))) (node (node (lf 4764803079) (lf 3557187603) (lf 53332690051153) (lf 123155503644696)) (node (lf 29139004465157) (lf 4228309039) (lf 68727060930605) (lf 131956428636256)) (node (lf 88521223397525) (lf 14832771277) (lf 1892567) (lf 88521223397525)) (node (lf 22542538801160) (lf 14765555860) (lf 3309863) (lf 22542538801160))) (node (node (lf 22541666164741) (lf 846777897163456660) (lf 6913040483) (lf 131951865233436)) (node (lf 6641530511650192507012) (lf 15369609413) (lf 69826572574823) (lf 139654889193596)) (node (lf 18143888220177) (lf 7449731087) (lf 563017030879117372) (lf 18143888220177)) (node (lf 1532077) (lf 14832853147) (lf 3178821) (lf 1532077))) (node (node (lf 92919001325701) (lf 136901614182553) (lf 56631493189671) (lf 1490998)) (node (lf 47832446984199) (lf 118210990497927) (lf 1974385) (lf 47832446984199)) (node (lf 29140078338053) (lf 62127843418185) (lf 1153061708313116862) (lf 29140078338053)) (node (lf 15906218149) (lf 15101305037) (lf 3277139) (lf 15906218149)))) (node (node (node (lf 10000343173) (lf 62125695688721) (lf 8523604059) (lf 100065222246416)) (node (lf 3422740499) (lf 139100906021045) (lf 136905372803273) (lf 126457259802696)) (node (lf 1946378259) (lf 1695949) (lf 1007667) (lf 1946378259)) (node (lf 10846928735012546469894) (lf 132506252353737) (lf 3326211) (lf 10846928735012546469894))) (node (node (lf 10134560903) (lf 29140480991253) (lf 53332622934048) (lf 136349643374616)) (node (lf 10268876947) (lf 140200551866551) (lf 13429734148748914294828) (lf 126459138850916)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 140754200363192) (lf 8117414157133615890572)) (node (lf 101716168319113) (lf 51682885648454) (lf 3244331) (lf 101716168319113))) (node (node (lf 40133852274697) (lf 34088551858214) (lf 59380406698052) (lf 98967321215016)) (node (lf 47830433718291) (lf 47834058006599) (lf 69826572574767) (lf 47830433718291)) (node (lf 88521223381137) (lf 16040730831) (lf 140754468831452) (lf 88521223381137)) (node (lf 4094042157) (lf 53332555816989) (lf 3211591) (lf 4094042157))) (node (node (lf 110511187435657) (lf 4094124083) (lf 56631426072614) (lf 125356540198966)) (node (lf 118207768879239) (lf 1646665) (lf 62129789829200) (lf 118207768879239)) (node (lf 10773348923201055662084) (lf 62128917192777) (lf 141304358904033) (lf 10773348923201055662084)) (node (lf 1433647) (lf 16980353229) (lf 3195235) (lf 1433647))))) (node (node (node (node (lf 141838207991812) (lf 3154436111) (lf 53332690034775) (lf 3211631)) (node (lf 86321394720901) (lf 33539064504349) (lf 128108608659625) (lf 1638472)) (node (lf 17593863946260) (lf 43985364615176) (lf 141303419363561) (lf 17593863946260)) (node (lf 810742502202318980) (lf 101553901283135817486237712) (lf 1157564759124410608) (lf 810742502202318980))) (node (node (lf 13221601413) (lf 132503030849681) (lf 123710025195735) (lf 138548129792016)) (node (lf 1220629) (lf 139100905906333) (lf 9150634525732254580904) (lf 126458199326806)) (node (lf 18143888236565) (lf 5436448837) (lf 2089209) (lf 18143888236565)) (node (lf 100616656707719) (lf 6107619411) (lf 3277077) (lf 100616656707719))) (node (node (lf 13356032135) (lf 32988905898004) (lf 141302345474209) (lf 100066027552796)) (node (lf 99516071190661) (lf 55530236715013) (lf 139104396091565) (lf 138553901154406)) (node (lf 6375858199) (lf 5436465223) (lf 8523833403) (lf 6375858199)) (node (lf 8560118005452542083208) (lf 122060220711062) (lf 3211569) (lf 8560118005452542083208))) (node (node (lf 92918464454791) (lf 101717107974313) (lf 128108474179749) (lf 139649252048936)) (node (lf 47830433718279) (lf 56630687948871) (lf 13503584176538181550126) (lf 47830433718279)) (node (lf 123156108116112) (lf 14966972559) (lf 2089087) (lf 123156108116112)) (node (lf 3984766962290204639244) (lf 68725718491165) (lf 3195211) (lf 3984766962290204639244)))) (node (node (node (lf 1089541) (lf 4058562945784431820814) (lf 69825498701911) (lf 3309935)) (node (lf 44533509529617) (lf 68723570810925) (lf 128108608430249) (lf 1884262)) (node (lf 101715631349909) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 101715631349909)) (node (lf 30239724216359) (lf 114912858284177) (lf 3162371) (lf 30239724216359))) (node (node (lf 1105927) (lf 1080961229026328720) (lf 1008928926708973774) (lf 1245208)) (node (lf 15944596496389) (lf 4228341815) (lf 62129722662989) (lf 139652339056726)) (node (lf 51129237020685) (lf 7315497029) (lf 2089191) (lf 51129237020685)) (node (lf 1384489) (lf 1802436) (lf 3162407) (lf 1384489))) (node (node (lf 22541666164743) (lf 103366442524820) (lf 9445746397716005126304) (lf 123155772080156)) (node (lf 10537312389) (lf 15369576645) (lf 1135039063399170220) (lf 139654083887216)) (node (lf 2214797329) (lf 7449731143) (lf 68727664902236) (lf 2214797329)) (node (lf 483375) (lf 6376087635) (lf 3277117) (lf 483375))) (node (node (lf 110512261111943) (lf 101716973658265) (lf 1062977070777794724) (lf 126455917625396)) (node (lf 47832446984211) (lf 118211393167559) (lf 132507191861423) (lf 47832446984211)) (node (lf 29139809902597) (lf 62127843434569) (lf 69827176546366) (lf 29139809902597)) (node (lf 15906250925) (lf 139103322218715) (lf 3342667) (lf 15906250925)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 8523620447) (lf 3219847)) (node (lf 1204243) (lf 11658900734477227950124) (lf 136904835899593) (lf 2080894)) (node (lf 828746454143238280) (lf 1044949476249731208) (lf 9445818463007429755056) (lf 828746454143238280)) (node (lf 56627600613383) (lf 132505178579145) (lf 3252619) (lf 56627600613383))) (node (node (lf 2617434119) (lf 3959873587) (lf 53332689952801) (lf 125354526933016)) (node (lf 10182728842672787832836) (lf 69823216672815) (lf 62129722466349) (lf 136354475212896)) (node (lf 103914654638229) (lf 15906513101) (lf 1892535) (lf 103914654638229)) (node (lf 26391030841352) (lf 14765555860) (lf 3326247) (lf 26391030841352))) (node (node (lf 40133852209157) (lf 1499191) (lf 194620404039779) (lf 136349911810076)) (node (lf 1237015) (lf 15369543813) (lf 62129856897103) (lf 1237015)) (node (lf 53328528777241) (lf 4058707078566841466894) (lf 68726725247036) (lf 53328528777241)) (node (lf 1532079) (lf 122060556427418) (lf 3227973) (lf 1532079))) (node (node (lf 110511187370117) (lf 1116994424628641944) (lf 61029808136231) (lf 109963377180726)) (node (lf 100615582834835) (lf 127007083520135) (lf 62129856946257) (lf 100615582834835)) (node (lf 55528894341157) (lf 44535388905489) (lf 141304359002361) (lf 55528894341157)) (node (lf 12684992653) (lf 16980386013) (lf 3178845) (lf 12684992653)))) (node (node (node (lf 11074084997) (lf 62125695672361) (lf 69825364418639) (lf 1179664)) (node (lf 3025491222364862709779) (lf 139100906021021) (lf 136905372803241) (lf 131954818023496)) (node (lf 6107144219) (lf 1794253) (lf 811091) (lf 6107144219)) (node (lf 10847144907794660253702) (lf 123709085524113) (lf 3350935) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 33538661720085) (lf 436900847076114464) (lf 138548666662936)) (node (lf 10537312403) (lf 140200551833775) (lf 13429788193594314162220) (lf 131956697071716)) (node (lf 4228128791) (lf 15906611405) (lf 8523849851) (lf 4228128791)) (node (lf 101716705222793) (lf 51682885648406) (lf 3260715) (lf 101716705222793))) (node (node (lf 40134926016521) (lf 34088551858198) (lf 59380406698020) (lf 100066832859176)) (node (lf 1677910023) (lf 56630151028807) (lf 69826438291535) (lf 1677910023)) (node (lf 123705863938201) (lf 14966972615) (lf 140754468831420) (lf 123705863938201)) (node (lf 7315267629) (lf 68725718605853) (lf 3227975) (lf 7315267629))) (node (node (lf 110512261177481) (lf 8254890043) (lf 60480052314150) (lf 126456051843126)) (node (lf 819738705199775878) (lf 44535120453641) (lf 62129789829168) (lf 819738705199775878)) (node (lf 10773348927599370608644) (lf 53331750363153) (lf 141304224751857) (lf 10773348927599370608644)) (node (lf 3288719399) (lf 14832738461) (lf 3309923) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 69825498701915) (lf 3244399)) (node (lf 918828892453707908) (lf 68723570860085) (lf 136905372803303) (lf 1753174)) (node (lf 13745371906056) (lf 128106595147973) (lf 132507057660081) (lf 13745371906056)) (node (lf 1026915284316102788) (lf 101553901350691461298487312) (lf 1157564759124410592) (lf 1026915284316102788))) (node (node (lf 11074183301) (lf 97318390276241) (lf 140202833862875) (lf 139647641436176)) (node (lf 15944596496403) (lf 851282596235411612) (lf 9150666052579047833768) (lf 131955757547606)) (node (lf 33537319477275) (lf 6241787981) (lf 2040039) (lf 33537319477275)) (node (lf 127004935774343) (lf 5839151123) (lf 3178789) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 103916265447573) (lf 1153045214564942032) (lf 1277980)) (node (lf 10268876933) (lf 1459208065542299652) (lf 139104127590605) (lf 139653412798566)) (node (lf 1318945) (lf 6376005711) (lf 8255135803) (lf 1318945)) (node (lf 8560118009301034123400) (lf 6376104027) (lf 3326257) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 101717107974297) (lf 129757943210180) (lf 100067638165556)) (node (lf 47832447000599) (lf 56630687883271) (lf 132507192058063) (lf 47832447000599)) (node (lf 1351717) (lf 8781650092566125265038) (lf 69827243663423) (lf 1351717)) (node (lf 11879686309) (lf 12839366271999406604316) (lf 3244363) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 6510338135) (lf 3342703)) (node (lf 7674566190327676371080) (lf 68723570810909) (lf 136905372803301) (lf 1966192)) (node (lf 6789122479188201341064) (lf 936859236700815496) (lf 8892402629997261095088) (lf 6789122479188201341064)) (node (lf 56628003282983) (lf 132506252353743) (lf 3187075) (lf 56628003282983))) (node (node (lf 1543577607) (lf 3691421747) (lf 1144036915530088654) (lf 109961363914776)) (node (lf 29139004497941) (lf 69823216705591) (lf 62129722662957) (lf 125359358771296)) (node (lf 51131384569877) (lf 7315628109) (lf 2089175) (lf 51131384569877)) (node (lf 26940786663461) (lf 1802388) (lf 3211559) (lf 26940786663461))) (node (node (lf 40133852209159) (lf 101167217803412) (lf 1153045214564843680) (lf 125354795368476)) (node (lf 12147990677) (lf 13490495621) (lf 1135037413527748780) (lf 138555109113976)) (node (lf 6509830169) (lf 5302181903) (lf 68727664902204) (lf 6509830169)) (node (lf 163831125229612) (lf 4501428942933745877018) (lf 3309885) (lf 163831125229612))) (node (node (lf 84122371432581) (lf 136901614280873) (lf 1892455) (lf 131953475846196)) (node (lf 5838659591) (lf 127007486189767) (lf 1144046262788341934) (lf 5838659591)) (node (lf 55528894308389) (lf 62128917192783) (lf 69827176415294) (lf 55528894308389)) (node (lf 12684992677) (lf 16980353243) (lf 3178833) (lf 12684992677)))) (node (node (node (lf 4630683653) (lf 26941189333009) (lf 69825364451415) (lf 83572547584016)) (node (lf 1543675923) (lf 11658900734477227884572) (lf 136904835899561) (lf 117661166649416)) (node (lf 828750302635278472) (lf 745549) (lf 1007715) (lf 828750302635278472)) (node (lf 56628540203047) (lf 114912724066449) (lf 3260675) (lf 56628540203047))) (node (node (lf 4764917767) (lf 3691405331) (lf 53332622934096) (lf 126454038577176)) (node (lf 10182836931262867980292) (lf 8523341879) (lf 68726792429645) (lf 138553498501216)) (node (lf 121508719763613) (lf 14832738501) (lf 1761463) (lf 121508719763613)) (node (lf 26391030824968) (lf 1761367) (lf 3162411) (lf 26391030824968))) (node (node (lf 40134925950981) (lf 30239992635415) (lf 1876069) (lf 138548935098396)) (node (lf 1677910035) (lf 1026932878649892996) (lf 62129856897071) (lf 1677910035)) (node (lf 53328528777233) (lf 14027448519) (lf 141304224522429) (lf 53328528777233)) (node (lf 12483674284) (lf 1810525) (lf 3293509) (lf 12483674284))) (node (node (lf 110512261111941) (lf 1116994424494424216) (lf 60480052543558) (lf 117659958689846)) (node (lf 118207768879251) (lf 118211393151111) (lf 62129856716849) (lf 118207768879251)) (node (lf 55528894275589) (lf 62128917192781) (lf 141304359002353) (lf 55528894275589)) (node (lf 15906349229) (lf 15101304989) (lf 3277149) (lf 15906349229)))) (node (node (node (lf 13221568645) (lf 62125695639569) (lf 6376054863) (lf 123154966773776)) (node (lf 10134659219) (lf 103915996946589) (lf 132506789159081) (lf 138551887888456)) (node (lf 102265051635858) (lf 1794255) (lf 811059) (lf 102265051635858)) (node (lf 10847144912193109417990) (lf 132505178546321) (lf 3178761) (lf 10847144912193109417990))) (node (node (lf 13355786375) (lf 32988906012708) (lf 53332622835744) (lf 139648178307096)) (node (lf 12147925139) (lf 105015844192430) (lf 13429788191944442740780) (lf 138553766936676)) (node (lf 6375612439) (lf 14832738445) (lf 8389615707) (lf 6375612439)) (node (lf 6789194545579406164104) (lf 47834259308566) (lf 3309867) (lf 6789194545579406164104))) (node (node (lf 40134926082057) (lf 30239925518358) (lf 55531914428452) (lf 1376296)) (node (lf 3691192343) (lf 56630687899719) (lf 69826438291503) (lf 3691192343)) (node (lf 123705863938193) (lf 16040714439) (lf 140754468700348) (lf 123705863938193)) (node (lf 4094009381) (lf 68725987057741) (lf 3293511) (lf 4094009381))) (node (node (lf 110512261243017) (lf 12819341499) (lf 1071984270166769830) (lf 131953610063926)) (node (lf 1253401) (lf 43985364631620) (lf 508967238280806448) (lf 1253401)) (node (lf 99517145063557) (lf 62127843385361) (lf 141304224751841) (lf 99517145063557)) (node (lf 4228259887) (lf 16980353181) (lf 3342691) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ba36ac2df0775 0x1b6615b86d78a7a 0xf0236dc5190add 0xb7c1e046dd881e) (w 0x1b8620a86d88dbf 0x73c15a818d04b5 0x16542d385bb02f6 0x142c685930b1e)) (q (w 0x1b96269856c8dc7 0xc8404380890121 0x130401482d68113 0x1b9e2ad83ad075e) (w 0x1ba609980a1023d 0x15bc375c51b04b9 0x1bbe29083bc8ddb 0x972378c0bd0015))) (q (q (w 0x1bd607886f3845e 0x93237bc53d0aa1 0xf120ddc2510376 0xec237cc42905da) (w 0x1bf606886fb859e 0x197a36ec0e10db9 0x1a2237fc69104e6 0x197a380c6930afe)) (q (w 0x114c23b470384da 0x1c1e06483ae8e0b 0x15d634a85750d25 0x156a384c6ff0a75) (w 0x1a3c345870b8982 0x18542f2470d8d26 0x11e17980468e1f 0x1a2a388c4a10a75)))) (q (q (q (w 0x1c4e32f86850932 0x1c5632f826b0ce5 0x1bfc31647178c5a 0x1c6628c856a8dff) (w 0x1c0c316471b8776 0x1c7e16583ac8e3b 0x157a390c26f0e21 0x126c29d47238af2)) (q (w 0x190e06486428e4b 0x816104820504b5 0x1142104c2cb0769 0x8bc12147278736) (w 0x1cae25485608e53 0x17aa381c7030cd1 0x73c18c85bf0bf2 0x1cbe05f824c8e5b))) (q (q (w 0x1c6a398c0bf0015 0x2a1a7c34f06a6 0x16742e0435385e6 0x1140e245c1839e) (w 0x1cce0d282628e37 0x157a39ac51f08bd 0x30c32147378546 0x1ce61ff83ae8c87)) (q (w 0x1cee1f883fd0641 0x196e32d826b0ccd 0x196c13682670cb9 0x196e1ff873684db) (w 0x75a32ec2a30499 0x12a42b142bb8576 0x1cde1fc84468ccf 0x15c22dfc5bf039d))))) (q (q (q (q (w 0xce4285473d89a6 0x131411485148e7f 0x1d0636d83bc898b 0x1d0e1f1828f0aa1) (w 0xa3c3a2c22f0481 0x1cc606887308e8f 0xc523a4c3fd0411 0x15423a5c3690092)) (q (w 0x5bc11f474d87ae 0x1d46166846a8e9f 0xeea3a9c51b0aa1 0xdec21f4755881a) (w 0xc6438786048eaf 0x8bc12d470f89c2 0x1d6e30885928eb3 0x13323aec0050b76))) (q (q (w 0x1d7e233846b03e6 0xa8614d82a103ad 0xc64002875b0bcd 0x1d8625585028eb7) (w 0x11723b1c22f047d 0xa940eb47658a2e 0x16742cd429d853a 0x166e1bd8440854b)) (q (w 0x133c28981ed0a15 0xdec181459d8a16 0xc0a3b4c05f0ecf 0x39c1e0476b80be) (w 0x1dbe117825e8edb 0x19fc3b6c40d0ed9 0x1dce07081088ee3 0x1dca3bac05f029e)))) (q (q (q (w 0xe0421f477780be 0x16542c980048ef3 0x144c19a84ce8b27 0x164084450d8a1a) (w 0x1dee02f83008b2b 0x73a3bec32d0a99 0x564220475d8eba 0x16ee2dd81ce8eff)) (q (w 0x116a3c0c51f04b5 0x179c18c47838a2e 0xa7c14c81d68bcf 0xa7e0f7824c8533) (w 0x9823c2c2690495 0x554323478781be 0x1e2e28d856e8f13 0x16362c7858d0009))) (q (q (w 0xefa2c7c2b70f0d 0x38c084478781ce 0x1e3e05281048f1b 0x42a3c8c0b10215) (w 0xf5c1d7479380aa 0xfbc1904795814a 0x148412f479787f6 0x1e6e0738799877e)) (q (w 0xefa16ac2d508d5 0x5bc0d9479d8a42 0x1e863a982408f3f 0x1e8e057828f0481) (w 0x14f43a147a5845e 0x1ea602f810a8f4f 0x9023d5c05f0f3d 0x9c433447ad8a36)))))) (q (q (q (q (q (w 0x1be037808e8f5f 0x15323d8c14b0875 0xa342a747b38956 0x21403747b58966) (w 0x216147864680df 0x103c3dbc0f10781 0x1eee02f81b48f73 0x11723dec2c10769)) (q (w 0x1f0612187bf8a3e 0x1f0e16f84210781 0xefc3e2c51d08ed 0x1f26269856a8f8f) (w 0x94a3e5c45308f1 0x137c39647cd82ce 0x147423d47cf89ba 0x1f4e0c9847c8fa3))) (q (q (w 0x93a3eac4210db1 0xe4c22847d78192 0x154e25c85528fb3 0x154a3edc53d0ad5) (w 0x10a422745538522 0x12ac2a747dd871e 0x1f8600f83b08fbf 0xc123f1c0c90499)) (q (w 0x1f441df47e586fe 0x1fa61fa85628fcf 0x15723f5c2c108bd 0x108436b47ed8982) (w 0x1fc606483b08fdf 0x123f9c4d30fb5 0x10941e242a5854a 0x1fde29e854c8feb)))) (q (q (q (w 0x189a3fcc05d0609 0xefa3fdc6cd043e 0xb7c23e47fd85be 0xaee15e82ba8fff) (w 0x93a0eac1d50551 0xa7c12742a98306 0xaf61558262853f 0x134c27e48018316)) (q (w 0x1f3614187cc9007 0x11ea402c0230275 0x202616f880788a6 0x93c1d882cd030d) (w 0x20361fa83ae9017 0x61a407c53d0ad9 0x1c92011c02303e2 0x56c03748118b06))) (q (q (w 0x1c2629c870880df 0xd3a3e1c0e10f85 0xf8c3d8434f883a 0x16662cc80048f63) (w 0x122c8c5910009 0x16dc0e740058b2e 0x16de2dc81ce8b2f 0xc620e7c5bd039d)) (q (w 0x179418c45b98bc6 0x178e2f483188b7b 0xc622f2c5eb0631 0x17cc1d443198bda) (w 0x17a62ff84548753 0x11522f5c5fb08a9 0x184c2d644558bfa 0x165e30985968b5b))))) (q (q (q (q (w 0x16422dcc6130b71 0x18542db45918c2a 0x16f630a85bc8b6f 0x16a22f5c6150bd5) (w 0x18442d845a98c22 0x175630885d48b63 0x18222eec6110bb9 0x182c00245ed8c16)) (q (w 0x73e30581ce800b 0x175a2f1c60b0bc5 0x17e42ef45d78bf2 0x17c62fc85f08bbf) (w 0x17922ccc5f90b31 0x17442da45e58bf2 0x171e2e885c68b6b 0x22218ec31d0dcd))) (q (q (w 0x5bc3e04089800e 0x3e407a800a8ba3 0x17e60b784608be7 0x17ee0b78735047d) (w 0x1d722fec42b0641 0x5b42ffc2330462 0xc52304c2450482 0xe6c248860b859a)) (q (w 0xa7c00e81868c23 0x1efc11f4613849e 0x1b9e21385fc8c2b 0x132c3dfc1f70abd) (w 0x204e15b86f48f83 0xc4a40ac0c70015 0x164a40bc39b093e 0xf041d3881985c2)))) (q (q (q (w 0xdd4198481b877a 0x12dc1f282c30102 0x19bc269866c8103 0xdd607c800a8663) (w 0x156a336c17f049d 0xe3c223466f8f82 0xeb419c866e8f83 0x116a40ec3f50ab6)) (q (w 0x1640db481f8582 0x146c3a74821843e 0x145c2a648238fbe 0xdec182482588ba) (w 0x20a61bb8440904f 0x20ae0c781950eb9 0x11e2416c0d90b25 0x20be22984d30326))) (q (q (w 0x20c61b783770631 0x1f2a419c0ad0215 0x102421d48358326 0x179430184be8813) (w 0x20de02682a4897f 0x36441cc23704b9 0x20f6203843a9077 0x94241fc52104b9)) (q (w 0x8e067813b0046 0x20f22d2c0050b49 0xcec043483d87b6 0x210e06f81089083) (w 0xffc422c0cf075d 0x21260c9847a908f 0x10542b8484b88a6 0xbc4187484d856e))))))) (q (q (q (q (q (q (w 0x21461fd871e909f 0x11da429c0a70b31 0x1a5242ac45309a6 0x64412f48578a5e) (w 0x216e158856e90b3 0x972416c0e31059 0x14cc346485d81be 0x2186255845a90bf)) (q (w 0xa4a431c53d0fbd 0x9f42e4c5970b92 0xb5a13ec5550a9a 0x4ec1d9833b004a) (w 0x15042a8433b819e 0x11e2433c28910cb 0x15b2434c4d7031e 0x12f2435c1ff0402))) (q (q (w 0x15aa436c5b90c02 0x165c2e1486f89c2 0x16e42f745c38442 0x96a1c2c3850bdf) (w 0xbb41904871855e 0x21c611a887090e7 0xb1c43ac2a50bb1 0x215a43cc01710ef)) (q (w 0x17c421487b882a 0x21ee43d843a9087 0x21f60ff81fd04c1 0x153243fc1ff04b5) (w 0x220625b83250f06 0x10ea05bc5a5016d 0xdc23d45a5829e 0x2216229845c9107)))) (q (q (q (w 0xd2c443c35108ed 0x220e01a88829113 0x116a445c325058d 0xdac2f3488d88a6) (w 0xcac1978460911f 0x17dc05383e89123 0x224e2f385e30b26 0x1a3a44ac5450add)) (q (w 0x1a4c44bc6950aee 0x226e29b86729133 0x15aa44ec4531105 0x227e208843f0692) (w 0x228625c81db0a9d 0xc0a451c7830a9d 0x1d9445048a586d6 0x1343c648a18972))) (q (q (w 0x22a600a81b2914f 0x22ae0b88053036d 0x294456c0df0209 0x53c1eb889b075e) (w 0xb6420183c4915f 0x181c27048b181aa 0x21ee457887a9167 0x97a457c5450ad9)) (q (w 0x53c43d48b581be 0x15de2bb855e90f7 0x22de2f286030975 0xc4a45cc60f09c1) (w 0x14fc2a848bb86d2 0x21ee43d8686917b 0xc1245fc36b087d 0xa7c40548c180be))))) (q (q (q (q (w 0xc02405c6fd017e 0x114c22f48c3858a 0x231e0c981b2918b 0x23261c583950641) (w 0xebc1d8833705ad 0x233620a843a9197 0x1792467c3e30875 0x10ea203c411080e)) (q (w 0x51408448d18a96 0x235627284fc91a7 0xc4a46bc53f0a99 0xc32033c067073e) (w 0xec200fc313003e 0x35413048d9817e 0x20bc34648db878a 0x1f2c0d784fc91bb))) (q (q (w 0x13a42ce48df88ba 0x130c1fd855a91c3 0x33c14c824c87f7 0x114c26988de8533) (w 0x221e16e888691bf 0x238e16184b708b5 0xba2444c889087d 0x66412f48e58072)) (q (w 0x16fc2dd8599105a 0xd241a2847691cf 0x138a444c88911d3 0xa0c45148eb8c0a) (w 0x104e209843e91db 0x1542477c1e102f1 0xfac19048f18a32 0x103c21d48f387e6)))) (q (q (q (w 0x23de0aa88ce91eb 0x46247cc0d504c5 0x4e404348fb818e 0x24c0f58021067e) (w 0xd7417c4021811e 0xcfe25584fc8273 0xed247ec5810ab5 0xa0c3a648ff87ea)) (q (w 0x2406035800a8e9b 0x240e26a82dd08ed 0x93c482c29f030d 0x24262078436920f) (w 0x62c3e8c7d10da9 0x1b7c15580d504c6 0x1bda485c2df0dae 0x12ac3fb490d8506))) (q (q (w 0x2446207843e921f 0xa92489c1e110d9 0x206c48ac0db01ca 0xd5248bc5e70632) (w 0x136416d834f869e 0x2466229886086ab 0xeb248dc2c10759 0x16c3f2491d859a)) (q (w 0x14561cd85148fcb 0x247e1ec84050875 0x24861d68029075d 0x412491c1550881) (w 0x249e0aa8925815e 0xed2494c39b088d 0x1122066c0cd059e 0x15ca495c4290712)))))) (q (q (q (q (q (w 0x2312496c4e90856 0xb341d8492f82de 0x24ce117885c9263 0xcde1d783370761) (w 0x132a49ac2b71265 0xbdc1e249378672 0x157c123880c85ef 0xb5a49cc3f50a76)) (q (w 0xec249dc4c10986 0x1ce249ec241014a 0xbd4188493f8186 0x25061fb83ae85eb) (w 0xed2226c3f70899 0x25160648943859a 0x28e07b80b90145 0x10a417bc0fb05ed))) (q (q (w 0x252621383d4928f 0xd6e1ac835b0ae5 0x184a4a5c1f70999 0x30c1d7461380fe) (w 0x42c3a58440929b 0x253e166830c8e97 0x2546176838b0922 0xc4a4a9c1ad0949)) (q (w 0xd64187495585de 0x255e07d83c500d6 0x4624acc35b0a21 0xe6c18a495b80fe) (w 0x257e05d893092bb 0x258607c806b022d 0xeb24b1c20709c5 0x15e42ad496587ea)))) (q (q (q (w 0x184c08a496787ea 0x25a62d8819e8c27 0x23824b5c2650499 0x23862bd831b071e) (w 0xbe24b6c6ef04bd 0xc3418a835f007e 0xabc15a872c92df 0x7bc015818492e3)) (q (w 0xa8c323497388ce 0x11ec103819a92eb 0xcac17f497788ee 0x25e625883730a9a) (w 0xc8214ec29d0ac1 0x9724bdc3890726 0x524492497d8dde 0x17fe2ff824092ff))) (q (q (w 0x10fa4c0c28d0aa1 0x1c7a4c1c37d02a2 0x21640bd471f87e6 0x16ec2cc85a901e6) (w 0x7842aa49858b7e 0xefa4c3c28d047e 0x2626079825f0072 0x19b24c5c34505d5)) (q (w 0x1fac1d9466d81a2 0x1c6638c83bc8fd7 0x1c1a4c6c0590215 0xcb417f498f87ea) (w 0x14f4206856a9323 0x26560a9810a9327 0x119a4cbc14f11e9 0x39c4b64335866a))))) (q (q (q (q (w 0x199e14186669333 0x11424cdc0a50f79 0x103421d435986b2 0x267e19383e8933b) (w 0x227c1a285190ea9 0x5841d0844e913f 0x268e13887d69343 0x24e218ec3ef0639)) (q (w 0x226438649398afe 0x20762bc881c8e1b 0xd52450c1d91141 0xc9c4404355883a) (w 0xd561b683549103 0x1d72429c0ad10a5 0x7fc13c80971106 0x97c0d88243047e))) (q (q (w 0x26960c9822f0eb2 0x26940d881db047d 0x90a4d2c193045e 0x6cc11789a5001e) (w 0x26960b784530326 0xb1e2f385d5058d 0x6ca4d3c1770485 0x18724d4c195009a)) (q (w 0x14a434349ab844a 0x26be0c98808935b 0x26c64d7852b0ce5 0x1a3424789ad0d16) (w 0x197c24d8685090e 0x64c4b64487893a 0x197c293868d091f 0x39c49c8689081e)))) (q (q (q (w 0x19cc31685290d0e 0x1a324d6c4870a56 0x1c9429386850dbe 0x103c07389ad04de) (w 0x24e429486890d0e 0x15f4243852b0ce6 0xe7422849398c5a 0x9c6138853a935b)) (q (w 0x121e2be84871272 0xb7c1d380db077d 0x1e063c084789273 0xb5a0ffc20103fe) (w 0x11da232c02b08ca 0x26d622989b385be 0x41a4dbc7bd05fd 0x36c1de49b981ce))) (q (q (w 0xb0c256845a9377 0x8dc12f49bd8a3a 0x7640be49bf81da 0x32448287d682fb) (w 0x27060ab8440920b 0x1ab24e1c3e306fa 0x15524e2c415081e 0x14741de49c787c6)) (q (w 0x1d0615b87409393 0x1f7a4e5c0f10842 0x18623b2c4ab0eca 0x112a4e6c14b02a2) (w 0x81c280435986b2 0x77425f49cf83fa 0xea24e8c4fb0a02 0xfc1e243a9879a)))))))) (q (q (q (q (q (q (q (w 0x12bc39643cd8076 0x274e22f845d065a 0x27562a184170ad5 0x275e07084210e31) (w 0x276607084190779 0x10ea2f0c5e105d5 0x1cb24edc43f064e 0xb0c22d49dd86d6)) (q (w 0x5d43e749df8e5a 0x16642d9819c93c3 0x27962f185f693c7 0x79c287499f933e) (w 0x16342cf49e783e6 0x16c40cd49e980c6 0x149c363419b8b76 0xb6c17f49eb8a4a))) (q (q (w 0x147c23c49ed86d6 0x5bc12149ef84be 0x7e40fb813a93e3 0x16e42fa83e683f3) (w 0x15ac1a384fa8beb 0x8f423049f389b2 0x107416d83ba93eb 0x27e6132824a93ef)) (q (w 0x27ee20584050bcd 0x27f616780c70769 0x972372c53d0dc9 0xef24ffc22f01ce) (w 0x6da500c42101c2 0x17c4dc4a0382de 0x179c2ee82ea940b 0x8bc0c9825a940f)))) (q (q (q (w 0x45c04f81189413 0x28360c981b49417 0xe0a507c14d0211 0x12cc3964a118bde) (w 0x28560c9876e9427 0x285e0c982b704c1 0x215250cc0a910f1 0x1640da4a1b85b2)) (q (w 0x178615285e0943b 0x287e12f85210f0d 0x2a510c0ed0779 0x1f5a014c0290142) (w 0x99c48240a184ce 0x288e3c5825a920b 0x2896073883f0f0d 0x1172513c3f51241))) (q (q (w 0x20aa514c1df03c6 0x1f42515c2310466 0x3cc3f347d185be 0x16a42dd47e785ce) (w 0x3c436f45a982f2 0x35415e86da945b 0x28be02f81b6857b 0x183a47cc2ab11f1)) (q (w 0x5bc4424a318b82 0x28d629e854e9467 0xb7c26980e70f8d 0x25dc2cc85b2946f) (w 0x28ee16f88549473 0x28f636a851d1365 0x164c0b882c508bd 0x12bc256872c947f))))) (q (q (q (q (w 0x290e05488e69483 0xf6421b4a458162 0x292606c8104948f 0x116a485c40d1215) (w 0x1d6a477c45f11de 0x8c411f4a4b8152 0x21c643885c2949b 0x293e20884dd0ad5)) (q (w 0xeea528c8a10eb9 0x294e16f83a5082e 0xe1a2cbc5970c01 0xb9c40343878bde) (w 0xcac22045ef832a 0x1122300c371060a 0x80c0da4a55873a 0x16ec0c8859294af))) (q (q (w 0x14fc1e3854c94b3 0x1504143854e94b7 0x297e26d85ba94bb 0x13ea530c1db0e59) (w 0x13ea531c50103ba 0x299e1938a65865e 0x39c0198031143d 0x29a62db85ae943f)) (q (w 0x12c42a6832709f5 0x29a6534819c94d7 0x1f24536c51708f1 0x82c2804a6f89a6) (w 0x16342d180b494e3 0x168e0cc87e6816b 0x1f9e101820b08f1 0x140a0dfc167037d)))) (q (q (q (w 0xdec21b4a7383c6 0x134072810694eb 0xcc01c81b494ef 0x3840824a7985d6) (w 0x29f607982a494f7 0x245415282e7077d 0xf2e1e5852294ff 0xeea540c34d0fb5)) (q (w 0x7f40cf498b9316 0x6ca541c1b3036e 0x15042a74a858072 0x6cc0be81b4950f) (w 0xa5c0e785cc82fb 0x173611a85be839f 0xc82238c4710a45 0x99c32e4a89884e))) (q (q (w 0x14c433940c18182 0x19ca545c6950cbb 0x30634986470182 0x2a36172818f0e59) (w 0x1cf24b4c9690b75 0x18b2400ca6f1002 0x3c45440c18182 0x3c00a81b69153)) (q (w 0x2a462d78a82951f 0x2a4e1a2834d09f5 0x6da42dc54510b5 0x78c25e4a9583ba) (w 0x12f60b785d1048a 0x5bc11781690dc5 0x30606086688dc7 0x2a5e2a282790add)))))) (q (q (q (q (q (w 0x8640da820709fd 0x11562f2845489ff 0x2a6610e82190b75 0x2a6e260849108d9) (w 0x67a526c2871499 0xb6c16f83190b6a 0x2a7e28d854c953b 0x6ca550c0331509)) (q (w 0x2a841df8035005e 0x2a8e2c086889543 0x15e634a85790d11 0x2a960b4828b0489) (w 0xefa553c2330549 0x3ac04e4aa981da 0x175c2d5409d8236 0x20e607688388237))) (q (q (w 0x140a264c4c90309 0x2aae27d84e50432 0x1f3641287cd0aa9 0x132a556c2ad0e59) (w 0x15dc2b0834103f2 0x1f320fcc2a30276 0x8bc4c443418956 0x1fc24f895c8aef)) (q (w 0x262644189768f9b 0x2abe2a8851b047d 0xefa558c07f102d 0x13442b94ab385c2) (w 0x2ace0798ab2956b 0x1cca55bc49f0a29 0x8a40eb40f981f2 0x3844bf47338446)))) (q (q (q (w 0x3840a481049573 0x2af60ae86469577 0x27e255fc5350d19 0x114c4bb49f98302) (w 0x38431649778b5e 0x2b0e29f83ce9583 0x672562c4d70a01 0x26fc41c8ac78406)) (q (w 0x2b2600682a49073 0xc12565c4db0ad9 0x78411f4acd864e 0x2b462c08692959f) (w 0x179a569c4db09f9 0xc9c17f4ad58b62 0x2b660a588cc95af 0x82c56dc1e30b91))) (q (q (w 0x2b7e073810495bb 0x14421d0c3a108a1 0x16043854ae189da 0x2ac424f871a95c7) (w 0x160c29d471b80fe 0x1e0c3d94ab1893a 0x2b4e4358ad295cb 0x11e2573c51b0ad9)) (q (w 0x2bae26b8ae9832e 0x1c42509c4b11425 0x273c4f147118afe 0x140c1a484fc95db) (w 0xfb41fc832095df 0xc541ab82f887f3 0x134423f4af18622 0x2bd61b0830e95e7))))) (q (q (q (q (w 0x10da2cbc5970975 0xe64228498b9316 0x9ce1398ab095ef 0x1d6a558c1750e59) (w 0x1d7257cc2e705ca 0xb645794afb8332 0x2bf61be830295e7 0x17e2371c16d0dc5)) (q (w 0x20022b1c5630952 0x1fe2400c3bd01aa 0x125433d47f986fa 0x275457c4aff8cea) (w 0x164c54c4b018eaa 0x260e4c1861c9607 0x26322cac1590b29 0x2a94304498d82b2))) (q (q (w 0x91433385d0960b 0x2c1e1b788928ccf 0x19a223fc4e708fd 0x13242354487890e) (w 0x60c23544c988ce 0x1644ca42d185a2 0xbbe177847e89cf 0x142a23fc4c30641)) (q (w 0x62c5794b0989da 0x2c2e240846895e7 0x422586c6e3047d 0x9fc1534b0f809a) (w 0x2c4e0b4823e9623 0x210258ac0510369 0x9ac07c4025804a 0x9ae24482ee81f3)))) (q (q (q (w 0x272177c3a513b1 0x65c0ff409d874e 0xe001883883ff 0x932170c2e11539) (w 0x132a151c2a3019e 0xb5c2af81f70e4a 0xce429d84631242 0x15fc1fa855b075a)) (q (w 0xb0416c830c83ef 0x12261558a0888c7 0x13f2265c96f0a15 0x28c4272472583c6) (w 0x21060b682429073 0x71a4b7c5250d41 0xa6c15087330342 0x2bcc2b841a192d6))) (q (q (w 0x1cce20687551446 0x157a4b5c9731615 0xbf421f49738542 0x199e0b7866693b3) (w 0x1742511c2330485 0xc40cf4a318952 0x2a7605e8738833f 0x156a58bc0270769)) (q (w 0xe943aa47bf8f7e 0x1541b582fd122e 0x2c6e44f843e9633 0x10dc4c583a51061) (w 0x2a0e0b68a829317 0x75a58ec4830ea1 0x150c1e742118422 0x16fa58fc417074a))))))) (q (q (q (q (q (q (w 0x1cd2145c2850516 0x1cd60bb89a7058a 0x206c1d289bd0bcd 0x53c3ab49bd877a) (w 0x2c8e009845e9643 0x29a2592c2310481 0x80c50f81df04f2 0x27fc12f89b90e8a)) (q (w 0x29a6073822f0e52 0x1db44b68af30e31 0x1cca579c40d01ce 0xf02399c40d0db6) (w 0x2c9e079825f0072 0x19ca532ca6513a1 0x5bc30a4b298a6a 0x2cae052880c8c2b))) (q (q (w 0x22ca169c2d30641 0xf0438c881b069a 0x2a462c88a909167 0x209a596c5d30591) (w 0xc02597c05f0f7a 0x3945874b31864a 0xd341d28384961f 0xf042ca83bd0e32)) (q (w 0x82c36d4b33881a 0x2cd64598719077a 0x19a259bc191016d 0x261259ccb291026) (w 0x191a4c2c16f02d2 0x1a5259dc0a50e72 0x8bc4c24b3d8a62 0x2cfe2968694930b)))) (q (q (q (w 0xcc5834b399672 0x265c084843f13b6 0x53c20786dd05de 0xa04153499781c2) (w 0x2c1e1d283bc854f 0x140c28084b514bd 0x12d62f38a9906e6 0x297e2c980ef1035)) (q (w 0x288254cc015047d 0x20f44474a21874e 0x1a52447c9db087e 0x272c34a4b418842) (w 0x3ce07988589687 0xc7442cc3990641 0x17ea5a2c45106b2 0x2cac3334b478506))) (q (q (w 0xfd43938b449657 0x266c2fd4b458b02 0x170445c499b8cce 0x2ac05985989173) (w 0xb5e16b89649693 0x269a5a4cb490515 0x8cc43c49a78166 0xfbc1d64b4b848a)) (q (w 0x2ae459d8104969b 0x244a59dc0f1029e 0x10e422d845f07c2 0xb0416683690d16) (w 0x191c18883130296 0x1a1449f807f093e 0xb9416f8473074a 0x25b41e083bd05b2))))) (q (q (q (q (w 0x3c420784f30a92 0x10e4247865e8873 0x103c0788b3b0c5a 0x256421644398d1a) (w 0x10b62b983ef0ab2 0x14b421cc4390cb9 0x1304240896a9227 0x25ae078848e92b3)) (q (w 0x2b7a59dc51d0775 0x14743f54b4f82aa 0x2d460b388848fd7 0x18b25a9c4d11069) (w 0x10b438383af0f1e 0x88c27580f1076e 0x10b6150896b0cbe 0x10c421682ab12f9))) (q (q (w 0x196c323814b081e 0x10b6347866901e2 0x10b4275c52d0d19 0x294082871c885b) (w 0x22140b382510496 0x157425480f112d6 0x13ac33487ed0d16 0x52c207868f085a)) (q (w 0x10b6334865b0c8e 0xafe0e881d3057d 0x1ff23f6c1fd0b85 0x25ae0c9825f0a42) (w 0x19843578a330d61 0xb042fc466b8cd6 0x266c141855e8bf3 0x266e1fa8b2a8d5f)))) (q (q (q (w 0x29ea3a0c0f10e81 0x51c3c74a33814a 0x1e3e1fa8727101a 0x241447f802b0fad) (w 0x1b523ebc0c904ce 0x11fc2ad48ff874a 0x1a5223fc3f5063a 0x24a43e682cb0dce)) (q (w 0xfec54447cd87ea 0x11fc49487cd0c7e 0xe6422343fb87ea 0xfd418e8321085e) (w 0x2a18ec565076e 0xebc05d810d0e36 0xeba086c9fd0312 0xc82217c3f51466))) (q (q (w 0x10bc316447f90a2 0x127c0a384c5021a 0xfd418e839b0e4e 0xfd449082d6863b) (w 0x10be55f867285af 0x1d7216bc31b05ad 0x26fc2d18aeb046a 0x114c442817104be)) (q (w 0x5ac32e80e70326 0x64c3cd471b910a 0x1c1c49f82a68ebb 0xa9e1fa87231292) (w 0x1f360c982df0f35 0x5741ad87071621 0xd662158359088e 0x24e448183a50eb5)))))) (q (q (q (q (q (w 0x2941d9435b8ffa 0x29455d475b8e8a 0x252632d8647101a 0x28943e382ab1569) (w 0xe242234a3381ce 0x2ad604f80d29513 0x157a1c9c393088d 0x28a44364b1187ea)) (q (w 0x24bc3a788850586 0xf02436c45302de 0x28ce0738a330806 0x197c34589a50cb9) (w 0x221c27149a589d6 0x26d436a8605031e 0x5c43c85911012 0x1d3c12285210132))) (q (q (w 0xcb4254855d0506 0x5bc2f7892f110a 0x10b204cc4530aca 0x1a2432e8b2b89e6) (w 0x137443649a5934a 0x1b544da8521074a 0x1a542a4868516ab 0x13cc1db89c50cbe)) (q (w 0x2ac0598a5e938b 0x2d6659c868c96af 0x21b24e2c9c50472 0xb1420b8319154e) (w 0x24bc2f78b55065a 0x2ce41a186b10cd6 0x1a6435787970d72 0x13cc2a489c50cc2)))) (q (q (q (w 0x19ae3458239134a 0x272436c9a51685 0x297c40d80970136 0x52c482888f001a) (w 0x152407f80c10ce6 0x52c3bb409b881a 0x26c32d86470c5a 0x1a54436865f0cd2)) (q (w 0x1a2434289a50cd6 0x2761f084408137 0x2b448a40c186e2 0x21e41eb85628cd7) (w 0x13aa2b1c9db0876 0x2d1a04cc4f30132 0x2a8404b856310f2 0x199c05287eb077a))) (q (q (w 0x5bc4ed843b07ae 0x19a404c86948ac7 0x8e459540998cbe 0x2643bbc6950cba) (w 0x191c49f862c8133 0x158c3f5c14b029e 0x26322b1c40d05f6 0x27f4482466b8cd6)) (q (w 0x18b40708b3290db 0x10fc21d83d710da 0x103417d84f313b6 0x158c33489cb0ce6) (w 0x26c04c87eb0cbe 0x2ac204cc6890d16 0x26e22988851112 0x115c27985490e19))))) (q (q (q (q (w 0x21b61eb88f48ac7 0x256421c488f8ac6 0x196221cc4c10aba 0x158c1ff84390296) (w 0x10e63bb8669111e 0x3cc51082af1619 0x2254371455d845e 0x28842ae823f01e6)) (q (w 0x52c323455d845e 0x10ea3bbc3ff0ac7 0xf5c1ff888f8ac6 0x10e4206870b112b) (w 0x1a2a04cc6890132 0x19a425482830c2a 0x67c0d844398cbe 0x5ac10e8885036e))) (q (q (w 0x67e3a0885b0b82 0xed221cc4390ab5 0x2b444946158192 0x1c2e07388a7020a) (w 0xf6c1b786150c5a 0x18b2453c43b087e 0x103c45387890c2a 0xc8c19c85310ce6)) (q (w 0x152434a855b0cde 0x67a191c68f0cb6 0x20f421f88310b6a 0x12a40a5840d03f6) (w 0xc8c34589730d1e 0x10e42ad89750cbe 0x103c447419f8132 0x67c0fdc3d707fe)))) (q (q (q (w 0x7ee0fd855e833f 0x55e31481570c2d 0xc8e20688950abd 0x1a3a0cfc19f03f5) (w 0x2cc15241fb8132 0x2884117874501e6 0x14c441886730873 0x10ec1ed843f0506)) (q (w 0x10e621c88308c2b 0x2d230ac6150cd1 0x28843a280e7151e 0xe9433983bd0aee) (w 0xa0c2a4899f0a62 0x6bc4cc80b48aef 0x1d1411f80f302da 0xa0c2bb8a21045e))) (q (q (w 0x185429886730cd2 0x10fc1b789db0876 0x18b4385865c835f 0x25d434283db128a) (w 0x276c21d8549035e 0x1a5421f836f0eae 0x15de4ba8668835f 0x197c0fd840f035d)) (q (w 0x16fa0d7c86d033e 0x145c2a38a090fce 0x10e41d283cf1316 0x494094843706f6) (w 0xa942cc81690e8a 0x5b451085910bb6 0x49611780f3047e 0x80427284890ae5))))))))) (q (q (q (q (q (q (q (q (w 0x183427d850309a2 0x1664201840b086a 0x3cc3a280ab024a 0x496117823f02da) (w 0x103c0a78a210169 0x8fc079816d024a 0x12a4141822f0e8a 0x15da092c65d0ab6)) (q (w 0x1ddc34a81250296 0x49632f81fb035e 0x158c092886d0abd 0x496092855f07fe) (w 0xc3c00582f10641 0x257c42889fd169a 0x6be34282cd00f6 0x7ee3e485191001))) (q (q (w 0x19cc59c82770d1a 0x9de29c82390aba 0x15dc53d80ad132d 0x18740d7862d04ee) (w 0x10fc3bc83d706d2 0x10342a487570876 0x197c34787eb0506 0x67e04c819f024a)) (q (w 0x9de3e485190da9 0x496092819f0645 0x67e05580b31309 0x1a22191c19313dd) (w 0xee438c4125824a 0xf3e26988551002 0x245a21cc4d313ad 0x272244cb191066)))) (q (q (q (w 0x33c0fc454786ee 0x2d5c25e41f987fe 0x227c2f286030bce 0x20f420689db087e) (w 0x206c0758a5e8ab7 0x19cc482800d0abb 0x197c2ad86690e82 0x276c21f889f0bce)) (q (w 0x2264345883d081a 0x10c4092854909e6 0x156e059888a801b 0x19a22b9c4bd0bf6) (w 0x342b986158e0e 0x180c21d83d70cbe 0x227c2f385d50bca 0x10344ed883d087e))) (q (q (w 0x1a2c2a484f31132 0x21ba006c431024a 0x78c51488850a2e 0x12f414a81c902d6) (w 0x18340068a97025e 0x227c2f285cf0c06 0x20f44ed843b087e 0x15242798899081a)) (q (w 0x10c4092868b0cbe 0x24fc323400d8296 0xfa2006c00d052b 0x12f644883e993ca) (w 0xc64599866b0709 0x276c21f889f0912 0x12262068155107a 0x10fc44f82ef07d1))))) (q (q (q (q (w 0x122420689db0876 0x152444c800d0c5a 0x10c4092865f09e6 0x15dc01186688ae7) (w 0x15ca011c64707fe 0x36006862d029e 0x5bc2fd855b0489 0x4bc51885608ab7)) (q (w 0x18541eb855b0506 0x1d5c1b785e70baa 0xf5c1ed868b0d1e 0x197c4ed843b087e) (w 0x4a4122455b801a 0x2d2c2fd45738256 0x156a2bbc16f0e9e 0x156e14a840f0296))) (q (q (w 0x185e44c84890c71 0x1cb2335c0531229 0x288453e470b843a 0x1ddc3778b268eef) (w 0x10da3bbca21054a 0x224a3bcc37707c2 0x24540828109009a 0x200602988328fd7)) (q (w 0xdbc41887eb8fd6 0x55421d843f07b6 0x152430b87790c5a 0x14e02987909067) (w 0x41408480a7106d 0x151c18c8801122a 0x152444c862d02aa 0x10342058405106f)))) (q (q (q (w 0x1c12419c83310db 0x22aa437c4d505ca 0x24bc442888b09f2 0x8c59c816f0d1a) (w 0x174c0a3837b03f2 0xfa42dc843b086e 0x14e42c5868f0a92 0x197c00688330c8e)) (q (w 0x156c3168431024a 0x51c0fc8b3889f3 0xdbc437843f0d1a 0x18b417784f883f3) (w 0x197c419864703f2 0x10c409285390b16 0x13e6006855b0d1e 0x51c25e816f0045))) (q (q (w 0xc5c1bb89db086e 0x162c32381f909f2 0x20cc29c85490d1e 0x10c4092865f0ab6) (w 0x36207868b001a 0xa2c2c98a991609 0x63c01a8521074e 0x8e3e886d50dbe)) (q (w 0x7e626089590ac1 0x8c18bc91d0d09 0x3433481f90d1a 0x15242798899081a) (w 0x98a0fcc431024a 0x19cc15580d504ce 0x62c0c986db0782 0x10343e886d505be)))))) (q (q (q (q (q (w 0x96438c44bd9132 0xad402b84e10366 0x2ca420687330eee 0x1a342408b0b02ce) (w 0x7e44a28685097a 0x179c18c85e50c0a 0x130432f883d0b7a 0x10ec1eb8b1b001a)) (q (w 0x15242798899081a 0x1a120fcc431024a 0x89414e44f99262 0x187434684810a1e) (w 0x134427c837d0daa 0x267c06183a513aa 0x3426081f90c8e 0xda421d83d71636))) (q (q (w 0x13cc44c840d087e 0x7e621881250a92 0x18b424482ef133d 0x2c6c21d843f03f2) (w 0x15242798899081a 0x7e632f8431024a 0x8962b5820b09c1 0x187214ec5190db6)) (q (w 0x78c09841af835e 0x8740418803151e 0x3ac0a18b010b7e 0x1c640c785190a8a) (w 0x134c537873d0f92 0xf6c21f836f0bca 0xdc50340838876 0x6ba075c3bb077a)))) (q (q (q (w 0xda434787570702 0x4c621d843f07ae 0x1d9c17f80570591 0x72425f414386f6) (w 0x50c16f8aab09ca 0x16e42de85d30c0a 0x4c2244c37b13a2 0xf6c41b4131881e)) (q (w 0x1fac18c44bf8876 0x6c412c862a89f3 0x18dc58e81670a6a 0x29e41e084f90c5e) (w 0x146436d856b09ee 0x20c2de80eb0bb6 0xf6c1bd836f097e 0x152421d843f0c2e))) (q (q (w 0x20e098886d0262 0xe941de81af1581 0x1d5c1b78381133e 0xda41eb85491132) (w 0x3ac2b2858a81d7 0x20c29c843b087e 0x494006865f03f2 0x276a041c40f0862)) (q (w 0x30c1da40eb881e 0x20e07580828263 0x2aac02b881b0c0d 0x1224160832f104e) (w 0xb6c1d283b90766 0x10dc1eb89b705be 0x183414e41af86f6 0x12f44db82db0bca))))) (q (q (q (q (w 0xf8412086690192 0x10dc1eb812b0252 0x7e61d285211132 0xa7425e80230cd1) (w 0xdac2f285e70c1a 0x22641d281f906e2 0x19cc133810e8047 0xc6433487770192)) (q (w 0xf842b9804900ae 0x51c21b830507b6 0x19cc12c8732821f 0x43c17e81b30a6a) (w 0x2c2c23381670582 0xef434680d50902 0x8c4fb83bb0daa 0x22ca011c68f1132))) (q (q (w 0x26dc02b82df0772 0x14642b5820b060a 0x43e1d982c10db6 0x183414e813d0dbd) (w 0x27b408783710bca 0xe9436d83b30582 0x1a343a08b28821f 0xffc061810f0daa)) (q (w 0x1a3c26080230c8e 0x10c409285491132 0x8e32f8083001a 0xe9c02b805110e9) (w 0xb6c1dd87670286 0x10dc3bc83db0912 0x3c4545405186f6 0x191c06181af077a)))) (q (q (q (w 0x162c2a4856500a2 0x49429c802309e6 0x197c00684570862 0x246c1804023881e) (w 0x2bcc594405185be 0x1a3c028868d0902 0xffc31685491132 0xb7c0678b5880a3)) (q (w 0xffc0288769165e 0x197c316805f0f12 0x3421881250046 0xe3419040238106) (w 0xffc0984051872e 0x1a14166814b0c8e 0x360118083001a 0x20c006814f0c59))) (q (q (w 0x14744c483c0801b 0x20c2011c6d505be 0x20e21f843b07b6 0x1a52087c2b90ae1) (w 0x244c34a4131885a 0x225a098c4f30262 0x4c63a0813109e6 0x62c15e41439516)) (q (w 0x1a343e886d50dbe 0x6b438a86730a6a 0x6be098800d0286 0x1c1422f83a513c1) (w 0xb6416084530776 0x14d418983150d1a 0x1a14339807f093e 0x10fc1b489db0d16))))))) (q (q (q (q (q (q (w 0x3240d041f990b6 0x19cc334807f093e 0x7e40d6826d0d0a 0x50c0d78131001a) (w 0x258450588148287 0x1a14339807f12b6 0x50c0a381ad0e2a 0x4c60068131035e)) (q (w 0x50e09887570d1d 0x2904383809b0cd1 0xacc15683a5140e 0x25f41de83c10072) (w 0xf5c4ed80f112da 0x1a3c21f836f0876 0x26e0a181310d16 0xb0411381bf08bd))) (q (q (w 0x3e41d686950576 0x2c1e78453034a 0x45429a80bb0d1a 0x27f41c085f30c3a) (w 0x1a14339868f00fe 0x50c0d687150d16 0x10fc21d83d70136 0x26f204dc131001a)) (q (w 0x52c14a40f985b6 0x1d04386409b8136 0x10ec1eb87570a92 0x4c60a5809b08ae) (w 0x1d0432383ff0e19 0x26c22b84f30a92 0x299421b41318262 0x183c272868f06f6)))) (q (q (q (w 0xb7c16d819d0b6a 0x97401c8203074a 0x25b41de86ef0782 0x6b42a4874101e2) (w 0x26c006813108ae 0x16d4011842e8263 0x276c1b583db0632 0x52c0d6843f0876)) (q (w 0x1a3a0a1c131001a 0xb7c217419d835e 0xf5c32380c3136e 0x50c0ce837b086e) (w 0x126418a41318262 0x10ec1eb83168287 0x50a04dc1310136 0x26a098c2cd00fe))) (q (q (w 0x23aa04dc2950296 0x26d440485bd040e 0xbfc00982c88287 0x103c04d419d8606) (w 0x6742ea89fa8137 0x16441d38aa88343 0xc0c00980610b42 0x18616f85a305fe)) (q (w 0xa920d7c2df1465 0xf020dfc0b10152 0x3044fd843f05fa 0xd141ed88928183) (w 0x10fc21d89db0782 0x27ec1bc809c83f3 0x1684060806303f2 0x3c05385930b22))))) (q (q (q (q (w 0x26e04d862c813b 0xbbc36e82e5133d 0x10fc21d89db1572 0x1a34334809b0a92) (w 0xe9c05b40c19672 0xf040078033013a 0x2760848105077a 0x7e63c881771645)) (q (w 0x272060c40f0181 0x6b4060823901c2 0x103c04d8549001a 0x440098460801b) (w 0x26c0a7800c8027 0xc441ab847e801b 0xb3403f8131169a 0x197c4cd868a8137))) (q (q (w 0x3455180990cd2 0x3455181248133 0x30616f877a813b 0x2741fa8ae30131) (w 0x144c0a989aa844f 0x2941b484d10f52 0xb7c02f8303136a 0x197c3428647101a)) (q (w 0x14e4252862d0d16 0xfd42c089730cb6 0x2b8c04e8227131e 0x89e346809d07ea) (w 0x130416684910995 0xa56070878e84db 0x9b404c898f0c5a 0x2742c082270736)))) (q (q (q (w 0x108413b4099876e 0x1a640928579013b 0x3435886b3001a 0x1abc33441258132) (w 0x197c09283f50d16 0xc6456484c8844f 0xc941aa847d032a 0x30449c876b0582)) (q (w 0x9b626989d505be 0x131c1ac82a70641 0xfd44b387230f7e 0x1a545a08276853b) (w 0x9b454542a7853a 0x1a14153862d0f9a 0x129c113868d0d1e 0x197c09285390132))) (q (q (w 0x1a3c04e8684844f 0x3411385790d1a 0x26bc54542278132 0x1f0c34a426d9476) (w 0x1f3415dc6730a62 0x9b434582a70c5a 0x197c346868f0d0a 0xeca136c1250132)) (q (w 0x304160846b0492 0xaac13182670c5a 0x1a2c28b818b0ada 0x28ec4d9847d01aa) (w 0xb7c3e986730f8e 0x1a34347868509a6 0x89c13685790cbe 0x14e404c84a7001a)))))) (q (q (q (q (q (w 0x1a22092c12507ea 0x10e42bc4227801a 0xa9e4c7866884db 0x29434586670c5a) (w 0x19a2155c3f5101a 0x1f5c45782790aee 0x1f2c4ea8673151a 0x12b42f78855105e)) (q (w 0x1a2c26988df095e 0x1a3c15585790c5a 0x89c32f82fb001a 0x1c6a155c099024a) (w 0xaf634789670952 0xcc6338833113ad 0x10e432d8abb0cb1 0x197c33382bd0662))) (q (q (w 0x1a3c40680a507ea 0x1a2c04c82270556 0xaf4136868e857b 0x2661558099001a) (w 0xaae18a803f0619 0x247214ec29d0c59 0x2a2419042bd87ea 0x89c15e80988663)) (q (w 0x274a04cc68d024a 0xb9c101819b02ea 0x1f2c4ea873d10b6 0x134c210881310aa) (w 0xc741fd412588a6 0x263c0068aa305ae 0x263c262810c857b 0x2d1415e849f0736)))) (q (q (q (w 0x18b40068aa307ea 0x492086c2270132 0x1a2c34781ad10de 0x26440e86150d2a) (w 0x18b4086822707ea 0x1b7c2b48694821b 0xb7c0738a251466 0x2a8c34289b50576)) (q (w 0x496345810d001a 0x4940068aa30529 0x1972092c10d044e 0xfd439182830eb6) (w 0x19a214ac00d0d12 0x19bc19c82951292 0x3434483f512ce 0xa5421c8694852b))) (q (q (w 0x494347826d0d1e 0x1ff2086c00d021a 0x7644014125907e 0xa5602a88c284db) (w 0xaee07282e70781 0x28e215ec3a71375 0x295216bc2df1272 0xfd4571431d82be)) (q (w 0x89c14e869486ab 0xa76086800d0af2 0xd663e3825908f9 0xa721bcc09d0d65) (w 0x2d040fd4397856e 0xd542b2868f0ce6 0x6b41cb8717021a 0x26604c8227053a))))) (q (q (q (q (w 0xd5434784210e79 0xa741138099021a 0xb7c51986948133 0x14c448e86730d0a) (w 0xfd400685790d2a 0x360868099044e 0x28943e385690781 0x274347409981ce)) (q (w 0x3418b822706aa 0x36086822707ea 0x524084409d8d1a 0xf0214ec0e1021b) (w 0x2ce404e40f981f2 0xc5e113898f013b 0x191a113c80d044d 0xa7432343559576))) (q (q (w 0xee602f829c872f 0xf3e42987930b31 0xd5218bc3170c59 0x89c052809d019e) (w 0x25c05a409d862e 0xc5e0a487a8844f 0x1a3434282770d1d 0x103413b4355881a)) (q (w 0xfee04e869087b7 0x412216c155087d 0x3441544439829e 0x5040a281048553) (w 0x117e0c68a58828b 0x164c2f383dd0169 0x1afc308869e88ff 0xd1c59d44818d6e)))) (q (q (q (w 0x65c3e5448991d2 0x129e14585fe894b 0x1ba225ec09d0d0d 0xfb440683d50502) (w 0xfb61f6844b0abe 0xc6406b80dd0549 0x13160a6861c897f 0x17c3cf81fd036d)) (q (w 0xae456544c782de 0x132e02c8a0e8993 0x412272c42507d9 0x1e6a27bc109001e) (w 0x2c4a0ccc19905ce 0xcc23d44f9851a 0x156e44e81090062 0x15442b4c53f1425))) (q (q (w 0x15a22b9c3e310ce 0x17742dd45698a82 0xf1c1dd457985d2 0xcac56b458b874a) (w 0xed41eb85548b43 0x1cb222cc2c108b2 0xfcc3ec45b58696 0x17be15b86e48bbb)) (q (w 0x134c37288f90f8d 0x185e0a7843e8c1b 0x11da32dc2af115d 0x235a333c47911ca) (w 0xfdc1da467187b2 0x1b6e15b8a088d5f 0x2112374c4030db1 0xadc12e470d87ee)))))))) (q (q (q (q (q (q (q (w 0xf5c3a94717845e 0x1c8e20a8b208e37 0xd6a399c4950ebd 0xb1416180e70332) (w 0x666255845308b6 0xd6e14780af0f41 0xa241488ad30e59 0x41a22dc3e507ba)) (q (w 0x296c1dd474181c2 0x101421b475b874a 0xefe28c83be8ecf 0x153a19ac3350ebd) (w 0x1dde2e08a130522 0x1f7a3bcc0c70761 0x14f43fb89f308b6 0x2a42c8445b8956))) (q (q (w 0x1e3e3e686828b23 0x119619b84650761 0x1cb23c9c7530e9d 0xa2414883dd07ca) (w 0x15402782d68f7f 0x1f0e1ef844085af 0xa3c12247cb86e2 0xac58b47d3815e)) (q (w 0x1f5e1478aae8057 0x231a3ecc0a913c5 0xfcc57b47eb80be 0x1e36027878c902b) (w 0x42440dc1410781 0x155240eca1f0072 0x92419c2910966 0x11fc45e402583e2)))) (q (q (q (w 0xc9416448378bce 0x1de61678778907f 0x1aba42ac3f1075d 0xfdc22446af8186) (w 0x21d605f83ae90db 0x222e0ed81d90489 0x1002447c1f70d25 0x253a18dc31b063e)) (q (w 0x190c1d74893892a 0x1cca321c3d707c6 0xc82399c71f059a 0x2bd4037489587e6) (w 0x1f22037c075071a 0x1c06940758a86 0x10941c788588f93 0x2252228c44b08a2))) (q (q (w 0x11441f584510fba 0x1f765a9859c88a3 0x1ddc50983e70a99 0x178c2fb82b90562) (w 0x22121f3c53d0632 0x12be257880303b2 0x28722f1c23508bd 0x2a4c50345f7843e)) (q (w 0x216610e85028eef 0x37c15b84150dd9 0x22660278592912f 0x16bc563489d80aa) (w 0x24222d7c25f04ba 0xadc407489f86d2 0x22ce2ea819c914f 0x11da30bc4150c2d))))) (q (q (q (q (w 0x8942b748bd85b2 0x15ac1a682fe844b 0x1f6a208c41106d6 0x1bdc13c854d15ba) (w 0x21a461c53d0dae 0x31c3f041f583ea 0x11860ef8460818f 0x16923f0c1551185)) (q (w 0x1f8421d45a5882a 0x1f22463c3e30fc3 0xa41ea47c98012 0x22642f34029875a) (w 0x235e0af84489133 0x164246fc36b0825 0xd1424445918162 0x9fc0f482108913))) (q (q (w 0x2c4008872883d3 0x2bc32542118f22 0x3742c9427f8c62 0xfdc4d648e581ae) (w 0x2fc12848e982be 0x60c16a800a91d7 0x103c3d841838016 0x1a243d8c64705ab)) (q (w 0xb2c1ca831491f3 0x241613c8ada8597 0xc601980310f31 0x164a3ccc0af1329) (w 0x2aca489c801161e 0x258c382491b8a42 0xf644ee4807900e 0x25164ed843b087e)))) (q (q (q (w 0x252612e8ac704bd 0x16843fb83291321 0x1b5c10587da929f 0x36237800c92b3) (w 0x2c421c9c3f30725 0x2a4511495b8afe 0xc9e193899e92c3 0xb5a4b1c05b141d)) (q (w 0x1cfc2ce42d780be 0x259e1c783668e7f 0x75222ac4550a45 0xf1c2a841d583a2) (w 0x160c1d049738a7e 0x21fe43f81b08743 0x82c27a83491171 0x1b5c3ed84370f9e))) (q (q (w 0x9ec13c825c92eb 0x1fa62c087e884f7 0x2a024c2c0bd075d 0xd1c3ed49898696) (w 0x54448843478692 0x3432b43498702 0x80c105847c801b 0xc0c41f83009223)) (q (w 0x133c0e884f0907f 0x6f42ce8ab706c6 0xe6c29388171126 0x24721b1c49d0e3e) (w 0x1034247459d87d6 0x14942c4448f81ce 0xc601780309317 0x263e3b18b490e51)))))) (q (q (q (q (q (w 0xa944c8c9fb0105 0x1c1a4cac0b70b26 0xadc376470787d6 0x265e4298a488ddb) (w 0x21724cdc2f10625 0x2d44127499f856e 0x19ac08549a58956 0x20c43e1466b820a)) (q (w 0x20c606181188f87 0x26ae25c8a291469 0x10ec37b81271185 0x49e20683d9163e) (w 0xc0a21dc40d12b1 0x181c2de889d1662 0x24a2461c4e30c0a 0x220418249ad8af6))) (q (q (w 0xb6c45249bb8586 0x1e763ce825c914b 0x1542424c51f1091 0x241629e87f7120a) (w 0x26f607084211391 0xc62491c3e31245 0x13dc57c49c58912 0x10dc194854c9393)) (q (w 0xaf44e4432987be 0x103c0a786dd01c2 0x274607083c09393 0x10da42cc4b310b1) (w 0x235a21bc36f0816 0x63443f48d787ee 0x274e1568a4290ff 0x2da195c32b0ef9)))) (q (q (q (w 0x246c079477d9152 0x1cde2c087369237 0x1db211bc2370bc5 0x40c0d945e388ea) (w 0x36407186e30e52 0x64c3ac8a15055e 0x65c0ff820c8dc7 0x137e15a820509be)) (q (w 0x21923b6c2111059 0x37c21c482d850e 0x152c2fc83b490cb 0x80c57d45f987ae) (w 0x275611786f304be 0x324104c3f30411 0x2786178830c93bb 0x1e8c14783e30ea5))) (q (q (w 0xcc4e485e08ea7 0x1b7421f89db068a 0x13dc084840f123e 0x2743654345829e) (w 0x247e1fb89848bc3 0xd9a19ec33d099d 0x28d24e4c2ed0852 0xec13149e5851e)) (q (w 0x12a44f2403d807a 0x27960f0824484c7 0x25d24f6c28d146a 0xa2409387f70652) (w 0xf8c29e86f70522 0x25d600d800a824f 0x28624f7c09d0d45 0x2c452549fb865a))))) (q (q (q (q (w 0x174405285f8940f 0x2a2e8c16f104a 0x208a4c2c0cd130a 0x30c4a045d18ba2) (w 0x1742507c6471413 0x208430e45d18956 0x90428d854e9043 0x5bc2fc88249433)) (q (w 0x191c3c488ce8bf3 0xd3445c4789881a 0x233e2028b06869b 0x2b924e3c28f138d) (w 0x8dc1304a238956 0x28a44ef4a2584ba 0x28c6126866893bf 0x28ce20780f101f1))) (q (q (w 0x12ac45184590ec9 0x326064866888b3 0x10fe21f83c707d1 0x24c04781eb010d) (w 0x1f7c3df890e810f 0x1014523408f8a7a 0x33e06786688127 0xc820f5c4d91425)) (q (w 0x16442d74765969a 0x8bc0848105009e 0x16e459645af81ce 0x1efe147854e8b73) (w 0x153e1468acf0a9d 0x1a3251cc26f0cd1 0x29062938a3b8fe6 0x100c5204a438d26)))) (q (q (q (w 0x16744bd4a418d26 0x290434a460b8c16 0x19ba520c68f0a4a 0x1a141fa891d10a2) (w 0x58a337ca410afe 0x1f2409c881700fa 0xebc2af8727026a 0x9cc293852907ea)) (q (w 0x145209ac5830e42 0x145610a81d1099e 0x144c39f81bd12b9 0x145427841bd8736) (w 0x1c7c0368611037a 0x14a41b1813906ba 0x14942938811026a 0x1a143378583093a))) (q (q (w 0x1fc40f8310826b 0x1a2c22984ab1436 0x1c2438887010e66 0x13cc346862d0dfe) (w 0x10c40d685270a72 0x18b209cc6850942 0x1a5409c868f04e6 0x15fc1f641398a4a)) (q (w 0x9bc05f824e837b 0xd76292869484e7 0xd8e3df84ab0d15 0x27fc25984b112e1) (w 0x191c52187bf082e 0x19a434386730d1e 0x1524294852b0272 0xd0c1fb835d0a7a))))))) (q (q (q (q (q (q (w 0xfb61f983eb0642 0x21c0d5822d038d 0x9cc18481d503de 0x1cc400583b1049a) (w 0x149c1f6826f0cda 0xfdc2a4852b0942 0xd8434282f10712 0x21e1f983eb0642)) (q (w 0x6ae34783630c8d 0x111439086690e66 0xd7429e8549010e 0x6aa043c3f70d0a) (w 0x243439741d58a7a 0x2c0ea866904de 0xc4c449801f00da 0xe2404383d70942))) (q (q (w 0xfdc1f983eb0642 0x6aa00fc68506ba 0x2c43a8669123a 0x21e29e807700da) (w 0x134c20e84a5011d 0x1a3c323868b1476 0x182c34686870ce6 0x14a42958527010e)) (q (w 0x24d433940878942 0x21c4228669011f 0x14ac1ae8139003e 0x1e94323401f8d0a) (w 0x1c841fb86690ce6 0x4e400f85831252 0x7e09a86850a56 0xfd40de83930661)))) (q (q (q (w 0x4d400f86930afe 0x25ec4cd401f8d0a 0xb3c57840878642 0x4e616983ac826b) (w 0x29c20dec0c30e91 0x3841a241d590fa 0x2c4083422d857a 0x37c4b1424d80aa)) (q (w 0x9ce38e866884df 0x25fa169c2ed12ad 0x103c116430991ca 0xcc63868668845b) (w 0x19a21a2c3990e6d 0xf5c3d04361934a 0xe2644e879086c7 0x1e821c9c40b117d))) (q (q (w 0x14842a7439987c6 0x105e26187e887db 0x111626d886b0a01 0x200a04cc2df0131) (w 0xdcc18244a583c2 0x9240e343058656 0x92c33442498386 0x93e12786688497)) (q (w 0x19a2134c2690cd1 0x94c334425184a2 0x34e11c80d284a7 0x19a2065c0cb0cd1) (w 0x2fc33440b98172 0x3160628668817f 0x19a2123c2470cd1 0x5fc33440d181a2))))) (q (q (q (q (w 0x6ee0dd866882ff 0x19a2132c2650cd1 0xa6c334426784ce 0x6060c086688537) (w 0x6220c2c2390309 0x1e1433441898472 0x144e3f8866889e3 0x19a214fc29f0cd1)) (q (w 0x211c33442a18542 0xcee19d86688a2b 0x19a22afc80b0cd1 0xa64334460b8dfa) (w 0x28e05186688533 0x19a2309c6130cd1 0xd04334466d9346 0x19be4fc86688683))) (q (q (w 0x19a2151c2a30cd1 0xb44334427184e2 0x1bf611c8b3885a3 0x19a237fc2391569) (w 0x21d433447018fc6 0x1c4648386688e1b 0x19a238ec8d90cd1 0x8e43e441838306)) (q (w 0xaa615486688473 0x19a2383c7070cd1 0x23ac33440a18142 0x1c9e4ee86688e43) (w 0x19a2397c8450cd1 0x134c33342498492 0x2624181466788a6 0x16c3cc4669868e)))) (q (q (q (w 0x1cce05888408e63 0x296c13c886b14c1 0x203c51a89f309fa 0x13f629e8a6b0fb6) (w 0xf9e20d842307cd 0x60a090c3d30241 0x1c741868315007e 0x1be4014832087a7)) (q (w 0xa638f89210dfe 0x2440fa80250495 0x19c02082750a12 0xbcc1e683c5102e) (w 0x176c33340258736 0x106c44684ad0b7a 0x246436940678846 0x1be43fa83208123))) (q (q (w 0x940b141f585e6 0x14dc1cd89290892 0x961d689210e3e 0x111c225839d02c5) (w 0xa0449b85610b0a 0x58a08fc11f03a6 0x13bc0e882150112 0xc844bd892b1392)) (q (w 0x104012811f07aa 0x2c0fa83c30076 0x14bc49083ad01a6 0x217c237891d0a52) (w 0x109401440258e3e 0x1c3404f86f90642 0x26012871f0012 0x2ec00580fb03e9)))))) (q (q (q (q (q (w 0x18fa012c71f13fa 0x34e31580298e2e 0x1b34048872b1119 0x1d1449a82830d82) (w 0x35406980a50ce6 0xeb4160871f03ea 0x9400483310a5e 0x34e48e853710be)) (q (w 0x14141ea89670641 0x24a422483130266 0xec02080d30736 0x1c7c17981f50786) (w 0x33400580250012 0xebc0128009017a 0x1d1414389d48013 0x8bc121817502ee))) (q (q (w 0x2bc49a8658804b 0x18f2012c029004a 0x9601286d3126a 0x9436089350c69) (w 0xa614787a0804b 0x1914315835b0d01 0x1bdc3494025804a 0x205c0dd82830d2a)) (q (w 0x21cc29780d5004a 0x24c41eb83f7012a 0xc8437c80f7013e 0xfd41f9853707d6) (w 0x9d42af40bd8012 0x35407b8025017a 0x25429b85290a5e 0x27c49883d707ee)))) (q (q (q (w 0xfcc1f583210df2 0x2312012c00907ea 0x256160872102ce 0x9629980250d19) (w 0x1b1c35d890f0d85 0x6ac04a40bd8d8a 0x25629e85510506 0x25604a85ef0d79)) (q (w 0x1b2c15b80670e79 0xb0404a86bf00cf 0x1b0404886cc812b 0x25616080950123) (w 0x19ec33f89190d01 0x2f4160809501a7 0x27c49883b1004a 0xc8429786f90a66))) (q (q (w 0xf5c17d83b70a6e 0xfdc1f983eb07ea 0xf344ba40258012 0xb344988095861e) (w 0x2561d58094813f 0x1a3a07bc8a70d7d 0x19c08fc88d0956 0xedc069809101ee)) (q (w 0xb0404f852f05f6 0x272426880bd0762 0xec4167800b0082 0x14cc29b809f012a) (w 0x21cc29786f90852 0xfd41eb832112f6 0x9400483f307d6 0x229c41a866280cf))))) (q (q (q (q (w 0x15e423b409181ee 0x203c2a982b10572 0x191434084530a7a 0x1c42048c0910cf6) (w 0x1a0c3328a1504ea 0x25440b82fb0122 0x3f4003802d0076 0xfdc1fa83d7076e)) (q (w 0x14a41cd80250012 0x19c4a8852f0686 0xbb421486f901aa 0x2a01dc85f0a6e) (w 0x24617680950df6 0x13444b3804101f9 0x10a437c80250076 0xee29b806705da))) (q (q (w 0x10a401d82f70121 0x19c1cd80250012 0x241f583f30642 0x96424825a8013) (w 0x288c43380190b51 0x28d201dc4ab104a 0x5a414681b103ba 0x289c49d89648083)) (q (w 0x179a033c0090fd2 0x2c4080859313b6 0x25600486888123 0x27e16c847511b5) (w 0x2a52012c1930049 0x3ec08840bd82d2 0x7cc0c240d380d6 0x11ac23383b1004e)))) (q (q (q (w 0x3f619784ba81ef 0x40624c818108d9 0x4ce24888c90629 0x11940b1c7af049d) (w 0x81c105875882ef 0x29740b780fc8357 0x231207ec1cb149a 0x114c22e872913f6)) (q (w 0x77606189308377 0x10f20fac3330801 0x21a20a5c14b081e 0x2a9412086090a3e) (w 0x1ac4359864d051e 0x86456242158cc2 0x152c3b38a128497 0xcbe147839885b3))) (q (q (w 0xccc1d184bd0635 0x192c19786aa8733 0xb64281439d8d46 0x10dc1c0821f0496) (w 0x194432086530c32 0x92e3d0832f050e 0x189432b83811381 0x1ada125c24b0d96)) (q (w 0xe741258215842a 0xe6418782f10f2e 0xc82125c02d07ae 0x16741f9897b109e) (w 0x2c035891d059a 0x213a16cc77912be 0x51c47a42f1871a 0xc3c0218020871b)))))))))) (q (q (q (q (q (w 0xe7410a838d113e 0x29412582f10f2e 0x86035802d07ae 0x7d2016c48305e9) (w 0xf14187879707a2 0x1ac07d82f305a6 0x1d7a010c0210087 0x126404d81310666)) (q (w 0xb449885130042 0x257c00582d900d6 0xb340ee891d0ef2 0x1b3c3d386d08043) (w 0x1952016c6b50caa 0x1a2204dc6b50296 0x2943238693065e 0x24c428983570f2e))) (q (q (w 0x247416681dd05b2 0xda41eb809a8263 0x1ac0988311092a 0xb6402180210d0e) (w 0x24743bc895f0016 0x1a42021c2cd03ba 0x840218315092a 0xb344af800b00d6)) (q (w 0x240418a40218ef2 0x26e4e684408087 0x26c24080290c99 0x115c035832107de) (w 0x24c405281dd05f6 0x2474199836907ae 0x10c1c5839f0736 0x844af87790922)))) (q (q (q (w 0x1de400582cd0a26 0x1dfc30c402192be 0x1e6431e40298c52 0x1e6431940438c4a) (w 0x1102098c64d0c3e 0x843a9814b82ae 0xa402480210086 0xe2c19083ef0262)) (q (w 0xda4199839b073e 0xb34188830d0092 0xa61eb84910042 0x1ca4340832f0c89) (w 0x59c49880a50a6a 0x27418d82f9163a 0x10e2188029076e 0x1d92098c0a5065d))) (q (q (w 0x55e4a882cd10a2 0x18f40eec1550e95 0x294323813102ae 0x124401082cd1262) (w 0x774318413187ae 0x10c098827f0c96 0xf5c2488021059a 0x4c61fa89ee8087)) (q (w 0xbe458e81670fa5 0x1adc32686330636 0x10c09880290042 0x1f4262810a8263) (w 0x740f980a5030a 0xb3423584671262 0x4c430880490922 0x6e00d8930803b))))) (q (q (q (q (w 0x76010801d0c59 0x14bc35c826308cd 0x61203ec009059a 0x124403e41318372) (w 0x2432681570d6e 0xb200ec043003a 0x55c00485290a5e 0x1f4c31d402d803a)) (q (w 0x1b3c0b386550042 0x4c42874043803a 0x9c1af8af113ce 0x13043cb86fd1192) (w 0xb340218b4d1262 0x7435480290922 0x2bc1b14027805a 0x9c54d86cf051e))) (q (q (w 0x84166863b0caa 0x7c07b401d803a 0x7e24882cd05f6 0xc6c260857d0a15) (w 0xbe4185835f003e 0xb400e852715e2 0x7624882cd0052 0x8400e82391261)) (q (w 0x278200ec2cd075a 0x24c200fc3210716 0xff41f8801f0de2 0xb34248801d123a) (w 0x9c00d8132804f 0xb3400e891d07e2 0x7606789308037 0x1c7400540278036)))) (q (q (w 0xaaa014c2cd0036 0xb34014801f072a 0x7e248801b05a2 0x1982014c14b0c65) (w 0x26c326861f09ce 0x9c01083690052 0xf5c49880a50b3a 0xb4400582ab073e)) (w 0x6c1d6871d0922 0x16c01f059a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(4,15101255881),(6,5755942663878540451868),(9,59380405968901),(13,132506520723509),(14,125907571548212),(15,132506520862921),(16,15369576601),(17,88859848194340627136561192),(18,463909248687333417),(19,132506520723613),(20,67705601967196545535836184),(21,14765301893),(22,132506520723624),(24,47832446869511),(29,2535581005434108679326955175477277),(30,855785096552194183),(32,4686035973815725793318),(35,64987179143083960426365063),(40,119860794826897),(41,238713322386694149),(48,255041945181172799619350069264),(51,1139543211977138364),(55,62569327638966539927036037),(58,572019281996005467),(64,4612140924325849178129),(65,15053052124237509427229),(66,85770296074293),(67,70125999554378543873982599),(68,4422080338314117699579800034803847),(71,100064081387545),(72,16118796218247631296296920847959080966),(73,563003285842878544),(74,14430052448),(76,4685936913317500477465),(78,16979533911),(79,67103315588519802555580471),(80,100616321048628),(81,968358592548855860),(90,1033125766064871882756),(91,1918587496001439842308),(92,84122639949876),(94,490921499461754888),(95,10000425012),(96,3800421132488487018521),(98,84122639835188),(99,10268778629),(100,10268876852),(101,86321663090740),(102,120959769223301),(103,10537312308),(104,10000310324),(105,7933005263191407755399),(117,53332153049120),(121,391843407506776071),(124,34155881069802362142638084),(126,110016861775403971802210345),(128,8707894637619649519668),(134,15944596504584),(135,69826371108911),(141,2662693),(143,1080932636958695492),(144,121508518396059),(146,3800421132488084480022),(147,38388006895683750425165853),(154,70126184003803228830482565),(156,125908847116494),(161,2555860939762476901350322098241609),(162,52231030382612),(177,1121486477437599796),(187,9187527997381965676596),(190,88255274414892394825711620),(191,92919806599220),(192,125905424130100),(193,1044961017430327348),(196,1026915284114505781),(204,309519165776233372579153764377),(205,17531416839961858464342022),(206,11953940563712092479558),(207,1764713253186938012756388855652373),(208,247617327813474940895273492550),(213,61026586763311),(215,77380660758732454326886425),(221,255046176126312479749035991046),(222,112713432015001),(223,1842001386330562566),(231,4575067281746162974748),(234,4169324483266855952406),(244,12819341489),(245,314474553079813667132507897902),(251,139104932864184),(252,3726683684792017559557),(253,55617339782623201728381015),(255,56628540219439),(258,30239925592079),(260,123708817088660),(264,247727118711201797),(274,110621398517234025747955790),(275,1033125767164584837124),(278,563003285574320153),(283,2029371555881054167044),(291,103916265185332),(292,70124191552762044386181172),(294,328791911534084101),(295,101166076821556),(296,103365100077108),(297,846777896022474804),(306,101717107875892),(307,101717107744820),(308,136901614297140),(309,1085494517682479270),(310,4685981960860659458085),(311,40135865606161),(312,1153058409375014964),(313,101708315557912),(315,4685981958111276752969),(317,33539064520726),(318,37782916774036839080493084),(325,1819487788119474205),(330,454903699236659205),(332,101166747983924),(333,139100906020916),(334,47830702170120),(335,101166680801332),(336,139100905914420),(337,139100570230836),(338,224851335888900),(339,139103321661492),(340,125906430500916),(341,1044949476249731207),(349,463922444504342535),(350,51682885181459),(351,12819284141),(355,3320765255824928448516),(357,1085495067304075400),(360,1044961021121306676),(362,68725987008541),(363,31133455808768451700531209),(368,222855504012178968679329153063),(375,6107619353),(379,999917328669024391),(386,4612235519709502054408),(388,1787958191070584836),(395,328785314732777492),(396,224306412503116),(398,8302034753246343700625),(401,495452587550908438),(403,4575211414528773963804),(404,563017030140936269),(405,68727664648261),(407,563003283292266516),(408,15100780596),(410,9298240004618901397700),(411,1679508),(413,68916889186249585466777652),(414,1135037413527888044),(415,563012083211083824),(416,55616048501530842670792756),(418,1139543211977195725),(419,69827377635407),(420,62128917241873),(422,33854018585800178959499308),(423,38387453479846891496267846),(425,968384434159108228),(426,8855473093254566387799),(428,4058747614811174461495),(429,563000534513197081),(430,2039934),(432,55616048501530842805084212),(442,824242854582960260),(444,72543813890236556329541705),(450,33853243727977340482420752),(451,33853465129440271045066768),(452,119988581060095081298673669),(457,436896997912944672),(459,85767745642504),(464,9187564039927376380049),(468,1801492083522560018),(476,391853302507347993),(479,67625804152854),(485,441403896880578610),(487,122406432604747098205863942),(489,8560320688878599569460),(493,4685981958111478079561),(499,38388006967742444511789119),(500,4575211414528572620828),(502,563017029201076269),(508,139103322218702),(509,16980574295),(515,1824027674583752780),(516,53332488708128),(520,4686022487208381456452),(521,53331683303456),(523,1139543211977056444),(534,436900846270390297),(535,835638),(539,508960090381541455),(540,53327991848980),(541,572025878663061551),(543,307038449625354691498689691676),(546,572024230469304367),(550,9445746397715199426717),(552,1153054010859249824),(554,302088200883787143912926838834),(556,666601471911698492),(557,572025879736918045),(559,17531453724441157293981700),(560,486444289657118765),(561,1044949476248707141),(568,4501505510174121058354),(575,2535531480880623379406947543465988),(579,139104932995124),(580,56630687965263),(583,38387195238940656766623769),(594,4685981958108189401125),(595,1000271571706995785064201109508),(599,572019281996062765),(602,980486898678163469707078221865),(606,16980295801),(607,3320765255821773955076),(610,9663946777),(611,3726571094802340061209),(612,69827176570927),(613,22541666271249),(623,572013781216280623),(626,1153060607929049303),(629,2089062),(632,1121499673590530100),(635,17593863946245),(636,562979093835259945),(638,572025879736991852),(639,4169450593401734242312),(646,633901471333153050184327233708),(649,13154590772),(650,16979828788),(675,508960089374457885),(679,563017027187785773),(685,3800484196624749502471),(686,1787980734951661572),(689,10469777441),(692,4612240023311276949550),(697,309519165997576282116484087837),(698,141303955308668),(699,30528181174660752589791238),(709,51133398310982),(710,213856219611140),(711,69822679662617),(712,1769943792292634630),(713,218254266122244),(714,436871705521209361),(715,33853944789819433645621292),(716,222652312633348),(717,508960090381426720),(718,125909182669001),(720,51132458672198),(721,56630687752199),(722,69825498677273),(726,3186983),(727,252566064844266556144813867033),(728,3252519),(730,28715308972093318854197292),(731,216057927548972),(732,3689754181594427990020),(733,217707194990636),(734,216060075294796),(735,222105241501740),(736,224854020571180),(737,4132331908230449299472),(739,3350833),(740,2250764014361342476316),(742,1819484489450373164),(744,563012082606710825),(746,3252549),(747,3318085),(750,1153045213423935648),(751,3318087),(752,1080932088410931287),(753,314470321470447071964445335577),(754,222657145061452),(755,217709342736460),(756,224307217989731),(757,216060880781411),(758,3285359),(760,3318097),(761,100615582834820),(762,3542193746400837730332),(763,508929300431577105),(764,44734867498203996039323689),(765,454900949786730537),(766,1148541615004664012),(767,18135842856281024290144260),(768,436891499951816712),(772,18135842856281025699545094),(773,13489971252),(774,3732416503301393357200823033716806),(777,68916188137897948341239860),(778,14765203508),(779,69825498578969),(801,689119468974743604),(813,69826370822199),(814,2089014),(820,572025877454987272),(821,15089828488004130512916),(822,136900204765236),(823,1031427681043161140),(824,68726725288027),(855,123708212748441),(874,463922444504809545),(875,69827377741886),(876,69827377741879),(877,572013781216305193),(878,53332152991769),(879,463922444504735766),(880,69827377766455),(881,4685936895723972141081),(882,572025879736934462),(883,140202833862860),(884,122604070346807),(885,67624126308374),(886,69825297047574),(887,51682885394454),(889,34088551882774),(890,47832917008437),(891,69827377725500),(896,103366442295348),(897,101715093651496),(898,60480052568134),(899,123709756219444),(900,1153058409375014952),(901,279801652587471652243129090089),(902,14765154356),(903,33854018585810625662386222),(905,128099816112168),(906,101715093667880),(908,572017632124526614),(909,121504423968819),(910,13154541620),(911,15101173961),(912,103365100068916),(913,572019281593180185),(914,508967235126427693),(915,1013422629590343732),(916,30240126828564),(918,3320765255823988736044),(919,14765236276),(920,328791911802544145),(921,238718270792998917),(922,454903698095767557),(924,16979828884),(925,14832746653),(926,572019281996005438),(928,47830433693704),(929,563017030140600349),(930,32989040254996),(931,562980193548083220),(934,121508719468666),(935,454896551270432809),(936,127558718398628),(937,563003283292266521),(938,572010484829143110),(939,508960090515644448),(940,34088551882790),(941,563009333156831302),(942,3800421130838347161625),(944,563012082606932016),(945,32989040255012),(948,4169401049959085973529),(949,360328107062009881),(950,14646962521644095184919),(951,30240126844950),(952,594266229667752448791673356313),(953,47830903496712),(954,436896997510029337),(955,279807093639166693904405291014),(957,328801260268757017),(958,15717548459156403866714118),(960,495452588020785190),(961,67627213692996),(963,391858252256043033),(964,5755956176876043165721),(965,69825297104947),(966,328793011515498503),(967,628928550730809070446285496345),(969,4612140932571314167849),(970,761877),(971,16980353230),(972,238706724847099912),(973,391851654179504153),(974,391851654649405462),(975,454892702174330888),(976,563000534983155732),(977,562979093835128857),(980,328785314934104084),(981,3726571094801937383449),(982,67623992074260),(983,136901614051380),(984,85770296369239),(985,563017031214735452),(986,563017031214342189),(987,51682885550135),(988,53332152991799),(989,328789163828887577),(990,14765162565),(992,9445818456959444811983),(993,123315045795670693455175712),(994,60480052420678),(995,495452589698629654),(997,563003284903239712),(998,3800421132487614603289),(999,38387490413869084560539692),(1000,463922444504735782),(1001,562979092895604761),(1002,69827377684535),(1003,563000534513254429),(1004,2068937015120757474300021983723524),(1005,69827377872990),(1006,348491019297543399011219538910851975536681),(1007,563017031214735420),(1008,38388006895683750760710169),(1010,508946894630887441),(1011,56631426015279),(1013,3800358072196287201305),(1014,4132331908230315040784),(1015,69827377684542),(1017,572025879736934494),(1019,69827377856604),(1020,436889300593090577),(1021,9372026932528314458153),(1022,463918595878494230),(1023,495452589698654246),(1024,184665178854596613),(1026,66497856797758229383905413),(1027,110621361578704934185582662),(1028,463926292795432998),(1030,16980385940),(1031,69827377872958),(1033,69824827285557),(1034,1153054010859167904),(1036,14647106647829904506884),(1037,391851654716334102),(1038,26296461114090893613383687),(1040,648580471500079129),(1041,4612194980714644938793),(1042,563009333827960868),(1043,508960089106317320),(1044,508960090381459488),(1045,31131979875570177766735876),(1046,68725651234869),(1047,4685981958111746252841),(1048,828750302903738504),(1049,563012082002665501),(1051,65799321285695410100350830511153790980),(1052,38085258954455229361668140),(1053,34088551653395),(1054,572010485097168925),(1055,11953940559863398596612),(1057,328793012119535641),(1061,463926291654434857),(1062,69826371133495),(1065,1823973793681547270),(1066,14698127508),(1067,1761406),(1068,563012081197359145),(1069,8523595835),(1070,34088551858201),(1071,1761382),(1072,563012082607079492),(1073,572025879736918076),(1074,53330005139476),(1075,68725651234845),(1077,69827176046639),(1078,1013431975908999325),(1079,508963389520404559),(1080,314470621930798349222781698064),(1083,2804229396311381688324),(1084,2804229396311583113222),(1085,6510264345),(1087,247725470450524196),(1088,68726255394893),(1089,56631425687559),(1090,59380540940324),(1091,463924644064911433),(1092,463924644199129120),(1093,29140346839060),(1094,59380540940356),(1095,136904298659964),(1096,55531578957860),(1098,123709890969806),(1099,69825498374169),(1100,222852783929084810472502403076),(1101,1761334),(1102,1787969185918369801),(1104,68726255132717),(1105,563009333827764284),(1106,436896997912944648),(1108,22542538678277),(1109,454889953395154949),(1110,30238717452308),(1111,69826370846779),(1112,118203875909655),(1113,14647165198473687015494),(1114,30239925518361),(1115,33853944789827131569438764),(1116,33854018585804027250196524),(1117,1044945627757215825),(1118,109408789782626),(1120,360328106927792153),(1121,20937612838337926415639070233078210578),(1123,38388006895683748076167193),(1124,132505782591689),(1125,125357748551812),(1126,69825498677280),(1127,53332421566486),(1128,4612176964119393968160),(1129,427876601364160520),(1130,906210194089666827543604756526),(1131,1013431975908974737),(1134,8486074293188255211561),(1135,53331616145440),(1136,77078319244940828349309135),(1137,563005485335814217),(1138,218254736023556),(1139,2089231806845254059076751080964100),(1140,1153045213155139729),(1142,851249056298344516),(1143,88255311515560969450618884),(1144,68725651431484),(1145,15101305038),(1147,563003286043729945),(1148,123155772317783),(1149,828750302635163781),(1150,1139543212715417820),(1151,463922444773285961),(1153,508963389319012425),(1154,38388006873148707509223452),(1156,53332488675408),(1157,455617247499303311754627047497),(1159,572025879736918108),(1160,56629546967087),(1161,119989097514885949906165778),(1162,1842020078028251140),(1163,232759931426677612220204130308),(1164,563012082741321796),(1165,391853303446970375),(1166,15369732297),(1167,15100780691),(1169,563003285104205849),(1170,238708374383042582),(1171,436878302859436054),(1174,9445881516150522241214),(1175,463926291520200745),(1176,15369576596),(1177,34088551882777),(1178,69822679785497),(1180,463918595274121235),(1182,107756166488114),(1183,16979828889),(1184,15100780692),(1185,125908846977172),(1186,309514329740787404001386004512),(1187,1013428127551135879),(1188,88859811125191751070040070),(1189,1135039063399170237),(1190,14765236377),(1191,572025877320769606),(1193,9150634525732254580777),(1194,8560329696078257004680),(1196,69827377741871),(1197,139104932864188),(1200,29139474259987),(1204,30829748465705265861550086),(1205,3800421132487614603286),(1206,423386197419933718),(1207,136902620463176),(1209,68725852823612),(1211,118478530806414892184436742),(1212,4612235519709502054470),(1213,123709689569481),(1214,423386197889835030),(1215,29139004497942),(1216,563017029805056045),(1217,79171347529801),(1218,120959769223302),(1219,563000534513369133),(1220,69827377619015),(1221,1157563659411390688),(1222,436871705521192977),(1223,2029380564179484909574),(1224,1010278759882413210262051225629),(1225,572025879535558743),(1226,18777313049618029261631753796550967300),(1227,122405768521960444662013958),(1228,423386197419933721),(1230,572010485164728352),(1231,69822679760921),(1232,9445818456959444263057),(1235,454892702778236933),(1236,463893304023654407),(1237,572025878931587117),(1238,9408924968812025708745),(1239,3800484190580187258921),(1240,9186942475000152137769),(1241,495452590436966473),(1242,495452590638293065),(1243,990873287251271750),(1244,391843405828882440),(1245,563005483926495240),(1246,69825632854041),(1247,47832447107091),(1249,563003284634443793),(1250,15053007084392475664460),(1251,563009333559205917),(1253,8523538487),(1254,85771571437601),(1255,62127776063527),(1256,51682885550105),(1257,17115088373725246352256545798156886020),(1258,255033179546553311831286497284),(1259,69826371051545),(1260,3579091728801565245449),(1261,53332622811168),(1263,2190750330704319398414422465003566),(1265,30829305680793252013326340),(1266,490925348289355796),(1268,21762140573662811898560516),(1269,16711139430),(1270,572025875709927444),(1272,454892702778335252),(1273,572024230469533775),(1274,3984951620871116988437),(1275,572004986935435337),(1279,391847256133115929),(1280,69824827506713),(1281,454892702644117512),(1282,3210062261837581459476),(1283,27203708975707365537128454),(1284,15100780697),(1285,828750302635253896),(1286,463901001410486280),(1287,15100747804),(1288,29017540449518823783596048),(1289,37783101318059662709833774),(1290,463901001746030614),(1291,572013781216206870),(1292,563009331076177940),(1294,216195324652494865),(1295,391843405828792327),(1296,51682885427219),(1297,563012082607030340),(1298,2287643987311497232388),(1300,55531914371117),(1301,31131795439656287464644612),(1302,463922444504735799),(1303,328789163828871193),(1304,103366442254388),(1305,34155881083313161025019908),(1306,69827377856572),(1307,38387564200843729929953305),(1308,136901614182452),(1310,495452590168531017),(1311,119989614280447733327347718),(1314,2089231806845364757556692634509333),(1318,68723436593188),(1319,572024229798355023),(1320,309515537338333352333466976260),(1321,572013783632502857),(1323,283753167957860360),(1326,68726724976693),(1329,62129789599789),(1331,62129789706317),(1332,30830818381368988665061396),(1333,563017031214809165),(1334,67627347927078),(1337,508950742452011053),(1338,508960090515800137),(1339,391835709247488007),(1343,123616465476733266517180420),(1345,727939572700690847966047551493),(1346,319778115947659271),(1347,68726724984891),(1349,1032246),(1351,26391030702085),(1352,252556090025577527100190015492),(1353,62129655373895),(1355,69825297096763),(1358,16979828883),(1359,68726725247027),(1360,391858250309730311),(1362,238715522013962260),(1366,27203708975712865108738092),(1372,47832312815641),(1373,47830702170132),(1374,123705863905308),(1375,1499238),(1377,4612109407376003186714),(1381,572024230469156911),(1382,418877101442629640),(1384,141303419248764),(1386,162184005533772),(1388,69825498677277),(1391,391843406298685460),(1392,77380144848943670346776751),(1395,69826370846771),(1396,495452590436704303),(1397,508963389318815791),(1398,279805279438555332391464910852),(1399,62129655373872),(1404,31133160660864922755940356),(1406,436889300727111688),(1407,9187527987482803634230),(1409,34154294447124747430969348),(1412,77380144848956864553672879),(1413,1085497268072390820),(1415,391835709717291015),(1416,140754468741308),(1418,328789163828887559),(1425,454917440850173957),(1426,32989308690452),(1428,1892406),(1434,314470623664994976676645617668),(1435,136189121869855490242397749252),(1438,1499262),(1439,1892478),(1441,17046364215),(1446,16980336836),(1447,3579060193705750372372),(1448,90716957892709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742721,get4 s2742721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e07080df0ced 0xb408085070491 0x2c155803f008a 0x6c498871d05a2) (w 0x187a016c2cd0922 0xa4085814d139a 0xb4188804906d2 0x2942ce80270042)) (q (w 0xe7c1d683d71262 0xb4400f800b0556 0xb34248801b0e3a 0x7e116862c8037) (w 0x9e2ab8b090541 0x6fa014c4ed0a1d 0xeea016c66b161e 0x102c26a82e50f8a))) (q (q (w 0x1162068718807f 0x1f620684d30e31 0x1c5204dc40d024d 0x15ec49640f784aa) (w 0x49e14184588203 0x66a098c41510b5 0x273c53641338072 0xc620a5c4d3088a)) (q (w 0x29b20abc41b0846 0x1bca0c2c86b03fa 0x261a0dcc759006a 0x78c23041dd8a36) (w 0x324133861283e7 0x7f615686f483eb 0x8562f383871165 0xd1c26e841d069d)))) (q (q (q (w 0x9263ca85508473 0x1632125c66f0cbd 0xc3a131c0d901c6 0x60432f427f9192) (w 0x2e605c8a308303 0xf8c2aa84370ae5 0x1a6034865e8557 0x197a124c2490e89)) (q (w 0x3c44b641c5838a 0x9e613c88ae85a3 0x2232113c015044d 0x1a82169c4b70656) (w 0x1a0a16cc6b90012 0x27433b42f19266 0xbbc27b891685e7 0xbd60a780e1081e))) (q (q (w 0x1a3217cc49f0cbd 0xfdc18e430b8a4e 0x6161008184861b 0x7d20f5c4db03d5) (w 0x1d4c46341f58042 0x3ae0a780ea8403 0x8e2013c559004d 0x114c2ad423985ca)) (q (w 0xc4624e865e861f 0x197a114c2290cbd 0x128432f4315892e 0xc76249865e8637) (w 0x197a199c4850cbd 0x122c32f434f8932 0xd7e246865e86af 0x197a111c2230cbd))))) (q (q (q (q (w 0x1fc32f407980f2 0x1ce039865e80ff 0x197a038c0710cbd 0x1b432f406580ca) (w 0x5fe0bf865e80db 0x197a132c2650cbd 0x69c32f41a38346 0x1de03b865e834f)) (q (w 0x197a0d2c1a50cbd 0x70432f43639472 0x71e0e3865e8383 0x6a20e1c1c30cbd) (w 0x6b40c341a9835a 0x8ae0d6822a830f 0x128a13ac1ad04e9 0x2f451a41ad835a))) (q (q (w 0xf64204438d851a 0x237c47285e7072b 0xe6602981090c02 0x9bc45a82350b85) (w 0x6d40ff87eb03b2 0xe7e0c0846a873b 0x1a2c1d1c0210d09 0x19cc0d2800a8757)) (q (w 0xf0e0d58ae8875b 0x29421e6c2670e01 0x131c5018a4d006a 0xf4602f816f0f56) (w 0x6dc0d988a10fd9 0xbd40a788de836f 0x148455043d5845a 0xf521f8c23f0aee)))) (q (q (q (w 0x29fc30743f387be 0xb7c0a18807074a 0x2cdc0da43fd9272 0x9344f14401951e) (w 0x90a01cc03905be 0x102605881070022 0x107607b807f0389 0x75e114822303ad)) (q (w 0xc4a003c0070269 0x20fa09ac07f05f2 0xdb40ce42298bb2 0x227415285e70bb2) (w 0x1dba189c055009e 0x1474073878708e6 0x282c1ba8116888b 0x112604e869286eb))) (q (q (w 0x157400080571505 0x204c33944618b62 0x1a7a232c68d0a6a 0x134c3ed8277013a) (w 0xf9a232c4650842 0x134c37287f314d6 0x22f41e243e78a7a 0x15b406a84030a2e)) (q (w 0x134c15b86f30e7a 0x28ac01a8a9081ab 0x27c439a81070466 0xf163d5805f02de) (w 0x119e51788ab10ed 0xce0198037020d 0x32201bc73b0199 0x11643ef80a50f5a)))))) (q (q (q (q (q (w 0x11b60bf80a0819b 0x28c219ac33507a5 0x2172240c3af0e9a 0xdd2242c2b715ce) (w 0x5dc29d437591f6 0x94a0bbc7af0192 0x93a062c0c502fe 0xc941c342538302)) (q (w 0xde61bc86b08917 0x123600c80170e51 0x13ea248c2871649 0x2ab2249c8591072) (w 0x24e444e449792f2 0x1f6c3f385b48933 0x114c3e7856d0e0a 0x5d422e449d8a7a))) (q (q (w 0x103415d445d8972 0x128600d8684893f 0x1e02168c40f05a1 0x10a43e044a38326) (w 0x14444a981d6895b 0x27c25141d78a16 0xff204fc2b7004a 0x238c14a83030912)) (q (w 0xa5622982df05ae 0x245a109c2130455 0x1b5429083a50e66 0x112c1f5897a8457) (w 0xfae2ee86e7089e 0x1a603480730015 0xf2a039c1db14e5 0x62c3ff43c98792)))) (q (q (q (w 0x135c3ad89de8797 0x26d443784530956 0x81c0cd43fd85be 0x4400787288337) (w 0x104a007c48d104e 0x1db4082401186de 0x104e1f282c686df 0x17d2225c14f0c79)) (q (w 0x21921e4c3c914ce 0x113e117885d13a6 0x2bb2246c1550a8d 0x71a007c00f06f6) (w 0x68e1ab82230346 0xd5e2d880030b25 0x2c52251c3391295 0x201412844bb832a))) (q (q (w 0xacc2dd40cb8196 0x179a260ca25055a 0x2a42c982a50f86 0x14c0848105009a) (w 0x20a2263c3950022 0x12fc26344e787be 0x139c0298011072a 0x21fc4c74053829e)) (q (w 0x169c0be44bf845e 0x98e45482630206 0xf52263c4ff0925 0xe9c22a40eb81d6) (w 0x63411b832d0ad2 0x140c54780b7114a 0x1eec46088590ec2 0xdec502805f1236))))) (q (q (q (q (w 0xe0a05bc0e7119e 0x78c2a642379102 0x5bc1f841e38aa2 0x53c02f83988707) (w 0x194038800a8733 0x1c6052886480cb 0x42427380a91131 0x53c21c83950022)) (q (w 0x11d41e443d5849a 0x1d640dc800e8793 0x261c39643f19076 0x227418044398bea) (w 0x10fe21f844088ab 0x2972220c997079d 0x1102277c1cb116e 0x37c08644418f1a))) (q (q (w 0x2a406e8090821b 0x13fe0a7810b0212 0x73a19bc0c9066d 0x43c396427984f2) (w 0xb2420845058f9e 0x180c0b688b70bae 0xa1c07e8a4d0e9e 0x14f40e5823114ba)) (q (w 0x11a207ec3d907be 0x83c0d4416d8666 0xc8426188fc8397 0x13942568320841f) (w 0x14021a2c581068a 0xb8c503421b8436 0x6416442dd85ba 0x11a629486908823)))) (q (q (q (w 0x4e621284290271 0x6260e381e70311 0x16ea0e3c6db0ce5 0x9fa0f3c287051a) (w 0x1dc167831f05da 0x170c0da427f806e 0xfd409c8344863f 0xfd605d8068868b)) (q (w 0x4d61c582ed0269 0xbb60c781850369 0x109621488950271 0x29406180850e89) (w 0x38e07182e88853 0x1832174c0090d61 0xf2e16f84d30796 0x1f4c119841108a9))) (q (q (w 0xf942f385d50f46 0xbac0268a8488ab 0xb1e00c82c685d7 0x20c215dc2bb13d1) (w 0x47456144c380fe 0x3d4034411d8832 0x205437389a080d3 0x192207ac1610af6)) (q (w 0x194c328865907b6 0x1ac451b867882c3 0x141e0fd869c8a03 0x1a42234c4690d0d) (w 0x164c4c845098a56 0x151c07280db122a 0x142e18d870881b7 0x11a433985251685))))))) (q (q (q (q (q (q (w 0x17c3a044698d22 0x11a628484688a1f 0x1b603b806d0015 0x18b203bc98b0a15) (w 0x8f42aa45099412 0x178c4b6450b904a 0x116073840d008a 0x19ca2a3c2df0db9)) (q (w 0xe82022c52b008a 0x534322861b07ee 0x1b021d0c1470292 0x8a22a5c6a10036) (w 0x81c23d4229922a 0x68621981a08a9b 0x1016202840b0285 0x2a447381e104d9))) (q (q (w 0x8bc3b18241002a 0x7860ed8724802b 0x1a3a136c44908d1 0xc0a205c6950e46) (w 0x15461718433809e 0x102e316840b0d11 0x2bc1e3834b07d1 0x1ea43ab859b0c02)) (q (w 0x1b2a1a5c76900be 0x239425a43e98732 0x216c26c85430e66 0x4fc2b8856f0f16) (w 0x295c56544b5827a 0x14bc25e44d98432 0xe4219455388d2 0x2a412f81d5001e)))) (q (q (q (w 0x8bc1f88a6901ce 0x14bc2a986810d56 0x15406d400f86f6 0x36e05789270216) (w 0x3e2058531001d 0x3ac0eac52f0d0d 0xbd2007c00f0816 0x14bc35387cb0726)) (q (w 0x2740a786cb0816 0x102c297800f0d4e 0x154c225400f88d2 0xe64007840b0696) (w 0x2741f442f5801e 0x14bc00782f50d4e 0x10fa007c4690816 0xb7c01f80db0b42))) (q (q (w 0x102c0ea859b06f6 0x1a9a01fc14f001e 0x102c297803f0bc2 0xe24152403f88d2) (w 0x4406b83190bce 0x166c1ec87cb07aa 0x1a9c0a7837b0aa2 0x102c297803f0a8e)) (q (w 0xe440d400f801e 0x27fc054876f0406 0x1a2201cca6901ce 0xdb43b5400f801e) (w 0x1ed424b403f85b6 0xefc3f38903074a 0x39c4ff84450f0e 0xf7422a40db85be))))) (q (q (q (q (w 0x3c316420386b6 0x20344a08656801f 0x1a1a17ac0a5054b 0xf3c253434b90be) (w 0x42c06b80dd00aa 0x17fa06bc0af12fe 0xbd4085804f00aa 0x35e26980d704f2)) (q (w 0xd6e44584a50489 0x18941fb813911ad 0x2bc40686570d7e 0xda41bf835b014a) (w 0x134c53184af03c2 0xbf416e810a8273 0xdcc28b854308ee 0x35c269814b0992))) (q (q (w 0xd2c00786870272 0x11dc099847881af 0x9e4120851f0462 0x17942e782968267) (w 0xdcc28d85430482 0x7340a584c906da 0x4e649a84d30266 0x4e40a5c1e106b5)) (q (w 0x35c0a482f509a6 0x35e34a834b001e 0x29405789410cb1 0x10c41f386948273) (w 0x35e1a5800f01ae 0x1ea405280af0549 0x52e269814a839b 0x52425a82f5020d)))) (q (q (q (w 0x3c34a805f039a 0x14dc17841cd81ae 0x4e43d48107027a 0x17c0e683e70d5a) (w 0xd2c007843101ae 0x119434a40d783aa 0x4e606b846905f6 0x16e42f388190601)) (q (w 0x119214bc305039b 0xe42d742a585f6 0xb6c1b683028073 0x131a16ec9bb0bea) (w 0x7342a083730962 0xbc601f805f052e 0x1cb417ac3c701f1 0xf444dd8287104a))) (q (q (w 0x147416b829685fb 0x27443fe83bf083e 0x17d214bc2df01c2 0x21bc471850b0eb6) (w 0xb5e16f84530956 0xd6e234844901ad 0xe606b8039085d 0xef429189150bd1)) (q (w 0xbc429f83a512e6 0x28bc501823d0476 0x8ee05480b100be 0x2a405882ef05e1) (w 0x12ac17e42f18a1e 0x864178882302de 0x2c4054823b043a 0xe402f803f0a1e)))))) (q (q (q (q (q (w 0xd6c06b81390aca 0x4e648185f48073 0x23c426a89790be9 0x1ff43e383bf12e6) (w 0x8a211dc2df0dbe 0x240c10141038206 0x1e8c50c851f0956 0x21432382df015e)) (q (w 0x162c2d081388407 0xb7c12087a10a3e 0x9341fe82968273 0x124409c82ef01c2) (w 0x48c21880db1272 0x25e4143843881b7 0x14841d284d509ae 0x1ff43e383bf0476))) (q (q (w 0xb5c081413985be 0x10c409c80db0162 0x3c101812305be 0x1a3c01c835b01ae) (w 0x4f409f86d6801f 0x35e08581070073 0x1f3c3968911101d 0x8e4529894f13da)) (q (w 0x127206dc49105be 0x734290882d130e 0x2bc24c8a7f0bea 0x36c2f383190162) (w 0xb7c11c8a53129e 0x3c31641399272 0x4f62998686801f 0x736363852f0d49)))) (q (q (q (w 0x23c101c8570d0d 0x2cd2047c6870a6e 0x82c3874229849a 0x1f6c36b83d9068e) (w 0x10542d286170652 0x3f4416423b8a7a 0x384210822881fb 0x8a600784f30696)) (q (w 0xa1e351852f0d71 0x103c0a789d90211 0x1a5214bc0e10dba 0x8a611482d789d6) (w 0x2912178c89b0d0d 0xc3c41f42fd845e 0x175c2cc889d05c6 0xb8c41f435b8b76))) (q (q (w 0x16fa1bfc5d70b32 0x27435b435b86b6 0x11a406d84488713 0x1b7c26e809081b7) (w 0x24e4206849f147a 0x4e4136409194a6 0x1a02048c0db0122 0x12f434940db85e6)) (q (w 0x20fa1c9c46905e7 0x16ac2c685d7009e 0xd40cd43998b4e 0x14844d9847b0ffa) (w 0xb7c0bd82430a3e 0x9340ef89d4806b 0x24e407387290e8a 0x66c23d417b8922))))) (q (q (q (q (w 0x90c146851f1366 0x1541808019048a 0x624882df0002 0xd414689e51431) (w 0x5ec14a80010732 0x9b449c82df0922 0x230a000c09109e6 0x1f1c48883a5110e)) (q (w 0x27fc22287870dbe 0xd649c82df01ce 0xe941a8854d1185 0x1b7c3fe87c70a3a) (w 0x25da0bdc93905be 0x5ec07281030b22 0x24400080b1006a 0x3c04782df09e6))) (q (q (w 0x222c51740018452 0x4fc54b403582d2 0x1ea418b808f839e 0xd41718609020e) (w 0x220a048c05f05da 0x39630482410a3e 0x170c2eb8411145d 0x39439882850516)) (q (w 0xc9402f8107006a 0x1ea4047877b0ed6 0x1b8c17680e5078a 0x24402f8107006a) (w 0x13cc101805f01ae 0xd60008229001e 0x17c176813106b5 0x246415831e811f)))) (q (q (q (w 0x15ac072c3a90a45 0x8840da847508e6 0xb8c2c880050b8a 0xbb404885450462) (w 0x40e02f80b10152 0x16342e382210975 0x1d3c41f85d30bb2 0x40c3b58435152e)) (q (w 0x23c0ac80910462 0x17c17680a90162 0x22bc1d48470811f 0xb8c00282b110b6) (w 0x55a002c5450462 0xc9406e885b037e 0xd6c002876b0ef6 0xbb405480b10212))) (q (q (w 0x1eac1bf400580be 0x2c402f882b0b7e 0x122c3bd40918152 0x40c20d84230ed6) (w 0x23c002814d10b6 0x17c176809109e6 0x15ac0a088d2800b 0x146c41f84750ada)) (q (w 0x76c0df823f0bb2 0x28bc4d481b3110a 0x2c40028169017a 0x3c01a820300be) (w 0x32002c0010452 0x1e640a38ad1089a 0x4e41c3802d0712 0x13cc529840d0632)))))))) (q (q (q (q (q (q (q (w 0x8ac201836900be 0x1dac24480c1064a 0x5ea006c46905be 0x14279800d01c2) (w 0x600782290002 0x163a281df0e51 0x1172000c0010c59 0xd4436a400d88a6)) (q (w 0x145c28c847f1366 0x261c2a781730b42 0x168c002876301da 0x3e14682df045e) (w 0xb629e83ed0ea9 0x8bc00783bf0a9d 0xe41e0400f85be 0x3f44a288b91312))) (q (q (w 0xd621d840d1326 0xe621d80fd0b7d 0x13bc02e82ed0e59 0x1272047c94f042a) (w 0xe4047816f149a 0x294c11c894f0bca 0x1d6c4e2403985be 0x176416f8597033a)) (q (w 0xf7c484408f8b82 0x1f42047c08f06e2 0xf8c0d08227032a 0x12444168a4d07be) (w 0x17410a409185be 0xe4006838d005a 0xb7c5298239129e 0xe62f580e4801b)))) (q (q (q (w 0x902058c415021d 0x20a05ec231050a 0x2f42e085bf080e 0x20e0578155091a) (w 0x2bc492802f0215 0x3761c0821a805f 0x1962058c4db0161 0x25434240e58e72)) (q (w 0x1a72076c687012b 0x11241a540fd8012 0x2c4041410388d2 0x7840418278821f) (w 0x137c269865b002a 0x135c06e4015845e 0x36410889e90b76 0x2f4002810b06de))) (q (q (w 0x2bc4938155005e 0x1403880e4800b 0x113a002c52f002a 0x114c0dd81750786) (w 0x53c2a58211061e 0x14bc002868f126a 0x2bc0a5810e800b 0xbe29b8644802b)) (q (w 0x2940a580b10265 0x134c00a802f0e72 0x560008103000a 0x169418483e10bcd) (w 0x22240fc8155107a 0x6c345845302aa 0x22ec30b40718d1e 0x2a7413f806d06a6))))) (q (q (q (q (w 0x1a3c17c8071005e 0x40c0028685002a 0xc9a002c2030002 0x105430b801100ea) (w 0x1a1a00ac14f0b4a 0x16234809d000a 0x540578aa5021d 0x170a00ac103000a)) (q (w 0x26344f881850462 0x15dc43c84671452 0x26a44b08885065a 0x1a2c0b7892f08a6) (w 0x5434786850036 0x80c0008103000a 0x12f2002c469013a 0x40028469012a))) (q (q (w 0x5629782d8800b 0x1cb2002c0050d25 0x13243da84e7072a 0x8ec0a781310022) (w 0x4610180050a7a 0x4400280010459 0xbe00d868e8023 0xe144f6804b037d)) (q (w 0x1fcc28284ff0632 0x185c098839507be 0x293c0a785a5082a 0x400280110a7a) (w 0x1bbc20440118406 0x1c60ee89808097 0x4002822d0021 0x1d600486868023)))) (q (q (q (w 0x20e000801101d9 0x119455f89310cf5 0xcac11280a510c2 0x166439682e70066) (w 0x17042df89890c1e 0xae44e8804b0a9e 0x148428e83a70562 0x28043f784211396)) (q (w 0x11a417780e10a7a 0x116416089f48067 0x25625580a5076a 0x29404a89430d15) (w 0xaf402582ba812b 0x534262830d0806 0xfdc04a8105020e 0x38455c86850c8e))) (q (q (w 0x207204ac42f0d12 0x1f6453440af81c2 0x53415e89e88163 0x2f656f89b9028a) (w 0x261c1df8a930791 0x2a44ea87b50966 0x2bc0588445017a 0x7f445a84090566)) (q (w 0x38404a822f13fe 0x117417e40959572 0x1114342801b0d16 0xacc05780b1017a) (w 0x27fc0fe88b50812 0x2543478a8b045e 0x404180e10066 0x23ca008c011000a)))))) (q (q (q (q (q (w 0xbe400d89ad11c2 0x403a86848067 0xe1402c84fe80eb 0x16941ef83d9082a) (w 0x1a240298617068e 0x1403a80110002 0xbac11e8a3480a7 0xb9c53b822503d6)) (q (w 0x26242ef85990c1e 0x274427c85bf0b82 0x1bbc1d382b10572 0x108417789d70096) (w 0x14f40708a010fde 0x14c00880050002 0x14e2bd88e88097 0x132c30e86950c8e))) (q (q (w 0x5bc3e9868f01c2 0x193c029862080b3 0x132c01786c10d7a 0x1a1402c80e11572) (w 0x14008804b0106 0xfdc48e402f8002 0x174455c868b0c8e 0xbc0418011000a)) (q (w 0xe0a008c0010d0a 0xbe0b787931122 0x14000822d0d11 0x631680830022) (w 0x27459487d50d25 0x1659f84690696 0x408983f5022d 0x12e21480008023)))) (q (q (q (w 0x11bc002c0050d19 0x6ac488820c80a7 0x8bc0cb820503fe 0x183c4bc84e280b3) (w 0x17043e383bf155a 0x3c437a841f0832 0x407f800f03fa 0xb7c3db82df00b2)) (q (w 0x27434980050d0a 0xca2007c68708d2 0x233c17283190a32 0x3c43dc85c1077a) (w 0xf0c22e81fd081e 0x417d83ab08a6 0xb0408f4059800a 0x191c1f586af0af6))) (q (q (w 0x1d617d83ab157a 0x1d1c4d380ab13a9 0x11740fe80f100ea 0x8bc34a83ab08a6) (w 0x1a24002800105f6 0x274349800f00b2 0x42007c68708d2 0x46000837500d2)) (q (w 0x1f54007c00f1515 0x204c06d40598ce6 0x166234800f00b2 0x407b890b0d09) (w 0x8e456a802280d3 0x10844a786f707ba 0x9543428abd05be 0x3dc008815d010a))))) (q (q (q (q (w 0x1403486890002 0x1072008c059001e 0x45405d83ad0312 0x1a3c17c80070be6) (w 0x3dc12a84210fe6 0x3c002807f0042 0x164000801100a6 0x1a1c234809d0d26)) (q (w 0x1b84003c857000b 0x5cc2c9400f8ce6 0x1f3c074898f0bce 0x20f44ed81b909ba) (w 0x105442681310dda 0x24fc3238563056e 0x8bc26f800f0d26 0x14c000868d0ce6))) (q (q (w 0xfdc042400f800e 0x14f402583af0492 0x19c06a868e8023 0x203405287450506) (w 0x19cc34480110d26 0x141db800f0696 0x160028537000e 0x143468a150ce5)) (q (w 0x140e3868c800f 0x14dc1db82030a66 0x1b84008c393001f 0x3e00786868047) (w 0x1a54078852d000d 0x2d2003c023001e 0x148411982c51542 0x5bc3a785fb048a)))) (q (q (q (w 0x8e002800101fe 0x1a22003c0070ce5 0x12fa025c001141e 0xacc0258747033e) (w 0x8bc07986f503fa 0x440028007001e 0xa3c15540078ce6 0x3fc2c988368097)) (q (w 0xf6417040538002 0xd401680411302 0x10ec29e8005001a 0x13e429089f6805b) (w 0x118430385bb09c2 0xac43ed8959001a 0x23a006c0050dae 0x81c048852109f2))) (q (q (w 0x11842f340358fa2 0xf7c4db82df05b6 0xda020ca7507ae 0x201bc2cf00de) (w 0x202cc3f7129a 0x103c4c140678746 0x1034194802c80d3 0x3c00382550a7a)) (q (w 0x28f2037c695005b 0x3fc36f86d5006a 0xd600780050002 0x115c01a84eb00dd) (w 0x3c0088067081e 0x103c02040358d12 0x14049800704aa 0xdec0088041801e))))))) (q (q (q (q (q (q (w 0x30c344803500ce 0x23442fc40358002 0xeac30e802f02a2 0x3c20780050002) (w 0x3c04e86930186 0xb82033c00108d2 0x280c3cf8afd042e 0xdf402e82c30126)) (q (w 0x95430e868b0ff2 0x1a4c002800f000e 0x11a4007809d00ce 0x44401b85f280df) (w 0x56c061868500f6 0x1d60008007006f 0x79c275818f1011 0x3c011840f0aba))) (q (q (w 0x15c3448693000a 0x5bc34a8a4d036e 0x274349868b005a 0x22c0028469001e) (w 0x1a2401a806f00ea 0x401b80668047 0x104349402d800e 0x30c011802d06f6)) (q (w 0x3c0008689013a 0x191c02c864708d2 0xa3c01783aa8047 0x8c00280010022) (w 0x63c23d402d801e 0x2c2c34682df011e 0x20b4038802d0d1e 0x1d0c28b89c70952)))) (q (q (q (w 0x1e4c34587d702ce 0x48c042868907c6 0x27434980050046 0x14a017c469001e) (w 0x12c44e78219162a 0xbc1bd804b086e 0xcbc4e380b30156 0x14349808507c6)) (q (w 0x1a240118123013a 0xbe0168469001e 0x1c12a84210019 0x36008802d001e) (w 0xc0429082c11279 0x3c01682df0daa 0x1a5201ac023051e 0x1c6c223400d801a))) (q (q (w 0xb041b48403127a 0x1741808303006a 0x14346861d05be 0xa3c007802d005e) (w 0x15ec07a852d0046 0x44000802f001a 0xa9401640018d1e 0x2cf4234800f0002)) (q (w 0x2b643234001800e 0xf5c49f8695000b 0x429786930c2a 0x604381824e800f) (w 0x1a22006c0010192 0x434982a7000e 0x15d2007c2f3000f 0xc2c347868907b6))))) (q (q (q (q (w 0x1a14243880d02ee 0x1c00786870d22 0x406486930042 0xb342418334800f) (w 0x294498400f8002 0x1e003862c8023 0x80c1a288970d11 0x134c2424021813a)) (q (w 0x1a4c010885f0d1e 0x1a4c04e8203000e 0x8634984bd1136 0x604166834f08d5) (w 0x8434840238002 0x1452016c5290043 0x1240e2402f8002 0xd63cd83030316))) (q (q (w 0xc541b1857d0a75 0x91c4ad40418002 0x126000880d03ee 0x418a81810ea1) (w 0x9dc16f87708097 0x1d5c3614053881a 0x10340b0815500a6 0x140435940538aca)) (q (w 0x12c295868500a6 0x149c1b180410546 0x1240168687000e 0x14e00086930042) (w 0x191202bc001090d 0xf4c0178369085a 0x14ac0008675059a 0x141a017c48f081a)))) (q (q (q (w 0xbc57f849504d2 0x42068457091e 0x39c2ca8622805f 0x14ac5a6867d00a2) (w 0x1a6c166849507a6 0xbe0008527005e 0x1440c985f70c3d 0xf4c2958b4d0cf2)) (q (w 0x1a6435882cd092a 0x124293802f0d66 0x1dd41bc402f8002 0x149c0298057005e) (w 0x1240168687000e 0x1b1a017c6930042 0x1494350852b0f1e 0x6e293801b0082))) (q (q (w 0x189a020c04b12dd 0x149402887fb143a 0xb3424a83d3169a 0x6c0c986850002) (w 0x149434140418082 0x1044f5404b8a56 0xdec01a40418096 0xd8c18a85250d9a)) (q (w 0xb7c00d87cd0302 0xbc020804b0002 0xb43438693000e 0x149435c40078042) (w 0x1a4c0178049000e 0x8401789eb0042 0x6e1aa8688800f 0x26a010c00d0c59)))))) (q (q (q (q (q (w 0x25ec1e9402d8002 0x4166834f0b3a 0xd63708006805f 0x1c1c212809f0d19) (w 0xd434386890a66 0x18b44e580010042 0x5b4251846a8043 0x60400385490666)) (q (w 0x86424940418002 0x25ac27540498a06 0xe8c34a804b81e2 0x18b400680210406) (w 0xf040c88776801b 0x3c420782d1119e 0x107c20c8aac8043 0xefc1e082b30656))) (q (q (w 0x146078879d05fe 0x12c41f288670091 0x9740c685cc8093 0xacc2e0405384c2) (w 0xc642f28053055a 0xe941ee811c80a7 0xb6c024805280b3 0x126078885900a2)) (q (w 0x72410e84b311a9 0xdb42de80530c0a 0x3c402c804906e6 0x14605f824e8093) (w 0xd610180350d11 0x1d4202ec4a10d1d 0x60422b86850e26 0x287c4ca40678002)))) (q (q (q (w 0x2d3c0568109014e 0x40738155091a 0x19c14b800c80df 0x1a9a01ac689006a) (w 0x852033c4a101fa 0x108c20d8475129e 0x1b64242858f04de 0x80c343885f00e3)) (q (w 0xd4033843108ae 0x1a72033c007001a 0x191a03ac4a1005e 0x2940678adf0256) (w 0x1fdc51a828304a2 0x264346816d0952 0x1ee0008181000e 0x14b42bd81af0d19))) (q (q (w 0x1a3c03a807b0d2a 0x19e01a800d00ce 0xd2c21883e7000d 0x17d40f140758406) (w 0x24441d284d5155a 0x1ff41ac83bf12f2 0x187203dc2df024a 0x7b40d381c300ca)) (q (w 0xb0426681830fca 0x1041cf83390e42 0x1c2a4833302da 0x10600084f30302) (w 0x432032c07b0d19 0xefc4bc83a50626 0x39c16f89390ffa 0x1a1402080650d1a))))) (q (q (q (q (w 0x19c017807501ce 0x1c22b80350862 0x4028402f801a 0x1061988650806b) (w 0xe2028ca170d35 0x1b5c27086050bda 0x73429e8669101e 0x96412b8193031a)) (q (w 0x1ea4084809704c6 0x21c201cc00100be 0x1fac50682ed03b2 0x1ac2032c05f0326) (w 0x174003845700e2 0x5f408d82c880cf 0x23446080190656 0x64c3f58a0d00ca))) (q (q (w 0x104000853d00be 0x17401c889700ce 0x1060008457000e 0x1040e681930739) (w 0x80a020c05d00be 0x1040a9868d00ca 0x17400384570072 0xba40284039827a)) (q (w 0xe444b80df07ce 0x176c0714041800e 0x262428f85b704be 0x13f423e84790966) (w 0x1b9426982af056a 0xe402086a50326 0x14cc020c203000e 0x1524007869680a3)))) (q (q (q (w 0x104003803909e6 0xbc028800d005e 0x106c3854041801a 0x35c41d8401046a) (w 0xadc0a4885d0db2 0x210c000853d09b2 0x17c29e83050cd2 0xbc01c8041000e)) (q (w 0x2b3201cc203001a 0x1fda020c5f50656 0x272c01c405187ca 0x1743e682d680cb) (w 0x1940068039005e 0x514000877c80bb 0x168c4cc89bf04c2 0x1a12032c0e70326))) (q (q (w 0x194007c68d001e 0x19627980070a92 0x284c57c83e5153d 0xb940a482ef1002) (w 0x26fc12f84d7046a 0x39c0c9875d0646 0x13cc2a4800e80cf 0xe4003806500ce)) (q (w 0x3e017805d001a 0x16e41eb84b104f9 0xb0400b83b50432 0xdec4138859016e) (w 0x17c07388cf00de 0x2814052803f0f9a 0x78c02940178002 0xef2020c3050082))))))))) (q (q (q (q (q (q (q (w 0x14e28c86eb0282 0x42401f82ef0082 0x5c073800700be 0xbc01c805d001e) (w 0x5e22b8007001a 0x219c2d5845f02f9 0x2b409488531066 0x28140848017014e)) (q (w 0x174007805f1236 0x1c22b803901ce 0x36000802f001a 0x34339400f85e2) (w 0xf5c37b8694801b 0xf3414186150a62 0x3400bc62d0002 0x2aec324402f800e))) (q (q (w 0x7a401e40398d2e 0x69413281c1038a 0x14dc343403d8002 0x10655d8652807f) (w 0x19441e585310cb1 0x10455d800104ca 0x33c0528039007e 0x14d429b802304a6)) (q (w 0x2c01e831d000e 0x92c13282a9006a 0x72003c0010302 0x2aea00ec6850002) (w 0x7432386850022 0xa5c008c00f005e 0x1ef200ec02f001e 0x1a3434480c107ee)))) (q (q (q (w 0xe5c0008535019e 0x1c008801d00be 0x1e017800f001a 0x1a32006c0010661) (w 0x159c12d400f8f9a 0x93a008c51b14da 0x4518401d8002 0xbe00082508047)) (q (w 0x91a01ac001019d 0x406840398002 0x1060008292807b 0xa6a02ec00102f1) (w 0x430a40658002 0x1be000827280cf 0x144a038c00109e1 0x414f40758002))) (q (q (w 0x21600082a08107 0x182a045c0010675 0x414c408d8002 0x24600080a2811f) (w 0xd02049c0010cd9 0x42e440958002 0x2660008270812f 0x1c3204dc0010e01)) (q (w 0x432140a38002 0x2ae00088ee8153 0xd82057c0010fc1 0x448240b18002) (w 0x28600080a08167 0x1c9a05ac0010e41 0x439740b78002 0x2f600082a68177))))) (q (q (q (q (w 0x32205fc0010e0d 0x413340c18002 0x32600082688187 0xea067c0010f5d) (w 0x40b1403b8002 0x9e000802681a3 0x1c0a06ac00106c5 0x405c40d78002)) (q (w 0x366000817e8173 0x7d206dc00104c9 0x40bb40dd8002 0x39600083cc81c7) (w 0x1202062c0010189 0x423640e98002 0x32e00080ca81db 0x27a000c001066d))) (q (q (w 0x22c4012409f8dd2 0x64c008856f04c2 0x87410c85be8023 0x72c0e88088804b) (w 0x1ac02381650352 0x61c05a404781a6 0x24409081d30502 0x11a035c00700ce)) (q (w 0x2c07d82f706ca 0x304046838b00d6 0xe440eb40018002 0x155c2ac816509da) (w 0x31408c808500ca 0x30409a88cb018e 0x11e00380670f2e 0x9c08c839102c9)))) (q (q (q (w 0x232c4a98023018e 0xfbc3cb80470002 0x600380c100ce 0x9e33982b70021) (w 0x14cc01386e10cf9 0x35c1ff8693004f 0xf5c466404780ce 0x18b4023856300ce)) (q (w 0x31409b8118808f 0x30409a88cb018e 0x9c00380670e76 0x19c1eb8693000a) (w 0x24fc2998000800b 0x1a3c023862d000a 0x19ca000c6890d0e 0x1a240008005912e))) (q (q (w 0xf406c801c8003 0x601f8000803b 0x15bc21e84f50f05 0x158c20a884d056e) (w 0x1a4c49f80070d16 0x19c1eb868b1446 0x1c31680750582 0x1a2400286890ce6)) (q (w 0x634385370002 0x2002c8e30bcd 0x18da000c6870a52 0x9e0038635105e) (w 0x201ec0070d15 0x23a023c69307f6 0x1f5400040658346 0x1124348406b808e)))))) (q (q (q (q (q (w 0x3b42f980dc8113 0x19cc55f890b0d0a 0x4023806f0c5a 0x88c286409180d6) (w 0x134401a808f0106 0x8043ed82f90c8e 0x1524206890b0d0a 0x455f800701b6)) (q (w 0x24403586730d1e 0x159402385490b0e 0x8c2ab80668123 0x1a3a04cc31b0132) (w 0x2d6048869300ae 0x1cec19e838b0051 0x2ec04188cb0446 0x1c00e8035011e))) (q (q (w 0x742b1899c803b 0x4188862d0152 0x38a014c54901aa 0xa431c80770b12) (w 0x2d42a480910aca 0xc4406a801c8053 0x4014868f0f12 0x7605a85490122)) (q (w 0x284041802b030d 0xf5c03586730186 0xb43ed820b0166 0x103431680c10dae) (w 0x1c0238001003a 0xa41f980ae8053 0xa60238001081a 0x61a015c0cf0045)))) (q (q (q (w 0xac016c1ef011a 0xae00380c10126 0x1a3401589b10d09 0x1de003868b0a4e) (w 0x18b429380450d19 0xa400e800100ee 0xdec01b861c803b 0x191c1a486730c5a)) (q (w 0xca4396845b00e6 0x82c4318671152e 0x10344f986d70fb6 0x26aa014c4ab0a7a) (w 0x2a5c194872d137a 0x1f6c10588630ce2 0x14f420689f30dae 0xf201bc03d0956))) (q (q (w 0x403580370052 0x262014c047003a 0x18b400d80c101aa 0x7427980010d26) (w 0x1a3201bc0290a4e 0x401b80e700fa 0xde0148527003a 0x149c00e88dd0079)) (q (w 0x7ea01bc0370052 0x1a3420686730192 0x7400080370a4e 0x38c31740378052) (w 0x11606a853b0636 0xbec1ed80e30c6d 0xb401140478a4e 0x33c06080e301a2))))) (q (q (q (q (w 0x149c0238045004e 0x35429d4027800e 0x1a3400d848f0636 0xa42938001004e) (w 0x13cc01b85490b12 0x14ac3398565003a 0x78a000c6890052 0x16ec2f3816b1122)) (q (w 0x7600480008037 0x9e06a83110a75 0x2e419089470015 0x139406b8417018a) (w 0xb4c396400b8b02 0x15641c78ae08053 0xb6042858107f2 0x88c01684ad041d))) (q (q (w 0x4272800b010a 0x2c008885e8017 0x2b4429b8673056e 0x3a2005c0010d26) (w 0x2c29e806f0182 0x2c04f885e8023 0x226c343868f0022 0x2aa005c62d0d0e)) (q (w 0x16641d885ab0582 0x20ec28f80a500be 0x267c45684f70212 0x51c3c680df056e) (w 0x1a140008ad108a2 0x4600e803d0016 0x8d44d580291171 0x108c20d82070a3e)))) (q (q (q (w 0x121436c858f133e 0x191a00ec53d007a 0x740054029801a 0x1a3c343889b0022) (w 0x4602b86908017 0x18b200ec583004d 0x9e0008693017a 0x1a4c060853d01d1)) (q (w 0x2c31683b7097a 0x1412016c69100de 0x2c21082ef10b6 0x114c16982391356) (w 0xde005803d0a7a 0x274442d89590699 0x116005842113ae 0x2804022851d1355))) (q (q (w 0xde01e800b006e 0xb6016800b0112 0x142022c0890015 0x1f543394047896e) (w 0x15e022800b00a3 0x1ae22989ab0939 0x25a40b88b230365 0x3bc4d585bf0b32)) (q (w 0xeec1e0851d074e 0x164035870f1312 0x10844ac885b0fb6 0xf4005804704aa) (w 0x402b85090c8e 0x61a016c045005a 0x4ec065802f03e2 0xb2023c007006a))))))) (q (q (q (q (q (q (w 0x74016c045006e 0xac316401d8002 0xac40486848057 0xc2c0c9800b007a) (w 0xae339801d005a 0x1a34339871f0fb9 0xf41cd849b0022 0x742c185390a4e)) (q (w 0x460038001005a 0x1dca007c527001d 0x1a1402f800f0742 0x4016800b0022) (w 0xb4295802b003a 0x1214013400b8d1e 0xd2c339800b09a6 0x116c014400f807e))) (q (q (w 0x3c00580010d16 0x46224800f800e 0x760088051001d 0x36c01180350c8d) (w 0x12ac51a828308b6 0x74008800b007a 0xae072862c804f 0xbc0af81671041)) (q (w 0x2c0008035008e 0x7422d802b0c8e 0x243c1eb88630506 0x2c0088027007a) (w 0x3e3ea800e8023 0x20342bf80391621 0x7da00ec00104ea 0x4349869101aa)))) (q (q (q (w 0x9e339800f0022 0x20340fb80c10039 0x4400086930d22 0x3e339800f004e) (w 0x2008c0110d21 0x3c00880c9111e 0xa0c5a880708003 0x12ac007801110c6)) (q (w 0x1c000800b0d16 0x600885270d1a 0x26a005c0d70985 0x4dc011400f81ae) (w 0xd406b800b00ce 0x50c20288fe8017 0xc844bd89548023 0x1b40438984803b))) (q (q (w 0x247c1fb88550412 0xb044764023806a 0x1c01a83b30116 0x1fc104801c804f) (w 0x7605f80c106be 0x2212016c0010d29 0x12ac48c886f058e 0x1a1400587b0806f)) (q (w 0x14bc3438089003e 0xa5c037400b805a 0x19403c8068803f 0x238c2028a2c8073) (w 0x18b401c868d08a6 0x1a2c347852f0d0e 0x7c14b80070002 0x14bc34380890ce6))))) (q (q (q (q (w 0xdc4202401f805a 0x14b449188f70d1a 0x238c1b580108073 0x13ac000845300c2) (w 0x1c345852f0d0e 0x7c32389c30072 0x1a1c339868b0112 0x1c000802d0a5e)) (q (w 0xb1400988268023 0x19cc34584ab1466 0x224003852f0d0e 0x14bc00580110d0e) (w 0x1b4165400b805a 0x109c22183210146 0xcc17c83eb0856 0x1a3c34486850af6))) (q (q (w 0x14bc343809d0016 0x6bc2754011805a 0x1b7a00fc6730c5a 0x1643468143083e) (w 0x1874296808101e2 0x7c07a8a090c8e 0x19cc34580890af6 0x14bc34386890d1e)) (q (w 0x440038001005a 0x1a32008c6910016 0xed41af82c1111a 0x1a2c01a83f70046) (w 0x20cc01d401f800e 0x8c1ee84128047 0x246457588850032 0x66255845310de)))) (q (q (q (w 0x4bc2d3805d1049 0xc422c858d0522 0x42427b80a5014e 0x1bc07384ab15be) (w 0x1c345806f0292 0x74058868c8047 0x76003868b0182 0x29404a812f08b1)) (q (w 0x167c2d680028067 0xc4009806313d2 0xcc56f89b902a6 0x8c00e862d0032) (w 0x1a14255801f0c8e 0x1a1c339868b0112 0x14bc008800b0d12 0x1a1a001c007005a))) (q (q (w 0x14fc3d940138112 0x7cc13d80408033 0x172c2f382c31146 0x13c07c8357083e) (w 0xbbc07384ab00aa 0x14c3d9401d80de 0xbbc00e810905ba 0x39c345812300f6)) (q (w 0x1c297868700de 0x107c28f8004803b 0x22742d980f91292 0x1e3422084f7014e) (w 0x52455d8059021a 0x16323819901ce 0x14bc343806f003a 0x3a00ec0070d16)))))) (q (q (q (q (q (w 0xb72007c0c1024e 0x1f9402d82c505ea 0x18740af8026803f 0xd41fb8095003e) (w 0x3c31684ab0246 0x1a24345852f0d0e 0x39c002800705f6 0x22400e800f0c5a)) (q (w 0x2c34386730d16 0x44001802d0a5e 0xa245434003800e 0x2e1ee8018800b) (w 0xd7401685310005 0x410140038002 0xb42928089001f 0xc0c982d08023))) (q (q (w 0x62c1684019801e 0x6f4190868d04d6 0x64342803510aa 0x66347862d001e) (w 0x4400c88f9001d 0xb429886730d12 0x25ec2fe886c8023 0x660ae80bf016e)) (q (w 0xc1c288821306cd 0x238415f8075099e 0x15ec07a810109d2 0x2dc190842b12f6) (w 0x760038003017e 0x440ea809d0d1e 0xb42988685005a 0x304406801c803f)))) (q (q (q (w 0x1a1429286c90a62 0x18b40168011003e 0x14e411680888023 0x11a4344801110f6) (w 0x7940968554803b 0x12e40b582911142 0x1c001868b0982 0x191c05389130ce6)) (q (w 0x34021810509ee 0x2242bd83eb028e 0x1a1c00180090a4a 0x2401680110d1e) (w 0x23cc1d74009803a 0xb429880088023 0x1c04540098d0a 0x147451f801a803b))) (q (q (w 0x288415682db0a32 0x233c4be83c1077a 0xb44078840f031a 0x27434980031236) (w 0xb402582028037 0x14c400080030ce6 0xa1a004c009005a 0x8e000801f90f6)) (q (w 0x1a2433880370041 0x1a1c04e86930956 0x1a2c004802d0a5e 0x1c00186910ce6) (w 0x8642a080968043 0x1d843d98555043a 0x12ac010837707be 0x24344809d0d26))))) (q (q (q (q (w 0xb429786870d16 0xb5400380030d22 0x14bc343809d0d26 0x863448691005a) (w 0x191c0158035024d 0x9e003868b0012 0x20940b380a10c59 0x12ac010802707c6)) (q (w 0x24344809d0d26 0xb429786870d16 0x1a2a010c0070d22 0x14bc34386890036) (w 0x1c010802d0d22 0x6c00b86728037 0x14bc343809d0d26 0x18b200bc691005a))) (q (q (w 0x118a00cc02d0032 0x11bc446884b035a 0x6e003800309e6 0x20e42f8823709f5) (w 0x12ac10c821f004a 0xba010c0030002 0x20e40c681b102ce 0xd0c00d8021067e)) (q (w 0x444bd82830522 0x10c406080bf019a 0x1a1400c8647000a 0x1a2c00484ab002e) (w 0x14bc343809d0d26 0x40018691005a 0x72008c62d000e 0x18b40668abd0506)))) (q (q (q (w 0x1a2c004864707ee 0xbec4d78049000e 0x5c04e86930022 0x24016852f0d0e) (w 0x4001868b0d22 0x46016865d000e 0x5e00880890045 0x66000801f0021)) (q (w 0x2bbc28188811421 0x3ac008401b8956 0x5e00c80170d12 0x13458140198052) (w 0xa7400d80ad014e 0x3840058abb0996 0x191c00184ab000a 0x24008868b001a))) (q (w 0x5c21880150026 0xee40008007001e 0xc00780190022 0x106ba) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742721 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),Z2379,Z3810⟩,⟨Z262,(R u85 Z1481 85),Z2674,Z4063⟩,⟨Z566,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z566⟩,⟨Z924,Z2031,Z3304,Z924⟩⟩,⟨⟨(R u65 Z66 65),(R Z1206 u32 32),(R u15 Z2401 15),Z3910⟩,⟨(R u65 Z437 65),Z1544,Z2693,Z4113⟩,⟨(R (R Z668 u69 69) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2928 57),(R (R Z668 u69 69) u79 79)⟩,⟨Z967,Z2057,Z3352,Z967⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z497,Z1712,Z2790,Z4147⟩,⟨(R u15 Z734 15),(R u101 Z1941 101),(R u57 Z3112 57),(R u15 Z734 15)⟩,⟨Z1037,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525,Z1037⟩⟩,⟨⟨Z162,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4025⟩,⟨(R u15 Z519 15),Z1774,(R Z2829 u53 53),(R u15 Z519 15)⟩,⟨Z821,(R u101 Z1997 101),(R (R Z3209 u122 122) u125 125),Z821⟩,⟨(R u21 Z1083 21),Z2344,Z3651,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R u15 Z2386 15),Z3822⟩,⟨Z333,Z1510,Z2679,(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1848,Z2903,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z934 u81 81),Z2042,(R Z3314 u96 96),(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1221,Z2413,Z3918⟩,⟨Z462,(R Z1550 u96 96),Z2753,Z4130⟩,⟨Z684,(R u37 Z1908 37),(R u123 (R u121 Z3028 121) 123),Z684⟩,⟨(R Z984 u81 81),(R (R Z2086 u33 33) u42 42),Z3491,(R Z984 u81 81)⟩⟩,⟨⟨Z141,Z1328,(R Z2483 u108 108),Z3949⟩,⟨(R u106 Z501 106),(R (R Z1737 u33 33) u42 42),Z2797,Z4162⟩,⟨(R u15 Z778 15),(R u37 Z1961 37),Z3158,(R u15 Z778 15)⟩,⟨(R u21 Z1044 21),(R u37 Z2281 37),Z3598,(R u21 Z1044 21)⟩⟩,⟨⟨Z175,Z1424,(R (R Z2589 u113 113) u122 122),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u15 Z524 15),(R Z1787 u33 33),Z2840,(R u15 Z524 15)⟩,⟨Z894,Z2011,Z3231,Z894⟩,⟨(R u85 Z1104 85),(R Z2354 u42 42),Z3666,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2390,Z3854⟩,⟨Z402,Z1520,Z2685,(R (R Z4076 u32 32) u96 96)⟩,⟨(R Z613 u108 108),(R Z1868 u108 108),Z2909,(R Z613 u108 108)⟩,⟨Z944,Z2047,Z3319,Z944⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2435,Z3930⟩,⟨Z473,(R u15 Z1569 15),Z2767,Z4134⟩,⟨(R Z692 u142 142),(R Z1931 u166 166),(R u123 (R u121 Z3038 121) 123),(R Z692 u142 142)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3501,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z151,(R (R Z1339 u89 89) u122 122),(R Z2487 u108 108),Z3954⟩,⟨(R u106 Z505 106),Z1754,Z2806,Z4166⟩,⟨(R u15 Z786 15),(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u15 Z786 15)⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z3613,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,Z1436,Z2606,Z4049⟩,⟨(R u15 Z531 15),Z1798,(R Z2858 u117 117),(R u15 Z531 15)⟩,⟨Z899,Z2022,(R (R (R Z3236 u59 59) u64 64) u191 191),Z899⟩,⟨(R u85 Z1108 85),(R u106 Z2362 106),Z3694,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1189,(R u15 Z2395 15),Z3896⟩,⟨(R u1 Z414 1),Z1532,Z2689,Z4105⟩,⟨(R Z617 u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2924 57),(R Z617 u108 108)⟩,⟨Z956,Z2051,Z3325,Z956⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R Z2457 u44 44) u176 176),Z3936⟩,⟨Z488,(R u15 Z1573 15),Z2771,Z4140⟩,⟨Z715,(R u101 Z1937 101),Z3052,Z715⟩,⟨Z1027,Z2185,Z3519,Z1027⟩⟩,⟨⟨Z158,Z1358,Z2560,Z3960⟩,⟨Z515,Z1765,Z2814,Z515⟩,⟨Z795,(R u101 Z1986 101),Z3204,Z795⟩,⟨(R u21 Z1077 21),Z2332,Z3641,(R u21 Z1077 21)⟩⟩,⟨⟨Z184,(R u21 Z1449 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4056⟩,⟨Z546,(R Z1817 u97 97),Z2875,Z546⟩,⟨(R Z904 u17 17),Z2026,Z3293,(R Z904 u17 17)⟩,⟨(R u85 Z1112 85),Z2369,Z3756,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2382,Z3816⟩,⟨Z264,Z1500,Z2676,Z4064⟩,⟨Z567,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z567⟩,⟨Z929,Z2033,Z3307,Z929⟩⟩,⟨⟨(R u65 Z67 65),Z1215,(R u15 Z2402 15),Z3911⟩,⟨(R (R Z455 u89 89) u105 105),Z1545,Z2695,Z4124⟩,⟨Z671,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z671⟩,⟨Z969,Z2061,Z3412,Z969⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2465,Z3944⟩,⟨(R u106 Z498 106),Z1724,Z2793,Z4150⟩,⟨(R u15 Z736 15),Z1958,(R u57 Z3117 57),(R u15 Z736 15)⟩,⟨Z1038,(R u123 Z2215 123),Z3545,Z1038⟩⟩,⟨⟨Z164,(R Z1388 u89 89),Z2579,Z4032⟩,⟨Z520,Z1775,(R Z2830 u53 53),Z520⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1998 101),(R Z3210 u122 122),(R (R Z824 u79 79) u96 96)⟩,⟨(R u21 Z1085 21),Z2345,Z3661,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1144 21),Z2387,Z3823⟩,⟨Z353,Z1517,Z2680,(R (R Z4071 u32 32) u96 96)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1851,Z2906,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z936,Z2043,(R Z3315 u96 96),Z936⟩⟩,⟨⟨(R u65 Z71 65),(R Z1229 u96 96),Z2416,Z3924⟩,⟨Z465,Z1553,Z2764,Z4131⟩,⟨Z687,(R u37 Z1910 37),(R u123 (R u121 Z3029 121) 123),Z687⟩,⟨(R Z988 u81 81),(R u106 Z2161 106),Z3495,(R Z988 u81 81)⟩⟩,⟨⟨Z146,(R (R Z1336 u89 89) u122 122),(R Z2484 u108 108),Z3951⟩,⟨Z502,(R u106 Z1749 106),(R Z2802 u117 117),Z4163⟩,⟨(R u15 Z781 15),(R u37 Z1969 37),Z3178,(R u15 Z781 15)⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3601,(R u21 Z1046 21)⟩⟩,⟨⟨Z176,Z1428,(R (R Z2591 u113 113) u122 122),Z4041⟩,⟨(R u15 Z525 15),(R Z1788 u33 33),Z2841,(R u15 Z525 15)⟩,⟨Z896,Z2016,(R (R (R Z3232 u59 59) u64 64) u191 191),Z896⟩,⟨(R u85 Z1105 85),(R u106 Z2356 106),Z3668,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1158 85),(R u15 Z2391 15),Z3866⟩,⟨Z404,(R Z1521 u32 32),Z2686,(R (R Z4077 u32 32) u96 96)⟩,⟨(R Z614 u108 108),(R Z1869 u108 108),Z2910,(R Z614 u108 108)⟩,⟨Z945,Z2048,Z3321,Z945⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2437,Z3931⟩,⟨Z476,(R u15 Z1570 15),Z2768,Z4137⟩,⟨Z698,(R u101 Z1933 101),(R u123 (R u121 Z3039 121) 123),Z698⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3505,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R Z1340 u122 122),(R u57 Z2490 57),Z3957⟩,⟨Z506,(R u106 Z1755 106),Z2811,Z4167⟩,⟨Z788,(R u37 Z1974 37),(R (R Z3183 u58 58) u190 190),Z788⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3632,(R u85 Z1062 85)⟩⟩,⟨⟨Z181,Z1440,Z2610,(R (R Z4050 u32 32) u96 96)⟩,⟨Z532,Z1800,Z2859,Z532⟩,⟨Z900,Z2023,(R Z3261 u125 125),Z900⟩,⟨(R u85 Z1109 85),(R u106 Z2366 106),Z3703,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1192,(R u15 Z2398 15),Z3902⟩,⟨(R u1 Z420 1),Z1533,Z2690,Z4107⟩,⟨(R u15 Z619 15),(R u101 Z1889 101),(R u57 Z2925 57),(R u15 Z619 15)⟩,⟨(R Z957 u17 17),Z2054,Z3327,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),Z1296,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3937⟩,⟨(R u106 Z489 106),Z1592,(R Z2776 u53 53),Z4141⟩,⟨Z723,(R u101 Z1938 101),(R (R Z3104 u108 108) u122 122),Z723⟩,⟨Z1029,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521,Z1029⟩⟩,⟨⟨Z159,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4017⟩,⟨Z516,Z1770,Z2815,Z516⟩,⟨Z814,(R u101 Z1987 101),(R (R Z3205 u122 122) u125 125),Z814⟩,⟨(R u21 Z1078 21),Z2333,Z3644,(R u21 Z1078 21)⟩⟩,⟨⟨Z185,(R u21 Z1452 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4057⟩,⟨Z547,Z1818,(R (R (R Z2880 u52 52) u64 64) u184 184),Z547⟩,⟨(R Z906 u17 17),Z2028,Z3298,(R Z906 u17 17)⟩,⟨Z1129,(R u106 Z2372 106),Z3767,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1141 21),Z2383,Z3820⟩,⟨Z284,Z1506,Z2677,(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2890,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z930 u81 81),Z2034,(R Z3312 u96 96),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z68 65),Z1218,Z2409,Z3916⟩,⟨Z459,Z1546,Z2697,Z4126⟩,⟨Z672,(R u37 Z1906 37),(R u123 (R u121 Z3026 121) 123),Z672⟩,⟨Z970,(R u57 Z2076 57),Z3417,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2477,Z3945⟩,⟨Z499,Z1728,Z2794,Z4152⟩,⟨(R u15 Z743 15),(R u37 Z1959 37),(R u57 Z3118 57),(R u15 Z743 15)⟩,⟨Z1039,(R (R Z2218 u105 105) u108 108),Z3546,Z1039⟩⟩,⟨⟨Z173,Z1422,Z2583,Z4033⟩,⟨Z521,Z1782,(R Z2832 u53 53),Z521⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1999 101),Z3211,(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1102 u150 150),Z2349,Z3663,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨Z35,(R Z1154 u151 151),Z2388,Z3824⟩,⟨Z373,Z1518,Z2683,(R (R Z4072 u32 32) u96 96)⟩,⟨Z603,(R Z1865 u108 108),Z2907,Z603⟩,⟨Z941,Z2044,Z3317,Z941⟩⟩,⟨⟨Z88,(R Z1232 u96 96),(R Z2430 u79 79),(R (R Z3925 u32 32) u96 96)⟩,⟨Z470,(R u15 Z1565 15),Z2765,Z4132⟩,⟨Z689,(R u37 Z1911 37),(R u123 (R u121 Z3036 121) 123),Z689⟩,⟨Z989,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3498,Z989⟩⟩,⟨⟨Z149,(R (R Z1337 u89 89) u122 122),Z2485,Z3952⟩,⟨(R u106 Z503 106),(R u106 Z1752 106),(R Z2803 u117 117),Z4164⟩,⟨(R u15 Z782 15),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u15 Z782 15)⟩,⟨(R u21 Z1050 21),(R u37 Z2287 37),Z3602,(R u21 Z1050 21)⟩⟩,⟨⟨Z177,Z1434,(R Z2593 u122 122),Z4043⟩,⟨Z528,Z1796,Z2842,Z528⟩,⟨Z897,Z2017,(R (R (R Z3233 u59 59) u64 64) u191 191),Z897⟩,⟨(R u85 Z1106 85),Z2358,Z3670,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R u15 Z2392 15),Z3868⟩,⟨Z406,(R Z1522 u32 32),Z2687,(R (R Z4078 u32 32) u96 96)⟩,⟨(R Z615 u108 108),(R Z1870 u108 108),Z2911,(R Z615 u108 108)⟩,⟨Z946,Z2049,Z3322,Z946⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2444,Z3932⟩,⟨(R Z481 u42 42),Z1571,Z2769,Z4138⟩,⟨Z709,(R u101 Z1934 101),(R u123 (R u121 Z3040 121) 123),Z709⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3506,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3958⟩,⟨Z512,(R u106 Z1758 106),Z2812,Z512⟩,⟨Z790,(R Z1983 u167 167),(R (R (R Z3184 u58 58) u64 64) u190 190),Z790⟩,⟨(R u85 Z1066 85),(R (R Z2325 u105 105) u125 125),Z3635,(R u85 Z1066 85)⟩⟩,⟨⟨Z182,(R Z1445 u96 96),Z2613,Z4053⟩,⟨Z541,Z1801,Z2862,Z541⟩,⟨Z901,Z2024,Z3291,Z901⟩,⟨(R u85 Z1110 85),(R u106 Z2367 106),Z3742,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1195,Z2399,(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z429 u137 137),Z1536,Z2691,Z4110⟩,⟨(R u15 Z622 15),(R u101 Z1891 101),(R u57 Z2926 57),(R u15 Z622 15)⟩,⟨(R Z959 u17 17),Z2055,Z3328,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1305,(R (R Z2459 u64 64) u176 176),Z3938⟩,⟨(R u106 Z492 106),Z1597,(R Z2777 u53 53),Z4144⟩,⟨(R u15 Z730 15),(R u101 Z1939 101),(R u57 Z3106 57),(R u15 Z730 15)⟩,⟨Z1032,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3522,Z1032⟩⟩,⟨⟨Z160,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4018⟩,⟨(R u15 Z517 15),Z1771,Z2823,(R u15 Z517 15)⟩,⟨Z816,(R u101 Z1995 101),(R (R Z3206 u122 122) u125 125),Z816⟩,⟨(R u21 Z1080 21),Z2339,Z3645,(R u21 Z1080 21)⟩⟩,⟨⟨Z186,(R u21 Z1456 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4058⟩,⟨(R Z559 u79 79),Z1825,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z559 u79 79)⟩,⟨(R Z908 u17 17),Z2029,Z3301,(R Z908 u17 17)⟩,⟨(R u21 Z1130 21),(R u106 Z2373 106),Z3773,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),Z2385,Z3821⟩,⟨(R Z298 u69 69),Z1507,Z2678,(R (R Z4069 u32 32) u96 96)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1847,Z2901,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),Z2035,(R Z3313 u96 96),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1220,Z2411,Z3917⟩,⟨Z460,(R Z1547 u96 96),Z2698,Z4129⟩,⟨Z674,(R u37 Z1907 37),(R u123 (R u121 Z3027 121) 123),Z674⟩,⟨Z972,(R u57 Z2080 57),Z3488,Z972⟩⟩,⟨⟨Z139,Z1326,(R Z2482 u108 108),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u106 Z500 106),(R (R Z1734 u33 33) u42 42),Z2796,Z4153⟩,⟨Z777,(R u37 Z1960 37),(R u57 Z3124 57),Z777⟩,⟨Z1040,(R u37 Z2278 37),Z3551,Z1040⟩⟩,⟨⟨Z174,Z1423,(R (R Z2588 u113 113) u122 122),Z4034⟩,⟨Z522,Z1785,Z2838,Z522⟩,⟨Z883,Z2009,Z3226,Z883⟩,⟨(R u85 Z1103 85),(R Z2351 u42 42),Z3665,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),(R u15 Z2389 15),Z3825⟩,⟨Z401,Z1519,Z2684,(R (R Z4075 u32 32) u96 96)⟩,⟨Z612,(R Z1866 u108 108),Z2908,Z612⟩,⟨Z943,Z2045,Z3318,Z943⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),(R Z2434 u79 79),Z3928⟩,⟨Z471,Z1566,Z2766,Z4133⟩,⟨Z690,(R u37 Z1913 37),(R u123 (R u121 Z3037 121) 123),Z690⟩,⟨Z990,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3500,Z990⟩⟩,⟨⟨Z150,(R (R Z1338 u89 89) u122 122),(R Z2486 u108 108),Z3953⟩,⟨(R u106 Z504 106),(R u106 Z1753 106),(R Z2804 u117 117),Z4165⟩,⟨(R u15 Z784 15),(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z784 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2299 u173 173),Z3603,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z178,Z1435,Z2594,Z4046⟩,⟨(R u15 Z530 15),Z1797,(R Z2854 u117 117),(R u15 Z530 15)⟩,⟨Z898,Z2019,(R (R (R Z3234 u59 59) u64 64) u191 191),Z898⟩,⟨(R u85 Z1107 85),(R u106 Z2361 106),Z3689,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1188,Z2394,Z3895⟩,⟨(R u1 Z408 1),(R Z1524 u32 32),Z2688,Z4104⟩,⟨(R Z616 u108 108),(R u37 Z1875 37),(R u57 Z2923 57),(R Z616 u108 108)⟩,⟨Z954,Z2050,Z3323,Z954⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3933⟩,⟨(R Z484 u42 42),(R u15 Z1572 15),Z2770,Z4139⟩,⟨Z713,(R u101 Z1936 101),(R u123 (R u121 Z3041 121) 123),Z713⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2170,Z3517,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,Z1355,Z2541,Z3959⟩,⟨(R u15 Z513 15),(R Z1761 u97 97),Z2813,(R u15 Z513 15)⟩,⟨Z792,(R u101 Z1985 101),Z3200,Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2329,Z3639,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z183,(R Z1446 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4055⟩,⟨Z542,Z1809,Z2869,Z542⟩,⟨Z903,Z2025,Z3292,Z903⟩,⟨(R u85 Z1111 85),(R u106 Z2368 106),Z3746,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1201,(R u15 Z2400 15),Z3909⟩,⟨(R u65 Z434 65),Z1543,Z2692,Z4112⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1895 101),(R u57 Z2927 57),(R (R Z665 u69 69) u79 79)⟩,⟨(R Z962 u17 17),Z2056,Z3351,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3939⟩,⟨(R u106 Z495 106),(R (R Z1600 u79 79) u96 96),(R Z2778 u53 53),Z4146⟩,⟨(R u15 Z731 15),(R u101 Z1940 101),(R u57 Z3111 57),(R u15 Z731 15)⟩,⟨Z1036,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524,Z1036⟩⟩,⟨⟨Z161,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u15 Z518 15),Z1773,Z2824,(R u15 Z518 15)⟩,⟨Z818,(R u101 Z1996 101),(R (R Z3207 u122 122) u125 125),Z818⟩,⟨(R u21 Z1081 21),Z2343,Z3649,(R u21 Z1081 21)⟩⟩,⟨⟨Z187,(R u85 Z1475 85),(R Z2643 u113 113),Z4061⟩,⟨Z565,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z565⟩,⟨Z923,Z2030,Z3302,Z923⟩,⟨(R u21 Z1131 21),(R u106 Z2374 106),Z3774,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
