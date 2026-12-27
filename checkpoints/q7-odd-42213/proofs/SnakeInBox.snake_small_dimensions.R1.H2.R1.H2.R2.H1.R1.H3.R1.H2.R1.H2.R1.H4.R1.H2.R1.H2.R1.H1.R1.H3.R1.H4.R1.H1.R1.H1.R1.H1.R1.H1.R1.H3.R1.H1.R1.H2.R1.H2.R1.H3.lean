import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 1333088032240467976) (lf 13490512069) (lf 16040714415)) (node (node (lf 24740957921293) (lf 126455112319016) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 1712333) (lf 69826438225983)) (node (node (lf 2080563207) (lf 116561655005256) (lf 2080563207) (lf 2080563207)) (lf 9224227824150620029082) (lf 14832853147) (lf 3277107)) (node (lf 8191210140077751713934) (lf 12953559217) (lf 1603336999258325028) (lf 3342685))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1925327) (lf 2056403)) (node (node (lf 113811198828687) (lf 15772057652) (lf 113811198828687) (lf 113811198828687)) (lf 3557187603) (lf 8043744303020015894674) (lf 3391749)) (node (node (lf 118209782210711) (lf 14228111444) (lf 118209782210711) (lf 118209782210711)) (lf 95509714816837451367415836) (lf 16980353243) (lf 3211583)) (node (lf 1351717) (lf 55530236715013) (lf 16711999717) (lf 3424615))) (node (node (node (lf 2617434119) (lf 116558836432926) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 15906513101) (lf 2056315)) (node (node (lf 10403111059) (lf 12214845494) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1761367) (lf 3424537)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 52232909938719) (lf 3375433)) (node (lf 125906229436549) (lf 8412634141899923931268) (lf 1646761) (lf 3539315))) (node (node (node (lf 1140924421) (lf 14362001443) (lf 1140924421) (lf 1140924421)) (lf 7449468943) (lf 14966972615) (lf 8389500989)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 1107989974220161174) (lf 136903762043093) (lf 3309861)) (node (lf 12684861595) (lf 96114251522628260181950494) (lf 1827033) (lf 3342673)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 16980484325) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (lf 11879653543) (lf 630851) (lf 1941713)) (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 1728595) (lf 8523817025)) (node (node (lf 5838659591) (lf 13422649416) (lf 5838659591) (lf 5838659591)) (lf 33539064504349) (lf 9224371956933029675162) (lf 3424565)) (node (lf 12953313425) (lf 581699) (lf 15906676901) (lf 3342687))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 1679437) (lf 1728691)) (node (node (lf 10035389073414974177288) (lf 105565330604086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 92484965266054652776169490) (lf 1531274456545771540) (lf 3514795)) (node (node (lf 1543675913) (lf 15772336214) (lf 1543675913) (lf 1543675913)) (lf 139100906021045) (lf 14832804045) (lf 3440961)) (node (lf 55528894308389) (lf 97926681079912863791333380) (lf 1892553) (lf 3178861))) (node (node (node (lf 10134560903) (lf 10604077086) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 15906611405) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 837756402579759250) (lf 16644923512) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211759) (lf 69825364418591) (lf 3539273)) (node (lf 1026919682631049348) (lf 47834058006599) (lf 909419) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 16643981347) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 14966972559) (lf 139105067180253)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 14564368585) (lf 3309863)) (node (lf 14832345237) (lf 106115691372703) (lf 122060556402896) (lf 3490133)) (node (lf 127005875314855) (lf 127008023044231) (lf 15906480301) (lf 3178881)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 385069) (lf 876635) (lf 811091)) (node (node (lf 17043571204103) (lf 12080144436) (lf 17043571204103) (lf 17043571204103)) (lf 11879686289) (lf 6107619411) (lf 3187075)) (node (node (lf 47830836371463) (lf 13422805064) (lf 47830836371463) (lf 47830836371463)) (lf 35738221977629) (lf 68725718605853) (lf 3359031)) (node (lf 1286289) (lf 1630403) (lf 1612349146651181126) (lf 3375461))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 6241755205) (lf 16712130743)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 121510599237781) (lf 3490055)) (node (node (lf 153933104447496) (lf 126459138850916) (lf 153933104447496) (lf 153933104447496)) (lf 139101174472885) (lf 14832738461) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 125908377215173) (lf 2040037) (lf 3211631))) (node (node (node (lf 11208417415) (lf 10604232734) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 5436465223) (lf 16980599003)) (node (node (lf 5704425491) (lf 12885778496) (lf 5704425491) (lf 5704425491)) (lf 1396149973036711958) (lf 9076798002144061571270) (lf 3522845)) (node (node (lf 981886983952621714) (lf 1925246) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956063) (lf 14967070879) (lf 3260747)) (node (lf 56628003282983) (lf 47833655336967) (lf 1958123) (lf 3187075))) (node (node (node (lf 4899282953) (lf 100066832859176) (lf 4899282953) (lf 4899282953)) (lf 16040583343) (lf 44535388905489) (lf 139105000063164)) (node (node (lf 810733704834072708) (lf 1597547) (lf 810733704834072708) (lf 810733704834072708)) (lf 8254906427) (lf 1117012018962530504) (lf 3522857)) (node (lf 17044242358287) (lf 864796144299262110) (lf 15504023779) (lf 3424599)) (node (lf 1035923583082487942) (lf 1646665) (lf 9298226494919463764140) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 1794253) (lf 2056439)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 14698586323) (lf 3260675)) (node (node (lf 118208171532435) (lf 14227955796) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 68725718491165) (lf 3522871)) (node (lf 303139) (lf 46734412161093) (lf 15504007367) (lf 3506533))) (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 7315496973) (lf 1117028512710705334)) (node (node (lf 10134659219) (lf 12214689846) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 990910679573217428) (lf 3457297)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 139103053652125) (lf 3162439)) (node (lf 95119098552453) (lf 125907840311429) (lf 16711983273) (lf 3482023))) (node (node (node (lf 1140924423) (lf 12885426211) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 7449731143) (lf 8389615725)) (node (node (lf 3556941829) (lf 12885934144) (lf 3556941829) (lf 3556941829)) (lf 105015642841239) (lf 9076798002144061472918) (lf 3522847)) (node (lf 51131384569869) (lf 69823216672815) (lf 122610245099679) (lf 3539279)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 1712335) (lf 8523735135)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 8255168603) (lf 3309867)) (node (lf 86441664369572064459407374) (lf 1441187619047702576) (lf 55531981545509) (lf 3359067)) (node (lf 22542605918217) (lf 12101424440460528091144) (lf 13503516619794991923246) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 13490512009) (lf 131407143362735)) (node (node (lf 42333143965709) (lf 11275165736) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 14027432081) (lf 14093884496544365527102)) (node (node (lf 3691241495) (lf 117661166649416) (lf 3691241495) (lf 3691241495)) (lf 1548349) (lf 14967070875) (lf 3309875)) (node (lf 10671595665) (lf 106115624304816) (lf 13134568224772871192612) (lf 3162463))) (node (node (node (lf 78582687194285503361908741) (lf 117658213859356) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532079) (lf 1794243) (lf 2056371)) (node (node (lf 783713206245908614) (lf 136351522422836) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959873587) (lf 1744981) (lf 3416479)) (node (node (lf 118209782145159) (lf 125358687682646) (lf 118209782145159) (lf 118209782145159)) (lf 106115557187765) (lf 14832853149) (lf 3350935)) (node (lf 29140078370853) (lf 55531042086981) (lf 15504023753) (lf 3457383))) (node (node (node (lf 4764917767) (lf 117658348077086) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14832738501) (lf 8523849851)) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (lf 103366241173668) (lf 52232641372183) (lf 3473689)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 9298010295745849426076) (lf 69825364451359) (lf 3408201)) (node (lf 810742502202318980) (lf 8412670170696942895236) (lf 16711753897) (lf 3252619))) (node (node (node (lf 40133315338245) (lf 15301640227) (lf 40133315338245) (lf 40133315338245)) (lf 11879702695) (lf 16040714439) (lf 8389369917)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 1107986125593821334) (lf 14564384969) (lf 3326245)) (node (lf 103914386186389) (lf 106115691405495) (lf 1810649) (lf 3375445)) (node (lf 100617059377319) (lf 118210990497927) (lf 15906676941) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 11879653541) (lf 745549) (lf 1941681)) (node (node (lf 774704907479523460) (lf 11275321384) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751766697) (lf 5839167571) (lf 8389599297)) (node (node (lf 5838921751) (lf 15772221512) (lf 5838921751) (lf 5838921751)) (lf 68723570860085) (lf 1810525) (lf 3473717)) (node (lf 1302673) (lf 680003) (lf 15369543845) (lf 3514795))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 10035389090457605750792) (lf 12214362166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405043) (lf 1531270608053633044) (lf 3522821)) (node (node (lf 153933104447496) (lf 136353804124246) (lf 153933104447496) (lf 153933104447496)) (lf 139100906021021) (lf 16980353237) (lf 3506497)) (node (lf 55528088969221) (lf 117111747322053) (lf 1892521) (lf 3309933))) (node (node (node (lf 11208302727) (lf 15771877406) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 15906480269) (lf 8523833403)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 1540282755446259734) (lf 3391773)) (node (node (lf 981871590655615122) (lf 16912449643) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 69825364353055) (lf 3162443)) (node (lf 1368103) (lf 56630151028807) (lf 876643) (lf 3473785))) (node (node (node (lf 2751602697) (lf 16912449571) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 8781650092566125265038) (lf 139105067049149)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 4094124083) (lf 16711885013) (lf 3375401)) (node (lf 12684861581) (lf 106115691307167) (lf 1859683) (lf 3539285)) (node (lf 100617059360903) (lf 8486430125394151096454) (lf 139104127590605) (lf 85771570872336)))) (node (node (node (node (lf 106662426886276) (lf 92369446043676) (lf 106662426886276) (lf 106662426886276)) (lf 483373) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 12953460905) (lf 5839151123) (lf 3195139)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 68725718556749) (lf 3408183)) (node (lf 1581213) (lf 1728707) (lf 1612349146651181094) (lf 3391845))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 7315497029) (lf 16577781975)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 119311307415701) (lf 3244301)) (node (node (lf 18790662152) (lf 15301697636) (lf 18790662152) (lf 18790662152)) (lf 139101174472877) (lf 16980353181) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 117111478853765) (lf 1876169) (lf 3244399))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 6376005711) (lf 16980598971)) (node (node (lf 1946329093) (lf 15772155968) (lf 1946329093) (lf 1946329093)) (lf 1396146124410372118) (lf 8191327264458147414166) (lf 3359007)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 14967038159) (lf 3293515)) (node (lf 30239321546759) (lf 56629748359175) (lf 1925347) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 105564391079976) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 1513254010252525640) (lf 139104999932092)) (node (node (lf 954848892909928580) (lf 1925315) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959840795) (lf 6376104027) (lf 3162411)) (node (lf 34636696870927) (lf 860289795624386718) (lf 1053968771944571074) (lf 3473751)) (node (lf 1035927981531652230) (lf 44535120453701) (lf 1957999) (lf 98965710602256)))) (node (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 1925325) (lf 2023635)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 14295916691) (lf 3293443)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 12839492372788972978204) (lf 3391803)) (node (lf 319523) (lf 55530505183301) (lf 16040911047) (lf 3539301))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 100344827939109294114897932) (lf 2039929)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 972894631594852500) (lf 3522833)) (node (node (lf 50029859676187) (lf 15301853284) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 9298154428528259072156) (lf 3211591)) (node (lf 99517145063557) (lf 125908377182341) (lf 15369576617) (lf 3359091))) (node (node (node (lf 2751537159) (lf 1597475) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 7449862223) (lf 8389615677)) (node (node (lf 5704425477) (lf 13422362691) (lf 5704425477) (lf 5704425477)) (lf 105015642742935) (lf 9076798001593970114710) (lf 3178789)) (node (lf 10478020865789331144716) (lf 69823216672799) (lf 122609976598687) (lf 3178833)) (node (lf 56628540137479) (lf 98531217785703672605851654) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 116559507521576) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941189333009) (lf 14027448465) (lf 8523735103)) (node (node (lf 2080563219) (lf 16913031292) (lf 2080563219) (lf 2080563219)) (lf 12685107355) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 10671579279) (lf 106115691421873) (lf 59930162274341) (lf 3391835)) (node (lf 26940786647049) (lf 1477220814650114056) (lf 13503584176538449985582) (lf 109960827043856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 7969930299079227113608) (lf 1076488969238724782)) (node (node (lf 9887797121270329483268) (lf 15771959336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702697) (lf 1712329) (lf 8523849849)) (node (node (lf 5838725143) (lf 125357748158536) (lf 5838725143) (lf 5838725143)) (lf 35738222026805) (lf 14698569883) (lf 3375413)) (node (lf 12953313437) (lf 1597507) (lf 1603340847750348836) (lf 3211615))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 1925339) (lf 1859795)) (node (node (lf 26939175837705) (lf 138550545711156) (lf 26939175837705) (lf 26939175837705)) (lf 3691405331) (lf 51132995510293) (lf 3457285)) (node (node (lf 819742003734659206) (lf 126458199326806) (lf 819742003734659206) (lf 819742003734659206)) (lf 139101174472891) (lf 139103053766869) (lf 3375425)) (node (lf 55528357437477) (lf 55531042021381) (lf 15504023721) (lf 3506535))) (node (node (node (lf 4765048839) (lf 125354929586206) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 15906480325) (lf 8389615707)) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (lf 103366241173652) (lf 1540282755446358086) (lf 3490073)) (node (node (lf 120407194820755) (lf 15436071014) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 69825364418639) (lf 3457353)) (node (lf 1026915284316102788) (lf 8412670172895966150788) (lf 1117019166727536808) (lf 3375481))) (node (node (node (lf 2751537157) (lf 15435874339) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 13893165199) (lf 68726792364093)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220062870) (lf 16711885015) (lf 3211559)) (node (lf 121506572230805) (lf 106115691405471) (lf 1810641) (lf 3391829)) (node (lf 96218610196615) (lf 127008023109831) (lf 16980484301) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 9664708624) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 647235) (lf 130857723101360)) (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 6107603027) (lf 211114689265728)) (node (node (lf 47830836371475) (lf 136352864600136) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860061) (lf 68725718605909) (lf 3506485)) (node (lf 1581215) (lf 811075) (lf 1062975421309026468) (lf 3309923))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 6241787981) (lf 16712130791)) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 1531274456545656852) (lf 3547567)) (node (node (lf 153933104447496) (lf 138552827412566) (lf 153933104447496) (lf 153933104447496)) (lf 106115557138605) (lf 14832803997) (lf 3522881)) (node (lf 55528894341157) (lf 125907840344261) (lf 16711999657) (lf 3342701))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 1946329107) (lf 125357211287616) (lf 1946329107) (lf 1946329107)) (lf 1499191) (lf 122609976533143) (lf 3440925)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 12913288357382577569822) (lf 3195211)) (node (lf 30239724216359) (lf 43435608825863) (lf 1007723) (lf 3506553))) (node (node (node (lf 4899086345) (lf 1032227) (lf 4899086345) (lf 4899086345)) (lf 16040452263) (lf 1712209) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 8254890043) (lf 136903762026697) (lf 3408169)) (node (lf 8117414155484147122316) (lf 105015911309471) (lf 6913040483) (lf 3359063)) (node (lf 127005875364007) (lf 8486466154191170060422) (lf 139104127590573) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 876589) (lf 1695949) (lf 679987)) (node (node (lf 43432789811215) (lf 109963242962996) (lf 43432789811215) (lf 43432789811215)) (lf 11879653521) (lf 6107586579) (lf 3227907)) (node (node (lf 47832446984199) (lf 125358553464916) (lf 47832446984199) (lf 47832446984199)) (lf 35738221912093) (lf 51132995575837) (lf 3473719)) (node (lf 1581201) (lf 1859779) (lf 1612345298024710182) (lf 3424613))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 5167947789) (lf 16577781943)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 837769598330101906) (lf 121510330671253) (lf 3326221)) (node (node (lf 18790645768) (lf 15772450916) (lf 18790645768) (lf 18790645768)) (lf 139101174472861) (lf 139103053717709) (lf 3293509)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 1876137) (lf 3285391))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 7449747535) (lf 1135045110511911098)) (node (node (lf 3557007381) (lf 136352327729216) (lf 3557007381) (lf 3557007381)) (lf 1396149973036613654) (lf 9076798002144061571222) (lf 3440927)) (node (node (lf 51129237069845) (lf 16644030584) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 14967038111) (lf 3342667)) (node (lf 56628540153895) (lf 56630687948871) (lf 2056427) (lf 3244411))) (node (node (node (lf 110510650499207) (lf 11274838056) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 1513254010252525584) (lf 1139548160517701820)) (node (node (lf 954862087519248530) (lf 16643981379) (lf 954862087519248530) (lf 954862087519248530)) (lf 94905178124558541550665754) (lf 8255152219) (lf 3195179)) (node (lf 10551960982613777399830) (lf 1581121) (lf 1876069) (lf 3490135)) (node (lf 1384489) (lf 40136939708425) (lf 69826438291535) (lf 100065222246416)))) (node (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (lf 1433773) (lf 1695939) (lf 2023603)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 14698602707) (lf 3326211)) (node (node (lf 100615985488007) (lf 136353669906516) (lf 100615985488007) (lf 100615985488007)) (lf 68723570745373) (lf 105181121517887267174711324) (lf 3244349)) (node (lf 417827) (lf 55531042054213) (lf 9076870067985174806694) (lf 3359079))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (lf 90673421238059478307602444) (lf 14027432133) (lf 3080313)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 990909030104334484) (lf 3375385)) (node (node (lf 10404369013426366930962) (lf 15435915366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 1826911) (lf 3227975)) (node (lf 125906229469349) (lf 8412670172896167502018) (lf 2040009) (lf 3391859))) (node (node (node (lf 4899020807) (lf 13422362659) (lf 4899020807) (lf 4899020807)) (lf 7449468967) (lf 100949364644900102929432590) (lf 68727732019293)) (node (node (lf 5704687637) (lf 13423370312) (lf 5704687637) (lf 5704687637)) (lf 855784546461073558) (lf 14564384981) (lf 3227941)) (node (lf 10478164998020038606868) (lf 69823216607263) (lf 1004422578034032798) (lf 3211601)) (node (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 13429720636300764741676) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 117659019165736) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416605737) (lf 14027432137) (lf 8523604031)) (node (node (lf 3691175955) (lf 1032259) (lf 3691175955) (lf 3691175955)) (lf 16845889723) (lf 14832853203) (lf 3391789)) (node (lf 12819095707) (lf 12953575613) (lf 1603340847750594628) (lf 3178845)) (node (lf 1333091880732508196) (lf 1477224663142154248) (lf 16040911055) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 11342766245) (lf 647245) (lf 1958125)) (node (node (lf 9887797121271134814221) (lf 136350717116456) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12953460911) (lf 1712273) (lf 8523849793)) (node (node (lf 3691175943) (lf 126457259802696) (lf 3691175943) (lf 3691175943)) (lf 35738222026781) (lf 16846119067) (lf 3391797)) (node (lf 1302685) (lf 565315) (lf 15906676933) (lf 3318163))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 128655344124076) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 44533509398541) (lf 12080627764) (lf 44533509398541) (lf 44533509398541)) (lf 3959840787) (lf 1531274456545771588) (lf 3482023)) (node (node (lf 963857191810515078) (lf 14362173526) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916399665309) (lf 139103053766813) (lf 3408193)) (node (lf 29139809902597) (lf 97926090784102505085681668) (lf 2040039) (lf 3539303))) (node (node (node (lf 79187223900077411688054791) (lf 126454441230366) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11611185293) (lf 13758931085) (lf 8389615675)) (node (node (lf 14161240211) (lf 109964048269376) (lf 14161240211) (lf 14161240211)) (lf 99517749035156) (lf 1540282755446358038) (lf 3522841)) (node (node (lf 120409073868947) (lf 16643981419) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 52232641437727) (lf 3490121)) (node (lf 1026919682362613892) (lf 1630279) (lf 893035) (lf 3408249))) (node (node (node (lf 4899020805) (lf 1925155) (lf 4899020805) (lf 4899020805)) (lf 16040468655) (lf 16040845519) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 15301640259) (lf 117110136283283) (lf 117110136283283)) (lf 9076653868811560468630) (lf 136903762043081) (lf 3227943)) (node (lf 12684861589) (lf 106115691372719) (lf 1777873) (lf 3473749)) (node (lf 100616656707719) (lf 118211393151111) (lf 16980484269) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 745551) (lf 1007667)) (node (node (lf 1171471) (lf 105565196386356) (lf 1171471) (lf 1171471)) (lf 12953460909) (lf 5704933395) (lf 3162371)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977645) (lf 51133398294557) (lf 3522869)) (node (lf 12953297041) (lf 1614019) (lf 1892455) (lf 3342691))) (node (node (node (lf 13221601413) (lf 10470015004) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 7315529805) (lf 16712130775)) (node (node (lf 7674638247921714299016) (lf 109963377180726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 121510599237843) (lf 3383707)) (node (node (lf 18790662164) (lf 14362329174) (lf 18790662164) (lf 18790662164)) (lf 106115557138589) (lf 16980353229) (lf 3547567)) (node (lf 55528894275589) (lf 112713432342661) (lf 15503794345) (lf 3162479))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 1695823) (lf 114248139091603012690067514)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 1396149973036711974) (lf 135804653068439) (lf 3490077)) (node (node (lf 981886983818403986) (lf 1032299) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956079) (lf 14967070935) (lf 3244363)) (node (lf 25841275035655) (lf 56630687899719) (lf 1941739) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 44535523123217) (lf 139105000063196)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 16711885001) (lf 3457321)) (node (lf 1302559) (lf 105015642808479) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 139104127393965) (lf 9663963152)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 1679555) (lf 1666398938913718322)) (node (node (lf 9961593105864873598982) (lf 116560312827956) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12953460881) (lf 14430150867) (lf 3252619)) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (lf 33538661785629) (lf 68725718556701) (lf 3506487)) (node (lf 105563720745104) (lf 1613893) (lf 1612349146650951718) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 100066161770526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 7315628109) (lf 16577650871)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 990910679573217476) (lf 3211535)) (node (node (lf 17044376608787) (lf 136354743648356) (lf 17044376608787) (lf 17044376608787)) (lf 103915996946589) (lf 139103053717661) (lf 3342661)) (node (lf 99517413531813) (lf 117111747289221) (lf 16711983305) (lf 3342703))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 6375989319) (lf 2072701)) (node (node (lf 5704491029) (lf 138551351017536) (lf 5704491029) (lf 5704491029)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 3490079)) (node (node (lf 51131384569883) (lf 16912466044) (lf 51131384569883) (lf 51131384569883)) (lf 34638307647519) (lf 14966972575) (lf 3391821)) (node (lf 56627600613383) (lf 56630687883271) (lf 1941613) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 13087604776) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 14027448521) (lf 139104060407996)) (node (node (lf 954862087519248516) (lf 16644595832) (lf 954862087519248516) (lf 954862087519248516)) (lf 12819341499) (lf 6376087635) (lf 3244331)) (node (lf 10551960982613777367054) (lf 4362575921) (lf 59930162520133) (lf 3539287)) (node (lf 26940786663461) (lf 1477224663142154308) (lf 69826438291503) (lf 105562780467216)))) (node (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1794255) (lf 2056419)) (node (node (lf 113811198713999) (lf 12080472116) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 14430134419) (lf 3350935)) (node (node (lf 118208171532423) (lf 138552693194836) (lf 118208171532423) (lf 118208171532423)) (lf 95509714830349899919622172) (lf 14832853205) (lf 3309885)) (node (lf 811043) (lf 46734143692805) (lf 1892581) (lf 3408231))) (node (node (node (lf 2617368583) (lf 109961766567966) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 14832771277) (lf 16712122584)) (node (node (lf 14161191059) (lf 138550679928886) (lf 14161191059) (lf 14161191059)) (lf 1387141674136010772) (lf 990910679573102740) (lf 3408153)) (node (node (lf 10404369013426501148690) (lf 15772467302) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3342663)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 2039977) (lf 3506547))) (node (node (node (lf 40134925950983) (lf 14227767331) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 14027448519) (lf 8389501021)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 1107989974220161190) (lf 119311441764553) (lf 3260709)) (node (lf 10478164998020038557708) (lf 96114251527134608856825886) (lf 1827037) (lf 3293521)) (node (lf 88859811084653856798556166) (lf 118211393167559) (lf 13429788191944845393964) (lf 3359103))) (node (node (node (lf 15944059559941) (lf 125355600674856) (lf 15944059559941) (lf 15944059559941)) (lf 26941055115281) (lf 114912724066449) (lf 69827243532351)) (node (node (lf 5838659603) (lf 1597566) (lf 5838659603) (lf 5838659603)) (lf 12550824091) (lf 16846135515) (lf 3227955)) (node (lf 10671546511) (lf 12953575601) (lf 1603340847750594596) (lf 3277149)) (node (lf 10920688686960707141640) (lf 1477224663142137864) (lf 16040911023) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1312327c5cd0c9d 0x18741724959879e 0xaac17042dd85ba 0x3a40dd82ca85cb) (w 0x257624584c692b7 0x132a4afc7d90f25 0x4cc35e86af0eda 0xa7406e82ba92c3)) (q (w 0x25963f0876c92c7 0x184c16949678e82 0x1e8c38b89698b2a 0x1dcc3ba86a70d52) (w 0x1a9e1e781d50996 0x1af44b5c7e10e21 0xa7409782d112db 0x1f643eb496f81ba))) (q (q (w 0x25c6085812e8faf 0x109c046809b015d 0x178401983c08137 0x194433784b70972) (w 0x259435e49738932 0x131a4bbc4c712eb 0x188425c49798c2a 0xa74168497b8cde)) (q (w 0x122c254497d8226 0x1f7e3f087de92ff 0x134e269861b09b1 0x12ea26cc55307be) (w 0x260e07789818766 0xc444c2c0d50575 0x178444d49878c2a 0x18643374989914a)))) (q (q (q (w 0x235c0c6884e9317 0xd941b58226931b 0xdae2b6859086cb 0x1d8a365c7d90d95) (w 0x23524c7c76d0fc2 0x264e4268991831a 0x1d324cac5bd1221 0x12142b449978fa6)) (q (w 0x1abc3dd86169333 0x1c263e487088f77 0x266e3d187b90ee5 0x16024cec96b0e09) (w 0x1f643b2499f8c22 0x231c2dd88cc9343 0x18dc17049a390e6 0x269e1f084d6934b))) (q (q (w 0x12da4d4c55509a9 0xf8c26949ab8756 0x26be4b58724935b 0xde43948709057d) (w 0x1ca630e82c48e13 0xb3a145c28b044d 0xa7415e49b18e22 0x26d6317892e9367)) (q (w 0x1b3a4dbc5e10ced 0x1e1c3a946a98d52 0x1b3e10d84130df2 0xb8a4dcc62f0c7d) (w 0x18c431f49bb83ce 0x39c15782c4937b 0x27061498382937f 0x19ca4e1c3310ce5))))) (q (q (q (q (w 0x271e28589c58606 0x1bee10d869f0df5 0x272638387d90f8d 0x16024e5c4970971) (w 0xcec33949cd8c26 0x27463298226939f 0x1c1a4e9c5370971 0x23dc00949d58fb2)) (q (w 0x275e2f2867691ef 0x1e2c38649d98a72 0xaf44eec76913b7 0x1d9a4f0c4ab13bf) (w 0x12ac4f1c7970f72 0xcec16249e58b02 0x27a60f182dc93cf 0x135a3b4c78b0ed1))) (q (q (w 0x175c33b49eb8c52 0x12ac4d087c693db 0x27c63f0879c93df 0x27ce30d862905c5) (w 0x15a24fac6510a11 0x185425549f78a5e 0x1be637c821a93f3 0x18124fdc533139d)) (q (w 0x20f400949fd88c6 0x27fe31b82e2907b 0x1f6a500c2ab13cd 0xd3416747db8f92) (w 0x1c1c3ec86ec9407 0x281e30a82ba940b 0x17e420989970f61 0x1f8c3e48770932f)))) (q (q (q (w 0x282e3e186949413 0x89a506c0050dee 0x1d3a507c3290672 0x282e20980051416) (w 0xb1a508c7c30e9d 0x1f643a14a138556 0xa741674a158eca 0xcac19e8226942f)) (q (w 0x28660d485808657 0x15f234ec69f0d39 0x1e4c253869f8c22 0x89a351c6a30eca) (w 0xb1c162836d048a 0x1dd23c9c2ab05ca 0x287638b8a1b8f16 0x89a071c0e31401))) (q (q (w 0x3a45004a1f8562 0x288e30884aa9443 0x231a512c6510c55 0x132a513c8cd073a) (w 0x28741694a29943a 0x28b63c587469457 0x4d4363c6ad0d8d 0x28c61ce84a6945f)) (q (w 0x12519c0d71029 0x26c234ac6970d2a 0x1ac40646978d5e 0x28d635f81349363) (w 0x28de13482630705 0x28e615e86150951 0x226a51dc07107f5 0x4ba51ec895073a)))))) (q (q (q (q (q (w 0xe744574a3f81f2 0x287c1704a41916a 0xaac1614a1f83da 0x1bc635686f09487) (w 0x26ca38cc6ad0e31 0x1ab43874a4581ba 0x1c3e506821a8d5b 0x86a506c1bf1485)) (q (w 0x1d3c20946f78dee 0x291e19182268e9f 0xc9e19b8327044d 0x1c1e38387d90d7d) (w 0x207a524c95f0e85 0x257c3764a4b81ae 0x293e01882c4949b 0xaf2528c2450589))) (q (q (w 0xd6c4b74a5381ba 0x1ee43a2496f8206 0x28ca52ac6c30e8b 0x295409a4a3381ba) (w 0x296650a84aa94af 0x1fc252dc29b0591 0xb5252ec07100da 0x25b40994a5f8206)) (q (w 0x298e4d086be94c3 0x1a3e348868f0009 0x1c12348c35b14bd 0x1ee43774a6592ca) (w 0x1322533c6c30ddf 0x42c4b88a6992ea 0x28ac2644a6b8916 0x29be3568a5294db)))) (q (q (q (w 0x29c62548a63025d 0x294a539ca630951 0x4ca53ac199033a 0x1f243604a77820e) (w 0x29e608288368d83 0x4d253dc7070579 0x6a41004a7d81b2 0x1abc38882d294ff)) (q (w 0x1b144ed82ba8d5f 0x276e1dd84be8e23 0x1352540c7e10dd5 0xc6c40c4a83892e) (w 0xb5c50e84c8950b 0x291e1968a46943b 0x12821a0c2450681 0xe5c25f40c38186))) (q (q (w 0x2a1e06b8a6a8943 0x12ea544c6f103f9 0x1f843c84a8b892e 0x2a3e309857e951b) (w 0x44c50e4a91857a 0x298452f4a9386b6 0x299c09a4a958206 0x2a660388202952f)) (q (w 0x174c47980c30c55 0x132a061c5d5084a 0x1642479c3cf0a92 0x205a54dc4c90c22) (w 0x145c4bf4a9d81ae 0xb0a550c0d7153f 0x186430e86710b12 0x2e40794aa38c7e))))) (q (q (q (q (w 0x2a9e27289b8954b 0x19c4311823f0585 0x25d4096423f8486 0x12a2555c8f31553) (w 0x4ec3674aad8a2e 0x298c0964aaf8272 0x2ace3e487e29563 0x28264ae8a090d05)) (q (w 0xdc255ac4eb0c7d 0x49a55bc21d043e 0xffa55cc009000e 0x2ac42554a15942a) (w 0x1e5255dc0d71563 0x154c26847958fb6 0x7fe37881fe8fb7 0x293e1558a4f1485))) (q (q (w 0x134255ec4dd1515 0x135a55fc49d0a9e 0x2b0631b811b093e 0x267e1ce899f0955) (w 0x135a561c11b11ed 0x2552562c4db0ac2 0x263c2544ac78a92 0x1ac3fd4ac992ba)) (q (w 0x25345234acb80e2 0x1b1c0964acd8662 0x29ce539812c959f 0x1322568ca270955) (w 0x7141614ad39336 0x1e7a56ac21f055a 0x1541714ad78fb2 0xc447b4ad980a6)))) (q (q (q (w 0xaac1628a430172 0x292652483fa95b7 0x2b762fa85f70d9d 0xfb24b3c96707f5) (w 0x2b7e1c884e509de 0xb5a570c1cb0b25 0x1f8c38a86830c1e 0x1e843d187c90f72)) (q (w 0x1e2c3d2859485af 0x132450e87750c26 0x199c3ca857e8eeb 0x242a3cac5db034a) (w 0x1e2c3cc47e38b7a 0x2b8e4f1857c943b 0x19c2572c13b02b9 0x2acc3d04ae78bae))) (q (q (w 0x1e8e3dc87a28f43 0x1e523b2cad70ec9 0x2a043ce4795863a 0x244049870e8f3b) (w 0x5d40bb8139026e 0x255c2a4884e9503 0x3e41714ab3925a 0x1ee43cb4ad78396)) (q (w 0xb1417b83408f2f 0x27413a4341858e 0x2ba631182c4813b 0x12ac28580cb0ce6) (w 0x2b9c2c24aeb894e 0xb2c16281a10c46 0x2bb60f682de95cf 0x1352577c363044d))))))) (q (q (q (q (q (q (w 0x13745414af18ac6 0x2bce1cb85809507 0x2bd601380290595 0x247a57bc5e10ce1) (w 0x2a343b64af98d0a 0xe742648581151b 0xff257dc56d079e 0x123a3c78b0e8e)) (q (w 0x204557469d8d3a 0x134a57ec15d02be 0xc7457e4aff8a9e 0x5d404a8093155e) (w 0x1b3636686d502ee 0xb8a580c6851181 0x15244204b0383de 0x2c1e17b8370960b))) (q (q (w 0x5d2584c1c1058d 0x1b5425584a702aa 0x1dc43f087c90ec6 0x122c1ce84c70eda) (w 0x1b5613682de82ab 0xaac172826905c5 0x194c3b8c2270edb 0x15b42c947c98c32)) (q (w 0x2c3631a8aec9617 0x2c1a587c63505c9 0xb1a583c2e50eda 0x29641fd4a5194a2) (w 0x1cb6397872c9623 0xf3c589c56d0b29 0x1db43c98b06962b 0x712583c2ab058a)))) (q (q (q (w 0xb1c25d8b178762 0x2c6e50e86c49633 0x160258ec0bf0c55 0x4b430886c5143a) (w 0x1c0794a1d9576 0x14416f4abb801a 0x2c8629584b8963f 0x2c8e1998325044d)) (q (w 0xd0a592c0e11559 0x2b22593c21d0446 0xda416e4ac98916 0x1b6639786d89653) (w 0xea42098a110e65 0x2cae30f858c9423 0xe7449c4b2d8cde 0x91c0e24b2f921e))) (q (q (w 0x175432a4b31805a 0x18162e886048cab 0xfaa1f7c39107dd 0xe542b943eb8722) (w 0xef61c783bc872b 0xefa1e2c38f0789 0xe3c1e043bf871e 0xf0e1c783c28783)) (q (w 0xfb226cc4e309b1 0x173c2f843ed8722 0x17c62e889fc8ae7 0x177a4fec63105c9) (w 0x171c2ee45df8b8e 0x7760cd81dc8bbb 0x77a0f0c19b03c1 0x67415441df8336))))) (q (q (q (q (w 0xea61c383a88553 0xf721ecc38907b1 0xe241ed43dd8712 0x6c60cc81b087b7) (w 0xe9a2fdc5c90bf5 0x17242fc43a7870e 0x15be2e5856e8bf3 0x6d20d9c1990365)) (q (w 0x41447941b58332 0x8fe19c823e91e7 0x25ca50fc635143d 0x172456e49738846) (w 0x1e4e3b6879295bb 0x287204dc00f0135 0x1a6c0024a1d81ae 0x1a4e34980048d37))) (q (q (w 0x8a002c6990009 0x1a9401146998d42 0x8e35580228d43 0x86a023c6b1008d) (w 0x1bd410d46a58de6 0x8f637e823c8437 0xaa2355c6ff0551 0x1c0c15446b18e02)) (q (w 0xbd638d82f48553 0x104a379c74b0825 0x1d4420946f58e9a 0x1bfe3a984128dfb) (w 0x10ea209c7550825 0x1d6422e443b8eae 0x1c063bc84fa88bb 0x15ba27dc77b09f5)))) (q (q (q (w 0x1e342b747038f1e 0x1c6e3de86168adf 0x185a3a5c7c10c2d 0x1f5432746178f7e) (w 0x1b4e3f086d28c9f 0x1a62380c7e10e01 0x1f6411e46998fb2 0xbd63ec82f4847b)) (q (w 0x13ea21dc7d90875 0x1f6438d44fb8fb2 0x1ae63dc86b88e37 0x1b12350c7b90d41) (w 0x1e2c36b46c58f16 0x11e3c580468daf 0x1aea368c72f0da1 0x1cbc01146bb8e5e))) (q (q (w 0x1cbe3e887388047 0x1eba39cc7d10f05 0x1f44352474d8fa2 0x1bce3e886f28d4b) (w 0x86a349c7d30d25 0x1f4c37a421b8fa6 0x1b763e186dc8deb 0x1cca373c7c30dcd)) (q (w 0x1f0c39e47338f86 0x1aae3e186aa8e7b 0x1236fc7b50dbd 0x1ed437e40058f6a) (w 0x1cd63c387348dfb 0x1a6a3a8c7870ebd 0x1e1c37f469b8f0e 0x1b8e39186e28dff)))))) (q (q (q (q (q (w 0x4a35ac7230d69 0xe4c009441d883a 0xe3e1c780128727 0x4a391c85b0025) (w 0xe14009475391e2 0xe461c88012870b 0x4a20bc4170025 0x21dc00944238846)) (q (w 0x1d5e47480128eab 0x4a3acc8dd0025 0x2314009475f91c2 0x1dee47d80128ef3) (w 0x4a3c1c8ff0025 0x22b4009478791ca 0x1e3647680128f17 0x4a3c7c8930025))) (q (q (w 0x207400947af8ff2 0x4600884268027 0x109a005c00b084d 0x67c381400f801e) (w 0x15be0cf856e884f 0x25ca381ca1f05b9 0x1c04d47b58832 0x1ee60d48a908137)) (q (w 0xae23dec1a90b09 0xe4a3dfc1a9139a 0x12e425f849b0766 0xa7c38747c18a56) (w 0xaec0d387c38542 0x257c3df47d1857e 0x4447b47bf93aa 0x1f4e4a4800b001e)))) (q (q (q (w 0xaea3eac71905a1 0xabc16347d99392 0x27bc31e47e1837a 0x8c421986ce8ff3) (w 0x20762bf85810b8e 0x216e44a83cf1139 0x132c24983d10d29 0x11c421d4877898e)) (q (w 0x176428c839b0106 0x24ec1ce89108877 0x22b60dd82c69127 0x1a244ab48c58556) (w 0xe4a470c68b11bb 0x15a2472c9f303ce 0xe5c25e48e988f2 0x23c601882c291db))) (q (q (w 0xe9a47dcad5055a 0x123450548ff8e62 0x2a3c1684973891e 0x273606b84ac9393) (w 0x4d44f7ca630959 0x26844fc82ba93e7 0x90c4e849f993aa 0x18fa121c6770ce6)) (q (w 0x1c3a4e8c62f09c2 0x71250fc1d103ae 0xb0c16280310492 0x2a3e33b86730c46) (w 0x23ee15688fb0589 0x135a548c0fd0d29 0x34c09a4ad58c42 0x2cd60ea8b0a9667))))) (q (q (q (q (w 0x3f459bc2a505a1 0x4841b482e09673 0x22f442686370556 0x2cf606584aa9677) (w 0x214259fc50b13d9 0x4ba5a0c8c106d2 0xb425a1c0d101f6 0x25ac2548b458c2a)) (q (w 0x4bc35f86bd1342 0x194c3394b478206 0x2d2e223808c9693 0x60e3fb81831031) (w 0x16525a6c0350781 0x2d462b68b4f83aa 0x2d4e07380ef0709 0x12e25aac5351355))) (q (q (w 0x15643e94b5781de 0x33434d45598ab6 0x3c00887788ab7 0xe741ff4b598016) (w 0x3c3c14b5b80e2 0x2a425aec9510016 0x6143f64a91820e 0x48c3c1418f831e)) (q (w 0x2d8608182d096bf 0x12ea4d6c11f1359 0x47c47b4b638196 0x48c5614b658232) (w 0xe2c1c384a69587 0x2da606b881896cf 0x2dae37987a90bbd 0x2db62e38231085e)))) (q (q (q (w 0x8c45b5c5c716d5 0x1d6e379875a96df 0x1cda5b8c2310bbd 0xe1c00f83a70d3a) (w 0x2dd615582c496e7 0x28ea04ec36f0139 0x296a5bbc389070e 0x172c2bf4a5b8342)) (q (w 0x17441368a0e96f3 0x2df6309859496f7 0x2dfe091811b0ef5 0x2e0612b825505a9) (w 0x2e0e0cd81990401 0x2c2a5c2c0430b29 0x4d212cc25904aa 0x1f2a5c3c06501b6))) (q (q (w 0x18f42bf8b898f2e 0xe8c4b94b8b8ada 0x2e365b384a9095a 0x20b25c7c45b0b21) (w 0x2dd25c8c331065e 0xc40e24b938662 0x2e125cacb930586 0x1b1c3e740418082)) (q (w 0x2e5e31e8133170b 0x8025ccc56d0af9 0xcc45214b9b80e2 0x2e7e21b8b6a973b) (w 0x2e8621884370b09 0x1dfc06880cd0a39 0x14763a786fd0d2a 0xb245d1c6230ce5)))))))) (q (q (q (q (q (q (q (w 0x2dca5d3c331174b 0x2e441654ba9894a 0x2eb621b857c9757 0x12f25d7c56d0081) (w 0x1c41fe4bb1892e 0x2de62e38b789767 0x4d25dac035071d 0x7b41734bb780e2)) (q (w 0x2eee2f381c49773 0x2e745c980310cee 0x29da5dfc331177b 0x2dc2544a7780b6) (w 0x3c3ab40b781a2 0x8125e0c00b0022 0x269a5e1c1ab00ca 0x4ba4d3c49709be))) (q (q (w 0x18dc1724bc58d8a 0x2f26077877a978f 0x2f2e36186ef0405 0x2f3609a8a670409) (w 0xb9a5e7c287044d 0x234c5ac4bd18242 0x2f4e0d0858496b3 0x1a8e215842f0d45)) (q (w 0x15f25eac7cb0c79 0xb4a5ebc5c70b96 0x1e8c3e54bd98206 0x441c847cb8c7a) (w 0x1bfc3d585dc97b7 0x2f7639e874e8f57 0x2f7e13c827d0df1 0x44005800f0f0d)))) (q (q (q (w 0xd9c1c14be19252 0x2f961b4838297c7 0x2f9e31b8ac309a9 0xabc0738a511631) (w 0x48c26b4b199306 0x129a5f4c63707c6 0x194c33a4beb891a 0x2d942ac84d297db)) (q (w 0x2d963ce82028ab3 0x2fbe361874507fd 0x8025f8c3a107f5 0x15b40ea8581149a) (w 0xcbc0768b7497e7 0x2fde0ea820097eb 0xb525fcc6230585 0x11642ca4a6194c2))) (q (q (w 0x2fee0ea856d166a 0x2ff607c83c709a5 0x40c099896d0d21 0x2ffe2f9868292db) (w 0x12e425d84430781 0x300e00480e71803 0x4d2602c6530ce1 0x7145214c079636)) (q (w 0x712604ca210676 0x19c2605ca43149e 0x89c5078c0d8bce 0x13440298124981f) (w 0x73c1014c1189aa 0x304e0078bb4839f 0x1baa60ac7190f4d 0xcec5d246978d2e))))) (q (q (q (q (w 0x2e0c5268580982f 0x2d72526c199033e 0x12e25aec9510022 0x2a5260cc49709c2) (w 0xcec4ec4a958696 0x7545b285949837 0x299c0994b658ada 0xa3c5e74c1d8406)) (q (w 0x307e197882e979f 0x15f2610c16901e5 0xa5c4034c2392be 0xf7c1f18bda984b) (w 0x309e073839097b7 0xe52614c4971305 0x23c416243958ba6 0x30ae07c82d491e3))) (q (q (w 0x1dc1d7847f0809 0x13fe27f865488ff 0x19561f1812309a5 0x1e9a616c49f0725) (w 0xdbc5764c2f8d8e 0x30c62278be095db 0xb0a619c1031085 0x187433888f11776)) (q (w 0x1cfc1ee4bbb8c32 0xe6c2ec857c986b 0x40c1a582d0986f 0x134261cc6150697) (w 0x11141e04c3b878e 0xf6602283d8987b 0x1a6c54881db05a5 0x16420edc6f90dee)))) (q (q (q (w 0xb1a22ac45508a2 0xfdc46d4c3f8342 0xb7a620c389070e 0x8dc0d84c4383c6) (w 0x166c23183ea988b 0x311e2af86728b37 0x12fa0aac54902a9 0x17843374c498a56)) (q (w 0x2c0e31a8b029897 0xf3c626c39d07f5 0x31462eb857c989f 0xfaa629c5e70ced) (w 0x71262ac4d508c2 0x2c5a62bc0350b16 0x1cc41d44b178766 0x29440e247318d1e))) (q (q (w 0x9c436a4c59858e 0x316e24b84d68dab 0x27f258bcb17097d 0x2c7e1558631163e) (w 0x183262ec9f11629 0x273262fc5d708da 0x1440f849cd873a 0x318e0e582dc98c3)) (q (w 0xb7c05c80510ea9 0x8dc5b54c6585c2 0x3fc084869c98cf 0x31a63a7841310ee) (w 0x31ae265899b0b21 0x165236ec6dd0e9d 0x125c25b4c6d9336 0x15b41ce89e498df)))))) (q (q (q (q (q (w 0x13a41d884b698e3 0x2c5e2748b1698e7 0xb1a4e5c4dd1395 0x27c454d4b17962e) (w 0x9243b84a9b92ca 0x19cc33b86190ca6 0x98c0f847719486 0x13ac4de4c7585ba)) (q (w 0x31e6295867698ef 0x2832571cae30955 0x3a45844337866e 0x31f60918c5a98f7) (w 0x15a263fc69f0955 0x12a2640c55308ee 0x1322641c4f309ee 0x2f8c5774c858216))) (q (q (w 0x25ac3e24aef8706 0x15c62b8862a990f 0x23e2644c29d0575 0xcc25c4c8b8ce6) (w 0x27bc0974c8d896e 0xb141578bb4991f 0x3540974bb58596 0x13ac5a984b89923)) (q (w 0xa6c1a588c296a7 0x6ec4ad82c7065e 0x5040a1883b070a 0x21d409780d71036) (w 0x14045a988df00e2 0xe241fd41438a0a 0x32c535434b870e 0x2d4c46f834b0286)))) (q (q (q (w 0x1c6408585010a0a 0x1dcc3a287770d8e 0x50e1c4838b190a 0x37446f84eb0971) (w 0x50c448812f0196 0x236c64287770d8e 0x1404282838b0712 0x26620a1c8e30216)) (q (w 0x50c281850109de 0x32120a1c8ab154e 0x25c21a5c38b0712 0xd2c3bb86c701ae) (w 0x277415d495b9036 0x324e34288fc96a7 0x270c47c4c9591f2 0x325e28085071926))) (q (q (w 0x259464cc7c50c79 0x50c64988f49937 0x12142718568993b 0x1ab44e28962993f) (w 0x374255876b138b 0x3c2650c3870716 0x12e425b80bb0066 0x238a651c5010a0a)) (q (w 0x259465184dd190a 0x206c06a82bb0e0a 0x237c3398303066a 0xe2464e88f91942) (w 0xa7428085070716 0x23d44558c971122 0xecc25f4c978286 0x35440d4c9d81d6))))) (q (q (q (q (w 0x19cc18183350576 0x15f44734ca191f2 0xe341c385d70bc2 0x329634488fc9947) (w 0x329447a4ca79186 0x325c46181431953 0x4400583848287 0xaea655c479192f)) (q (w 0xcbc0a74cad81c2 0x2e242c04caf85f6 0x18cc26b4cb18c7a 0x32d63e3863c9967) (w 0x2d3a65bc3350ced 0x19ca65cc38d0712 0x12046554cbb866a 0x32f664d8c849957))) (q (q (w 0x32c265fc3310595 0x239c0d0838d070e 0x330e1d884ba9983 0x194c662c18d0299) (w 0x178433b86710a66 0x50c1988cbf1982 0x170443a4cbf992a 0x1f144f88cb91983)) (q (w 0xbfc4784cc78c7a 0xe1465780e9029e 0x3a60a18cbf0176 0xaec320865b1915) (w 0x1dac3b186ad0f76 0x59407588df0956 0xe341c3838b02c6 0x6340a541638196)))) (q (q (q (w 0x2ec448829d02c6 0x50c05d83851156 0xcd464a416381d2 0x137465e88e282cb) (w 0x1eec3c88ca285ff 0x14dc33986770c82 0xe2c0b28c9311f2 0xe2417f4165871a)) (q (w 0x1ab4650465b8716 0x12e465186210f36 0xa74295865b12f6 0x19642be465b8cae) (w 0x1c1438587bb0f2e 0x196c47c831b0576 0xe2c0b2881b01aa 0x22ac14e838d070e))) (q (q (w 0x58c47380e91122 0x5964d08cb482c7 0x237c32cc0dd0ff1 0x22441c3838b02c6) (w 0x1d8c5b3416381d2 0x142c32088df0f76 0xe2c4db867118f2 0x331232dc5e1071a)) (q (w 0x23e432d82fb066a 0x22ac14e88fd0d0a 0x50c0b180e91122 0x50e3ea877681d3) (w 0x1e6a074c0e9194d 0x19043dd41639512 0x54232dc38d0716 0x1ab43cd47d5830e))))))) (q (q (q (q (q (q (w 0x6a42c182bd1513 0x135a2c1c38d070e 0x1352230c4d508c2 0xaea645c62f09c2) (w 0x26a2649c7bb0e0a 0xa745b049a989ca 0x26a631789a89943 0x328e25c84430975)) (q (w 0xfea655c8ef1955 0x28b451d4caf8e8a 0x21d465c8cbd8f4a 0x236c2d385bf11d6) (w 0x23d41c383890b7a 0x3282074c8ab01d2 0x64c40d4cbf86b6 0x134402984d4998b))) (q (q (w 0x332e1f384d29993 0x14bc0a5800f023e 0x236a666c00d0a66 0x28b44dc84e71476) (w 0xe2443a8cb90f4a 0x169c47585bf070e 0x138466444e79156 0x1c5a4dcc62f092e)) (q (w 0x14426b4ccf8dae 0x32e42df887499a3 0x334e1a587730f46 0xf0466ac4450cdd) (w 0x17941e04cd78c32 0x1b40994cd98bc2 0x238c66988ea99b7 0x139e45584e70b4e)))) (q (q (q (w 0x334e24b84df16a9 0x141e3298507029d 0x522654c4e71951 0x337633982fb031a) (w 0x141c2958ca91186 0x237a654c0e9001a 0x256e4558ca912b6 0x256c65281931185)) (q (w 0x52a4adc4e711ea 0x19ca281c5030aaa 0x3372654c14905f6 0x3332283c00d0a0e) (w 0x140c28385010ac6 0x329c00688ef0326 0x139c47a895b11c6 0x188466440e981d2))) (q (q (w 0x333c16845018c32 0x15544d6450382ea 0x23d40748c948a0f 0x35c66240e989ce) (w 0x237c1c3838b0956 0xe2c1c4816505fe 0xbfe65288c31156 0x236a4adc00f1955)) (q (w 0x1e9451689ad96ee 0x16d447588751972 0x2dde455859f0b66 0x22ac2d48cc711d5) (w 0x1d44036847491d7 0x1026204840d0dc2 0x8dc20489ad0361 0x16042be8c4107f6))))) (q (q (q (q (w 0x1f1c3e6895f145a 0x239c47588db0c7a 0xe1c000838916ee 0x325a000c2b7071a) (w 0x178460241b1801e 0x11e4477895a8813 0x6c647781b0881b 0x27d23a8c49b1985)) (q (w 0xe2c32c48eb8a9e 0x446f8891070e 0x26b65a984aa92b7 0x32c1a58a650575) (w 0x19cc59088e30606 0x1a1447c865111d6 0xbfc074849911fa 0x444888ab053a))) (q (q (w 0x160c66040e992b6 0x178422288e70782 0x32622c1c66f0bae 0x12dc06585830cb6) (w 0x160e14e8b21191a 0x20ec13a81cb1525 0x15a42ab846906fa 0x10340d882870c02)) (q (w 0x19cc47185e51646 0x160c31084970cde 0x1a1434488f91186 0xa741c588ef0712) (w 0x224417f80e911fa 0x64ad88ab0002 0x256c000852b1929 0x3a666483908003)))) (q (q (q (w 0x12dc0d8c6210cdd 0x103621e844105ff 0x23d22c1c34d05a1 0x26da000c00109ce) (w 0xa744c244e78676 0x20ee28085088cb7 0x15f2455c1f50b89 0x31ba477c38d070e)) (q (w 0x127426a495b8762 0xe2464d84c893eb 0x14ac25b4a658716 0x2dde0f482e29527) (w 0x206a602c1bd1425 0x35c1628c41865e 0x31be00082ab0196 0x1d7a64ac97905a5))) (q (q (w 0x246c007800b0022 0x13541f48c2c992f 0xa2a616c63309a6 0x18d416f42838506) (w 0xcc25a83c48517 0xf3c0fc83fa994b 0x13cc2094cab962a 0x18cc4d34cb9886e)) (q (w 0x20644e7888e934f 0x2062660c0d701ba 0x9740ee4cc58676 0x2fb212ec5910b2a) (w 0x23aa5f6c2270656 0x3a475c521093a 0xb42663c47708fa 0x25ac0858ccd92f2)))))) (q (q (q (q (q (w 0x941074ccf92ca 0x9c1074025805a 0x1f0c15d4cdd8062 0x26ae29489aa8f87) (w 0x259416980450991 0x4543e787c50e32 0x18c44338b06822b 0x33865c2863c99bf)) (q (w 0x122c57d4ce3825e 0x2c544cd84ca95f7 0x2f8c1134ce5879e 0x2a3c10586530492) (w 0x18fc25886730cee 0x219c5c98331173a 0x3e466f4ce78c62 0x337e09a81330196))) (q (q (w 0x293c16280b90e45 0x2c7c16f81e3141e 0x18c4155886713fa 0x33ae66e88c499d3) (w 0x33b642e8ce510c9 0x170c2d6854910c6 0x66c09188610b72 0x16b46764cef81f2)) (q (w 0x170e2a4819b0b86 0x2e43f0886110c6 0x33ac67787230236 0x55442e47e181f2) (w 0x2a9c277885f10c2 0x3024408863f09d6 0x21b43f085b110c6 0x9a413280f91062)))) (q (q (q (w 0x18c410e876d06de 0x170c47d4155868a 0x3e4431837506e2 0x48c430811d1062) (w 0xaac16280b90e46 0x219c0aa8a0f149e 0x33bc0b48a8e86e3 0xdc442c8ce701e6)) (q (w 0x2e4391811d1062 0x283c52782ab058a 0x2c721b8c86702aa 0x89c391839505fa) (w 0x219c0db81e703d2 0x7c217ec6310556 0xdc417182fd0b4e 0x293c162863110da))) (q (q (w 0x219c0aa8a0f0586 0x2ad407942fd8556 0xaac1628a4f0c62 0x55450782fd001a) (w 0x14cc3b842fd90ce 0x283c436837105fa 0x5562d8886702aa 0x1c45c18a6719bd)) (q (w 0x21740aa8ce910a6 0xdc65c982fd8b7a 0x1c8c527833105f9 0x27f458f83710172) (w 0xe74526415582aa 0x1684429886300e2 0x2b4c2ca42fd8b5a 0x122c17e8865079e))))) (q (q (q (q (w 0x13bc430885f10ba 0x66c31f8aa7156a 0xbf607c8631033e 0x26f21b8ca671705) (w 0xdc409a45ad89ca 0x16f442e837180e2 0xd0406585bf10a6 0x5544338a47064e)) (q (w 0x27f431882ab0eda 0x1b1409a415585fa 0xdc606583708683 0x214c1b885bd10b9) (w 0xb1416182e3040e 0xbf431882ab02aa 0x66c1e7859482ab 0x66c5cd419f833e))) (q (q (w 0x3bc45642078332 0xdc609189ba85fb 0x5542e1c68510d1 0x1dc626f8c288e47) (w 0x338a3f0c39d0b01 0x1c8c436486381ae 0x6dc1058aee8e47 0x21ac4338331173a)) (q (w 0x1ac100420b8e46 0x6543f781990336 0x1fbe3778bd48e47 0x21a410588530e46) (w 0x1a24436420b82aa 0x21640aa88690e47 0x2e1409a41558416 0x219e34488688417)))) (q (q (q (w 0x338a456c0cb19c5 0x15fa4ddc0cb01f2 0x59425449fd8bae 0x299e0358134949b) (w 0xb4a569c629058d 0x6740cd863d190e 0x40c0c688308337 0x21640aa88570336)) (q (w 0x28ac26341558e46 0x125c26f8cc28337 0x1e9c37882068e47 0x21942df819f10a6) (w 0x67e2de85a710ba 0x21a2103caa710c2 0x2c620aac20702aa 0xc0c4f648538936))) (q (q (w 0x2176299867290af 0x32d2250c0cb0941 0x67c433486593aa 0x35453d8c90833f) (w 0x20c408281931022 0x21540cc819d031a 0x21b40cf885902aa 0x20464ee84a8833f)) (q (w 0x2c82418c36705b9 0x217c42cc49709ba 0x67415e8a750196 0x21540cf88610332) (w 0x81c434886502aa 0x66619a89d882ab 0x170a0aac15510d5 0x5564368155040e))))))))) (q (q (q (q (q (q (q (q (w 0x109a0cec38d0add 0x110c652419f871a 0x109e24b8c8a840f 0x256a283c4e30a0d) (w 0x18d4576456f89be 0x103621f840c8b87 0xdc221fc63718f9 0x171c65c43718c6e)) (q (w 0x1ed629287b490ab 0x32023e0c4e90f81 0x294458b485f89c6 0x3d400480f690c3) (w 0x3de24d8c0281eb 0x2e72351c42d0d45 0x346104865836e 0x15b450c4867800e))) (q (q (w 0x554069855a90d3 0x139e29984e68ab7 0x273a435c0111825 0x14dc076833b15d2) (w 0x18f44fc87c690db 0x1f663ec863c92b7 0xba405980410e1d 0x7f415e82b904ae)) (q (w 0x1bc43568a1705a6 0x5540ea829d0e32 0x7f411682b885d3 0xa7437886ad05d2) (w 0x1a5c0fe422d83aa 0x2cd40ea825904be 0x104059869a85d3 0xaf42c082d3003e)))) (q (q (q (w 0x1bac4ea895f12d6 0xb34000829d0dda 0x5540ea81a90ada 0x8b400b82bc803f) (w 0xb34000829d0d5a 0x1914247874a8167 0x10cc5b8869b074e 0x15fc40e801907ea)) (q (w 0xf4059879b0b02 0x1ea400f820103fa 0x437c86a50e6a 0x7542ca8bfb059a) (w 0x6a414e82e90ada 0x7e0aa8b350b92 0x8b632684950e95 0x191c1d389730e95))) (q (q (w 0x10cc3a78b6b0e66 0x123447f42e982aa 0x1934116874b0d1e 0x10cc118801f05d2) (w 0x1e6c2c0857f07ea 0x2fec16680010166 0xf40fe8b350b92 0x15b40ea85950402)) (q (w 0x1ecc2fd40b382aa 0x8c60cf87ba845b 0xba60eb805b0401 0xafa1d3c1550e61) (w 0xc0c254849593ba 0x1a5e33786710a16 0x7140b680090fa9 0x188c4f3470f9662))))) (q (q (q (q (w 0x32c06b8cc11032 0x1cce29988188e63 0x273a398c0d70e62 0x2a3a293c6510a4e) (w 0x1cd619d89b70b7e 0x1cd23a5c3950c55 0x1c44f947358a66 0x1d963b28b148fab)) (q (w 0x16fc43987310fa9 0x23242de8a27118e 0x160247fc50b0b62 0x27c43a287971956) (w 0x122c51887630ece 0x14bc5ac49cf8ada 0x1a94153861693bb 0x1904507868f04a6))) (q (q (w 0x25cc33786770f52 0x6ac0d285d70bbe 0x15f4217845107a6 0x1e5c5ad8a3b0b02) (w 0x27343b387690e8a 0x195c46188d111a6 0x1642217c1550ada 0x2dac1e588d90bea)) (q (w 0x1e8c2c0857d034a 0x15b432b88c30f2e 0x122c55388ca93cf 0x1cc44f3876715a2) (w 0x23fc217850f0a2a 0x1cd440c88c9144e 0x169c46785bf10e6 0x16f446385b1119a)))) (q (q (q (w 0x1cc62228676885f 0xff239ac9d11195 0x14f4516856908da 0x42c58a86a70f4a) (w 0x23fe03883cf03aa 0x14ac47f89bd1151 0x10bc39a88cd09d6 0x231c2d388cf0b62)) (q (w 0x10be2df88730b7a 0x1cd64b589651929 0xf3c09889751909 0x132247fc10b00e2) (w 0xf3c4f3c49301fe 0x28ae13b8c5e9433 0x29d615e8a890b01 0x29ee097897512b9))) (q (q (w 0x2a2601a858b0781 0x15b4576c3cf0b21 0x2c5e085813095df 0x19da58cc9351781) (w 0x15a258ec5e70672 0x131a598c48509d2 0xf545054b8381fe 0x5544ae84c501fe)) (q (w 0x1bd43c2854c9417 0x2e6e1e784c8970b 0x129a5e0c0ef184d 0x1a741d384130a1a) (w 0xa941694bd582aa 0x8ac0da4bfb821e 0x18f439a87c48457 0x326c4ae4c038216)))))) (q (q (q (q (q (w 0x304e07c8ce49813 0x83a613c68516b9 0xf0425e4c298526 0x2c00887ae98bf) (w 0x2a4a3d7c807001e 0x257c3dc4c7d89ba 0x1f3c3e386ad190f 0x134a645c0dd0c7a)) (q (w 0xb5264ac049009a 0x131a64dc35b0226 0xf6a652c1050a82 0x36c34e8cab8e7e) (w 0x2d0c099812f007a 0x1b1c4b28c8502aa 0x122c31e87cf0f8a 0x15143674b43820a))) (q (q (w 0x12f265cc1550a7e 0x41409946258c4a 0x2a060aa8a809983 0x1b32557c155155d) (w 0x55457e46cd82aa 0x2b760aa8adc95fb 0x287a3e8c1550fa1 0x55440e4a1f82aa)) (q (w 0x1a3e0aa868e903b 0x1a4a002c1550009 0x5544b9469382aa 0x1a760aa869c92e7) (w 0x1a6a34ac1550d29 0x55437c469b82aa 0x1bee0aa86fa8df3 0x1a9237bc1550ded)))) (q (q (q (w 0x55410d46a582aa 0x21de0aa88768437 0x1b3a5c6c1551719 0x5545ef46cf82aa) (w 0x2ea60aa8ba897bf 0x2dca28ec1550a39 0x5545484b7382aa 0x76e0aa81da9523)) (q (w 0x1f0a634c15518d1 0x1ba40ef415582aa 0x1a6c37c41df8d36 0x337e34a87b28f87) (w 0x339e49181a910f9 0x177a1f9c3f30b29 0x15b4434857f0866 0x78c1714ce98352))) (q (q (w 0x19d45f686190c46 0xb8c0f182268ceb 0x2fb630c86230ca6 0xc4016815102d9) (w 0x1b9c0ee41518012 0x18b44a2416d8dee 0x33ae0858a7a8dcf 0x1a742094ced81ae)) (q (w 0x33c6309859299df 0x1c64679c9f105a6 0x135267ac7cf0f8a 0x33de24f86370236) (w 0xaf2221c4430e61 0x188c33747318352 0x24444b7890099f3 0x33ee4578895107e))))) (q (q (q (q (w 0x37467ec0d51041 0x2926524857c99ff 0x31e0638505029d 0x53e61683eb09a5) (w 0xcfa282c10514f5 0x32b2680c21d0446 0xe646774cad8622 0x2dde31a8b769a07)) (q (w 0xecc25f80270809 0x341e07784bc9a0b 0x342614e810b05a1 0x342e2a48105098d) (w 0x1f1c35689a11471 0x1a144a64d0d8f9e 0x173c2ea86709a1f 0x34460d482048bab))) (q (q (w 0x1cf63a7873d07b5 0x344e48d8afb1215 0x285a68ac61d11e1 0x75452f4d1783aa) (w 0x30960358c2494bf 0x4ca68cc1d514c1 0x75445d82dd01f2 0x1b1c37882030396)) (q (w 0x242c037863d0f9e 0x22141bf82770b66 0x109421082970f5e 0x346e2d889490836) (w 0x22ea68ec0dd0261 0x347e0e581d505be 0x300a68dcd1b1269 0x7c416f4c0383aa)))) (q (q (q (w 0x348e0ea82029a43 0x347e31b82ab1a3d 0x228468f8d231175 0x347e10282030352) (w 0x347a612cc251109 0xdfc13b8c250fde 0x10842128be1110a 0x7a68fcd1b0836)) (q (w 0x345c15c83530472 0x27c44b589d5053a 0x1bb44af857f0dd6 0xb8200fc56d0352) (w 0x15fa691c2df18c2 0x2a9c5f0416382c6 0x349620d8421084a 0x348268fcd1f1292))) (q (q (w 0x2c7e3188b1f0556 0x8944a68acd0ba9 0x34860388b648bab 0x1cd416a86811615) (w 0x80c375896b13e2 0x1ebc0ea810b00d6 0x2c7c45d8d27852e 0x108420d822504ee)) (q (w 0x22142c7837f084a 0x2c7e68f89511a36 0x345668a86851599 0xaac1728c6105bd) (w 0x1a145ce894c98c3 0x34a634082d4929b 0x108420d82771a4d 0x347c4a88d1b084a))))))) (q (q (q (q (q (q (w 0x3452693c8851176 0x7144a64d15844a 0x25246938c611a2a 0xdfc1128221163e) (w 0x254468d85750b1e 0x1bc46128204929b 0x6a413b863d0f9e 0x253445088851a36)) (q (w 0x2ad42778d12963f 0x1b146484c258352 0x3092689c70d18c3 0x7fa612c0f90c62) (w 0x2c543d787a700de 0x106c13b87e3052e 0x221468d84250842 0x309416e81cb1a3e))) (q (q (w 0x2c7c4a486310c7e 0x22840d48d1f06fe 0x7fe68d8885129a 0x22ec0ea801f03f9) (w 0x253445081a903fe 0x25444428d1b04ee 0x42c39a41ff8526 0x1e9e34e8caa8e6b)) (q (w 0x654099806d0f5d 0x253621284210836 0x32121dfc033077d 0x252258fc2d30c2a) (w 0x7fc49f863d0b4e 0x2c640378d10984b 0x106c2d4859f1216 0x175445084250842)))) (q (q (q (w 0xa5c14987af110a 0x25442d389490d0a 0x1094210841b04ee 0x1f3c37881ff127e) (w 0x43c26341ff984a 0xcc05d8390852f 0x234c34489508837 0x2522212c1ff0843)) (q (w 0x10860ff85a70842 0x1c640858b451909 0x2d163e289650f9e 0x3232612c49718f9) (w 0x252263ec52b092e 0x2bcc25e4cab8d12 0x345615582de95e7 0x346e58984c305a9))) (q (q (w 0x347e11982390afd 0x18c415580c305c5 0xa7c1508a1e8187 0x34ae1ce88689a4f) (w 0x1c640ea8d1b1805 0x300e3e289f10f9e 0x22842628a8d1a55 0x2ad448d80c30916)) (q (w 0x2582061c929079e 0x62c4254d1b820a 0x130431880c30a92 0x30c69088ba8187) (w 0xa64442895104ee 0x1f8c1e785b1126a 0x24fc11281ff0442 0x30e2df8d250842))))) (q (q (q (q (w 0x32aa112c0710409 0x25440ff88d30186 0x7fe02a8cd08187 0x30a02ac05507d5) (w 0x2c5469242098412 0x24d454c86eb13e2 0x24fc13b85b10fc6 0x221421289490396)) (q (w 0x30e10484210186 0x1ba2104c9651735 0xafa14cc25d0d36 0x158c31f44218342) (w 0x17442b3860c884b 0x159e31f80c30b9e 0x165403787470f49 0x11b424381d5100e))) (q (q (w 0x16fc30683cf110a 0x30c2e785d10fc6 0x24fc45d89290ada 0x159c31686310c5e) (w 0x1bc2d8893480df 0x159e06e89f880df 0x27ca3a3c1a90571 0xe7425547e3873a)) (q (w 0x34863e6863c99a3 0x212c2aa84dd09a5 0x3e408581031252 0x246c3e786c7129a) (w 0x2ecc1e3893516b6 0x252431e87cd145a 0x1834442846d00de 0x212e06185cf0ba2)))) (q (q (q (w 0x22842eac6850ba9 0x18d42ce81cb14fe 0x2ecc1e3884b1176 0x1f3c3e686f1145a) (w 0x242c44280710c7a 0x167c2d485ab126a 0x1bc4a489510ba6 0x1744306846d11a6)) (q (w 0x343a425c0c30b9e 0x22161ce891b184a 0x254245dca910ded 0x175603789490baa) (w 0x25242da88851269 0x1834242890b00de 0xe5c06185cf0ba2 0x24d601881c2910b))) (q (q (w 0x137424b858d0976 0x8862e985cf0442 0x88448d80dd0269 0xe5c49488850b8a) (w 0x28b41fe83ff079e 0x18f43e787cd0d8e 0x201c03685d51142 0x24fc24284871216)) (q (w 0x1744306846d1096 0x234c4a880c30b9e 0x4ba061c06f1292 0x31142be40fd81fa) (w 0xe744fc42218b02 0x14345f545cf81ba 0x1a943d445d1873a 0x175650f85948ba7)))))) (q (q (q (q (q (w 0x1a960d2827d0409 0x9723adc75b08e9 0x15b45d784c30216 0x3fc0688130900f) (w 0x6ac1d285809097 0x75c1eb8b12910b 0x25440378caa9143 0x3744ad406f8186)) (q (w 0x234e03883fe8187 0x242e37b81d30d29 0x246e07f81090d39 0x2c7a494c3030ced) (w 0x24fe085803d0076 0x25261a783470df1 0x276a4a6c533196d 0x2db42be40eb81d6))) (q (q (w 0x72c0d0820e92a3 0x276e2da81c892b7 0x2a4602d81090261 0x2c7e01e80450405) (w 0x4146714b6d87b6 0x1a741eb84c8975f 0x13cc5f54c459236 0x2fae39b84130752)) (q (w 0x2ea4380c2f30e01 0x177c326857d0f76 0x31143d6856d1416 0x122c4b280d101b6) (w 0xe8c5d684a68c9b 0x80c3268a1e9753 0x25944ae81290d4a 0xde2326c0d101b6)))) (q (q (q (w 0x1cb415482ef05d6 0xbc4176837885df 0x1eea176c4f90c9e 0xfc432682ed05de) (w 0xadc3e786f10e5a 0x26844af856d1752 0x1a5434d848b0f8e 0x1f144f888a101b6)) (q (w 0x1a2c34489450c7a 0x1ac43dd42ed81a2 0xbb4177c5cd0432 0x36c15b848b000a) (w 0x27c4450856d01a2 0x1a244a2863d0f8a 0x2c4c22c85fa85db 0x2dc45c581f71616))) (q (q (w 0x96612c87ad0f6e 0x142c2eb833b0ced 0x2d9c477881b11f2 0x3114344825885e3) (w 0x27c44b282f104b3 0x34406d80d70f8a 0x26844af856d1752 0x193e245863d0f8e)) (q (w 0x164a358c533182d 0x2e3a477c6130bf6 0x2b72589ca0b07aa 0x2d9e58581fd034a) (w 0x222a5c7c6891289 0x2dbc5c54bad8d12 0x13240fd8c8308ae 0x96407f884b12ba))))) (q (q (q (q (w 0x27c44b287cf0d8e 0x12a421883870f8a 0x268424584ab074a 0x1d3a12cc63d0f8e) (w 0x1434a82ef1626 0x2c4e4f889650916 0x207432e82a70f75 0x13240fd84571716)) (q (w 0x2c4c07f884b12ba 0x15b445082590a1a 0x25944af87cf0d8e 0x10c41c387c513e2) (w 0x122c25583a50952 0x9e431e87c71342 0x1bf43bf851a84b3 0x320c3c0851a854f))) (q (q (w 0x259426484c51236 0x12ac21883870f8a 0x1f1c4d0848b0952 0x21440c5880c8dfb) (w 0x1ac425c6890eff 0x2ebc3e786c7026a 0x82c31e4b6f8c7a 0x2de40fc8b668417)) (q (w 0x1bcc1ed854d0432 0x86622b872f0e72 0x8643be868b0a35 0x27c44af87cf0de2) (w 0x10c41c38baf0f8a 0x122c255839d0952 0x18f43e389a11906 0x2de45ee421980b6)))) (q (q (q (w 0x86412c81fb07b6 0x12a4218838712be 0x320c24584ab073a 0x115c31e87c71342) (w 0x424589421980b6 0x1f142878ce301fe 0x12a42558431070e 0x18f43e389a10916)) (q (w 0x2ebc0c3883284b3 0xe942b682591026 0x1f1c4d0848b0956 0x1cbe5b782b70c7a) (w 0x1cbc44085a910f1 0x268424584ab073a 0x1cbe5b7863d0f8e 0xbb441786b1165d))) (q (q (w 0x1cbc06b80cb0aea 0x2382176c6890d16 0x68417647398d62 0xaa410985df1716) (w 0x13cc27c84a70f76 0x163c3e786f10c9a 0x104462287ad0d36 0x35c34582f11626)) (q (w 0x36c4f888a101a2 0x26844af8ba90e5e 0x259415b856d0f8e 0xbb6245863d0f8a) (w 0x193a178c071189d 0xbc439782ed0d16 0xbb631e87cd145a 0x246c34e8b1f0991)))))))) (q (q (q (q (q (q (q (w 0x96c190837885e3 0x1a9410181e1042e 0x115c1ed425b8252 0x96c4ae83218992) (w 0x1a54349871d0dca 0x344178873f01ae 0x2db2326c48b01b6 0x122c4ae84c908ae)) (q (w 0x424345864c8c9f 0x122c178873f0c9e 0x25943e786f10e5a 0x34406d863d0f8a) (w 0x16040d087388c9b 0x257c1c3838d1036 0x35c065863d0f8e 0x13cc12d895c8c9f))) (q (q (w 0x104c38e86e50a1a 0xf441e486950d26 0x28c43518bd71476 0xbc43268b5b073a) (w 0x1cb415b848b0c9e 0x257c4d087cf0de2 0x28b43e289650f8e 0x36c06b863d0f9a)) (q (w 0x1ac4417425b81a2 0x684344864d92ae 0x1bc460481290402 0x35c065863d0f9e) (w 0xbbe2e582ee8c9f 0x4a410081a10c99 0x193c34483210196 0x1a4c39f86e503c2)))) (q (q (q (w 0x1f3c378848b0d3a 0x35c31e87c512ca 0xc8613c80d101b6 0xc84084805b0265) (w 0x96c31e87cf0d8e 0x1d8423a43218d16 0x28ec1e883c90d3a 0xc845ad839d0d46)) (q (w 0x18f43e68a2d0f8e 0x96c14080d101b6 0x2994082884a8643 0x96e12d82810642) (w 0x1a8c5eb84f30a39 0x2d6c1ce8a3107a2 0x1f1c4af89a10916 0x115c06d87cd145a))) (q (q (w 0x1cbc176825a8643 0x104c2e883da84b7 0x2eb2176c69d0e7e 0x1724677425b84b6) (w 0x14760ea8b3517f6 0x1cec0fc8b790de9 0x14743d383db17f6 0x10c41ce83a5127e)) (q (w 0x12a42558b171906 0x26843e786c70e32 0xd2c4f887c712be 0x25742458c8508ae) (w 0x18f43e289650216 0xd241a6822c8a3b 0x22846018b350d2a 0xbb2116c7c513e2))))) (q (q (q (q (w 0xe7419086a317ae 0x257c4d087a716b6 0x115c3e68a2d0f8e 0x29dc176c0d101b6) (w 0x36c068822d0643 0xd2c3e786c70a3a 0x25742458c8508ae 0x18f43e289650216)) (q (w 0x2ef2116c25b175a 0x96e40b88191722 0x96c2ba833b151d 0x143c286898d0aea) (w 0x41411684a90a16 0x18f43e389a11812 0xcc4662425b8916 0x160452d87ba8693))) (q (q (w 0x257c3e284a509ea 0xaa21a5c0cb0f8e 0x2302326c60f0e02 0x192446c864f9726) (w 0xd241a5864d0f76 0x18f43e2848b056e 0x614416434b8196 0x1eea324c8d7109e)) (q (w 0x192428686450c9a 0x2c4c12d80d70696 0x15b44428ba90d36 0x1f1411682b70916) (w 0x18f43e3895f1342 0x3024082810901fe 0x251458788c084b7 0x2364326cb410697)))) (q (q (q (w 0x289c2d488ce8d47 0x1c761988a8e8e03 0xda417247018e02 0x15d4380472f8c6a) (w 0x12ac254850b045a 0x122c12d87c71342 0x1a1446c47018c7a 0x25123b0c8d70e73)) (q (w 0x1cbc427481b8c6a 0x1cbe4a188bf11ae 0x1cbc342864d0ec1 0x3e411687010c9b) (w 0x1c0612d8c09020a 0x804102825503c1 0x212e1a482ca8e5f 0x68406b80cb045a))) (q (q (w 0x36c34986e50e5e 0x96c380812901fe 0x1f3c3788c090212 0x14c45ac47018c7a) (w 0x1c0432645238a46 0x302407c810504b6 0xc4079425b845a 0x338a298cb93173a)) (q (w 0xadc6418b1301fe 0x1f144f888a104b6 0x257c2b68ba9110a 0x122c31e87c71342) (w 0x1c065ba88c08c9b 0xb7c417832f0e51 0x72c2fd8b0a961f 0x2c3e3e289f1161e)))))) (q (q (q (q (q (w 0x2d045878193102d 0xa6c154821711b2 0x13e429f87b10f76 0x1a4c34d840f194a) (w 0x32c06b80d11626 0x22844428ba90c9a 0x8b415b848b0ada 0x25943e3895f1342)) (q (w 0x96c31e87c513e2 0x1df422b86f28c9b 0x10c4641851b0dfa 0x268424584a90956) (w 0x16c09846f38f8e 0x236237ec91b0d3a 0xc1ed4b0f8a8a 0x246c37e873b0992))) (q (q (w 0x2c3c001c4130dea 0x25943e786c711a2 0x12ac2188c830f8a 0x1f1c4d0848b0952) (w 0x6845ce43db8c7a 0x1a8a58fcb791172 0x15142a384c901f2 0xf6c58f800308ae)) (q (w 0x25944af87cf0d8e 0x12a42188c830f8a 0x122c25583a5073a 0x1a8e31e87c71342) (w 0x13245a080f90695 0x259422b85450a8e 0x253a1a5c48b0f8a 0x2d064a58b1f8d0a)))) (q (q (q (w 0xf6c5a0834b0005 0x10c41ce83a50d46 0x122c25484ab1906 0x1f1c4d087cf0d8e) (w 0xd2e31e87c512ca 0x16c26480450401 0x4a439743db8212 0xbb434984c90dca)) (q (w 0x1f3c378848b07b6 0x34406d87c512ca 0x32c42587608d47 0xd2c35181a101ae) (w 0x18f412d864d045a 0x2d9e342851a9683 0x1a140d08c1f0595 0x1a8c06581a11756))) (q (q (w 0x2d0431e834b01ae 0x96e116825b0c9a 0x35c0d08c410595 0x230c25585810196) (w 0x257c4d08387071a 0x1c84652835e8697 0x97c34084130546 0x31145d482d30d26)) (q (w 0x7544508c03166a 0x26843e787190ada 0x115c4f887c712be 0x42c4ae848b190a) (w 0x36c31e87c512ca 0xd7a12fc51d01a2 0x2ea410d8cb90e42 0x80c0d28b4304ae))))) (q (q (q (q (w 0xf4416a86130546 0x74c08a805b07b6 0x1bc438c825f05da 0x1f1c4af89a10f9e) (w 0x122c64284570a3a 0x1f144b2810b12ba 0x2cd419042578c7a 0x14744ae82570b92)) (q (w 0xd2c12d810b190a 0x1f14363896513e2 0x122c31e87cf0f8e 0x270c4444257845a) (w 0x97e0c9881284b7 0x142c38e8889153e 0x26842ba848b0952 0x95c439863d0f8e))) (q (q (w 0x35c12f42ed845a 0x95c116887305da 0x6d410982a8845b 0x1b8427a872f0f76) (w 0x1c41e48c690dca 0xe9c349869b033e 0x42407f810b1236 0x10c44b284c50712)) (q (w 0x97e34288d684af 0xe9a154c4e71275 0xbb61c483cf170e 0x42c00282ef04ad) (w 0x13141c4810901fe 0x10c4176425792ca 0xbb45c3825685db 0x1b1c15b84a90956)))) (q (q (q (w 0x1f1c4d087cf0de2 0x1f144b2848b098a 0x302408480ff0c7a 0xc8628589b685db) (w 0x10ac21a80a90305 0x25c19084a7074e 0x1cbc0e883cf07aa 0x212c1a481a10402)) (q (w 0x26843e786bb0de2 0x1a4c37286b70f8e 0x1f144b284c50712 0x233441c848b0c7a) (w 0x80c10881e08307 0x786397822b036a 0xde20c1c1830ec1 0x84c108823306c2))) (q (q (w 0x20ba108c22b036a 0x1a2c4ab42138552 0x60c34482138426 0x32c06b80db0252) (w 0x3fc085822d05da 0x60e60481050212 0x3fc12b83cf074d 0x259426283890212)) (q (w 0x61440b42578862 0xb2a1a5cb93106e 0x2a40c7435f8342 0x8041028255012e) (w 0x1a14417832f06be 0x144c253842b086a 0xf541a5864917aa 0x1b8417781e1079e))))))) (q (q (q (q (q (q (w 0x1a6c00286b70dca 0x35c06d81290d26 0x60c1ba82ed0196 0x3fc08481050712) (w 0x122c60484c50216 0x1aec378822d056e 0x25943e389a10f9e 0x104a04bc63d0f8a)) (q (w 0xe9c1778bb308a6 0x42c1c3891b000a 0x2e1c054c4c301fe 0x28b43e2822d056e) (w 0x2a4404b8c830f9a 0x12ac21887cf0d8e 0x1f1c4d0848b0952 0x16cc48441838c7a))) (q (q (w 0x1c40328a111266 0x60c264813108ae 0x12ac64183870862 0x1b1c116848b0952) (w 0x25943e389a10f9e 0x60e04b863d0f8a 0x15140c7c68b11b1 0x1f1c4d08beb0a36)) (q (w 0x1a3c3be869d01ae 0x122c3e2800505de 0x42c08480db01a2 0x12941fd84f3056e) (w 0x4a431e87cd145a 0x61c40c42558986 0x153434482ed9072 0x13cc12a840706bf)))) (q (q (q (w 0x1e1408280d7012e 0x60c06d80d10d26 0x11d212ac22d0212 0x236410882050502) (w 0xe9c207853f1766 0x1c8426181050152 0x1a4c34d86e10eba 0x84615b810b0212)) (q (w 0x1a4c3c2810506bd 0x844203840b0212 0x8b42458255094e 0x1f3c378872d0f8a) (w 0x1f3451687c71342 0x36c06b80970c7a 0x8460c1812901a2 0x151412ac193105d))) (q (q (w 0x9521afc4f30826 0xd7c25380a90a7e 0xd7e08482b70916 0xd2e1ba834b0c91) (w 0x102c203854d0d0a 0x1e14177821106be 0x122c34980050d3a 0x26843e2822d056e)) (q (w 0x18f43e68a2d0f8e 0x36c06b80cb012e 0x414084810b01a2 0x31bc65342118306) (w 0xf6a108c1830422 0x1b8c178869d0456 0x140da83da85e3 0x259410a82ef0dbe))))) (q (q (q (q (w 0x6d634588d0800b 0x1a6c37286e103c1 0x1c41e783d10d26 0x7862a6840b17d6) (w 0x8560c180d705d9 0x2684002868903c1 0x1e2426484570f8e 0x36c0688a6505e2)) (q (w 0x1f3c37887c512ca 0x8120f0c48b0c7a 0xa6c1518bdf187e 0xf440cf869b0f76) (w 0x13e45f58071079e 0x1a242a684110816 0x115c065821503c2 0xbc43c480970992))) (q (q (w 0x36c068821114ca 0x1bc43e289650306 0x268415b822d0f9e 0x67e245863d0f8e) (w 0x152446c80d70425 0x25c0c1822d033e 0x7860c98824833f 0x1420985130695)) (q (w 0x122c15b896505e2 0x1e045b3400589e6 0x45452d83da8427 0x1f144b287cf0de2) (w 0xb4c3408cf0822b 0x4543d381d505aa 0x84c2898b91022b 0x15344f88719000a)))) (q (q (q (w 0x1e24264845709e6 0x1f144b28a6505e2 0xadc31e87cf0de2 0x10b410940058916) (w 0x13cc2a6800511a6 0x32c3e68a2d094a 0x1e24264845701ae 0x36c0688a6505e2)) (q (w 0x1f3c37887c512ca 0x1624582b70c7a 0x1a145c881150695 0x1c641d4840b0a9a) (w 0x1cdc264845713e2 0x259453282f10f12 0xadc3e786f10f8a 0x18f43e389a1094e))) (q (q (w 0x1c409941158916 0x1b1c00281150427 0x36c06880d70196 0x23ba002c63d0f9e) (w 0x75452f82d306ae 0x8ac10141159686 0xcbc38042158402 0x27c438c8115105e)) (q (w 0x259453282f10f6e 0xadc3e786f10f8a 0x1524109848b0c7a 0x35c06586c7000a) (w 0x36c06884c908ae 0x18f43e787c512ca 0x60c108819f0916 0x2eb4002c22d012e)))))) (q (q (q (q (q (w 0x641fa83a6812f 0x641fa8a10822b 0x60e264813108ae 0x12ac218895d1906) (w 0x20ca0cfc48b0952 0x96a108c105030a 0x204c1728aad0c32 0x21c4419821106d2)) (q (w 0x67c07c810b020a 0x12a4285809710e6 0x8b444188750916 0x1f1c4d087cf0d8e) (w 0x1431e87c512ca 0x8465d68872812f 0x1a14444422b800a 0x204c0c9822a845b))) (q (q (w 0x16002809701ae 0xafc14f8d1f063d 0x33a204bc88f0352 0x229c0d482bf061e) (w 0x15b43dd80970d12 0x146c20784f50f4e 0x25e1c4869b0e3e 0x6a4115c665057d)) (q (w 0x1a14453425b9916 0x25c178c25b05df 0x4244af86ad073a 0x268425484ab0862) (w 0x1bf43d687810f8e 0x259424584c50712 0x1b1c60480ff0f8a 0xc7e0a9863d0f9e)))) (q (q (q (w 0x233446b832b0641 0xb8a190c06f04a6 0x1784596434b9036 0x1a241a588b5117e) (w 0xc845ef8a990396 0x1eec14d829f0df2 0x3e428d841109ea 0x1bf43c083970a16)) (q (w 0x1a6c0ce86c702a6 0xf3c39781a30342 0x45434986e5074e 0x13141c4810901fe) (w 0x95c085843112ca 0x1f1c4d084ab0952 0x18f43e287cf0de2 0x31a20cec48b1812))) (q (q (w 0xf240ce850d036a 0x42407f831f074e 0x259426283891812 0x12a425584310f8a) (w 0x18f43e389a10916 0xb841a28682833b 0x294c31a829b0c1e 0x6a446c8459119e)) (q (w 0x223c45484131416 0x122c262838911a2 0x6a418882be836b 0x6d434488a704af) (w 0x257c35680970a1e 0x10c408580f90fbe 0x1eb43c081090952 0x259426283890dfa))))) (q (q (q (w 0x1b1c60480ff0f8a 0x122c255839d0f9e 0x25e31e87c71342 0x25c54f825b1029) (w 0x122c25487cf0d5a 0x67431e87c71342 0x67608a8134812f 0x3fc3e786c7012e)) (q (w 0x13141c48c090212 0x12ac21887c512ca 0x1f1c4d0848b0952 0x1f3c3638b870c7a) (w 0x1a2445340978c7a 0x37418fc88f036b 0x20d204bc005012e 0x30240828321831a))) (q (q (w 0xafc11c85de8697 0xd2c64581a906af 0x246c3d687cf0d5a 0x1f144b284c50712) (w 0x12a425584311812 0x18f43e389a10916 0x3fc3e786c7033a 0x1f144b284c50712)) (w 0x12ac2188c090212 0x1f1c4d0848b0952 0x19d8c7a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,255940360163922061073613088088575248125829567108775940),(2,815243899651678293),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,89767428043307229095829545),(17,130868728892618215167950853),(18,792726454290980997),(32,1612345298024325127),(35,129659876868988179732037639),(42,1035941177416278183),(55,235),(75,58034637992498204592742441),(77,38884340957047103400135936313234882695),(78,71937838568131166416920721),(84,309073252122175273163042394479786866744157736508899332),(89,59488956659663841706005026728650768388),(91,1531274456545288211),(97,544982288719904821),(99,116010960257179),(113,1139511323186667667),(116,609133602681357536394053042308),(117,8449599696438547423365),(122,116560313417877),(123,8412688192242479177875),(126,153935319040019),(138,247610980067397176060280905734),(161,1544768760739938326),(167,549710667369995835210221011076),(168,544759510679549850211432243333),(170,51177427936563469212387987540404125700),(177,32644723813277031559643172),(178,2793593),(182,262460819745340580137078677510),(193,31242719746572185015320566107893095137332512866324),(199,105561573007481),(204,139101979811997),(205,28412966863738020437475350),(206,32071276539085455951678052298985209860),(207,56831393532348857358355310152226357268),(216,139104060408019),(217,10773348923201055662084),(218,98964167204916),(231,10920688690259443122183),(237,421967749342159459622661963987299036446724),(238,10846928735012546469894),(239,252559716987521837668862312452),(240,125357278396444),(255,9076770979996205637767),(259,125359158239381),(260,15237474523479968129046),(261,8120336392),(264,105564391546920),(265,153936527171606),(266,732948758531360015135107252228),(268,11053732449269235623975414620397400146215757316105),(269,1769972931565568044),(272,881501563282706316697627066372),(274,1333105625097642020),(277,93091900287288364071419924),(278,1134999473597915176),(280,124836643967869845626306610),(286,126034501461787381667758092),(287,139100369068205),(289,9335106464568734785710),(298,12953042972),(299,93091014645392451370721300),(300,20106662767098573672424615918151303172),(301,6247291679508268540171398188179476),(302,886453927976544622506294968326),(303,1135012667737448512),(321,1053948428160475305),(325,1040435979809603750),(331,12617996332616565317651),(332,59485042142221567771490256506192969732),(339,307041169708493860410606764060),(340,1139510222064173156),(363,888879335660382870523494055958),(366,104465886920854),(370,1107989974220185750),(372,1333122117302255623),(374,105557411479580),(375,98964436099124),(376,6247427854122253657412411861573652),(378,126035017979635242799349786),(382,959366238378991749),(383,9335115471769868869828),(399,105565196853300),(400,106114952101918),(403,1053946228801650845),(405,1139539361270186141),(411,1031424932129906845),(416,28789866504),(420,1139514621720789020),(427,901313440463150630997365915668),(434,1053948428495978655),(437,1612349146651205702),(440,968374537145360519),(450,80273342496835),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,15436906723),(467,247610980104290664207699984388),(478,1026937276964864197),(479,954875284611965077),(480,1026932878649892996),(481,1026937276696404100),(482,1026937276964839556),(492,12027664488512367419431),(493,103374078441400680801665031),(494,12027736550504854511622),(501,1035941177416278150),(502,1035945575462789254),(503,1035945575865442438),(505,108202661326185793906581542),(516,139103590383803),(518,1139529467276435661),(521,15053020595190753755202),(523,112709740839044),(525,896324638145159302),(526,113809252466820),(528,1387199398966370324),(529,120406322233476),(530,16712122589),(531,1121518367436087446),(535,1139547607808778304),(541,126035128835749417312296977),(543,7969961830873688367239),(545,139101979844796),(554,1612345298024800335),(558,130568047225458517709733902),(560,9076770979996205965462),(575,7969916788280344584325),(586,1535760461839237140),(592,990910679572062229),(617,999917878962077846),(620,118211393167510),(627,139103590326429),(637,126035018123768025208995866),(639,138555311235258),(640,1130525566757953671),(641,28412044404934394966654998),(642,423386199433142292),(643,118210990170247),(654,36573732677505322381025300),(657,995408780232728640),(659,139102919237789),(664,76472380379407893694480530),(684,614083549412826601206813065336),(685,1823994134915096582),(691,1878047778421571637),(695,1031445275377049801),(696,9224480049372071608498),(697,1135037413527748780),(705,11437553318590417354774),(717,131405062922374),(726,16711868599),(737,1040432131183337631),(743,15385039467770274086965),(744,12544348975607361216585),(745,1643872141999194156),(746,487301963791058876397327476192998517260292),(750,1639370194458083372),(751,1639378441399271468),(760,131407076188334),(764,1648378493358686254),(765,1648386740299874350),(770,131407076245678),(779,1927607717301207090),(786,1022438075987951764),(807,9334921795540851081270),(810,8191327264457543311495),(812,544982289659494453),(813,1387141674270367773),(826,42041622594786862517239748106011254934),(839,1751936540138848260),(840,1396185707164516383),(841,1769950938648330244),(842,1787965337157812228),(843,626473226449374387265144651796),(844,126033025614159698469126149),(845,1823994134176776196),(846,1842008532686258180),(847,1603340847750471748),(848,128450877253388956818538501),(850,10920927390935567114248),(851,31133308234815862091358230),(852,3514653),(853,14646976032994075500562),(854,3547445),(855,1860016886029533206),(856,1139510222534189204),(858,3350797),(860,3481873),(864,3449113),(866,3514649),(867,3547417),(869,3416349),(870,38365811920806453636391324482660539411576364630033),(871,262470492037476332793191841836),(872,3547421),(873,3383583),(874,1108016912255041711),(875,3514655),(876,3547423),(878,10810269458237556883522),(883,136905774579814),(887,3481897),(888,3547433),(889,62642384582627016844557253975935713284),(890,14499618272979467206722),(891,1783483730447679532),(892,1819512527466643500),(893,1842030525603495980),(894,1012719580152844817851912175620),(895,14942340130748496445506),(897,8634116662475879710870),(899,2531609),(900,19647332235247981995261972),(903,37887460549781589250162963966414004372),(904,1265544484197122068),(908,3547447),(909,1878068121400131634),(910,9335079442971306139816),(913,1031442526463664276),(916,135802303979668),(918,3547457),(919,732949363068065805943653335046),(920,11363649242107862130708),(921,1139532214645030940),(922,1860038328989442086),(924,105561505865792),(926,2150187984958800258232302042628102),(930,3481929),(931,11363649245956354228265),(933,9224480048822248685746),(934,3187055),(935,14610298737421724516418),(936,8449581680389965119635),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,900800198816596040),(941,32039854998555396720312336),(943,954843394345042004),(946,12581143384562709635110),(948,3514709),(950,1107986125795221654),(952,968391031363379333),(954,255041945254946268964603609110),(956,864771401797632064),(957,1134987379439861884),(959,8455962640),(961,80273342496894),(963,963850593599782998),(965,819735405523927094),(966,1035908187637710950),(967,810728206269186100),(969,74357571806784438597238932),(970,309521885785527021147976441885),(971,3481957),(974,2941225),(976,3137895),(977,3481959),(981,269902968788186869195566759980),(983,981897982155816976),(986,1139531116745236680),(988,107605761626495690282967060),(989,1860053722890649650),(990,13134568224770857803817),(991,15385039458423552778281),(992,1139527817203187846),(993,262463237744553761983627837444),(996,76473819410093227761827990),(997,2941049),(1000,51177427936563469212387987541813526534),(1001,1117012568181407864),(1002,3394583755667622141972),(1003,3416445),(1004,544968543817842708),(1005,9076770979996205965510),(1007,3383679),(1008,13134536697925339783204),(1009,3726656680789190803464),(1015,2433145),(1020,544982289659494420),(1027,886453927976558147051287019543),(1032,1391662868097286164),(1038,59152694578462176571797440854736879652),(1048,869295345141858454),(1053,549711876443434446675709739143),(1054,711649014467035166),(1065,7969952817076222886035),(1066,15053034108739421585474),(1067,139102985756733),(1068,139102651064468),(1069,8486403092793753395252),(1070,139104999669917),(1071,120960709157065),(1072,66498779297103047728365716),(1073,66526157971478),(1074,9334921796642577686697),(1075,121510263169159),(1076,13134545706772720951337),(1077,8634058124478226407589),(1078,139102516584605),(1083,983027757818548728225922727940),(1090,13134536697925339521029),(1097,1026930674659663941),(1104,13208332683068834127879),(1109,1117019166727536681),(1110,10000211990),(1117,262463237744594295481530769412),(1122,824258248953725061),(1134,138546787590209),(1136,16912425025),(1138,7785350250756039655556),(1140,122060556402895),(1141,139102919516314),(1142,990909030103941189),(1144,103366241173637),(1145,12618144960200697258015),(1147,1116972980930379896),(1149,1026924081684324520),(1151,31133049957880832020783124),(1157,17613609726801645310645872814238875652),(1165,1842020080779714564),(1172,139104060407869),(1178,810742502202318997),(1183,12618969110134265028615),(1188,14905541226988472623148),(1190,139104060186781),(1192,59153161081313119090358125309091921969),(1196,12618036868861838114889),(1197,792726452276879397),(1198,1540282755446382614),(1199,3416421),(1200,423386198426435592),(1201,1387155418501275701),(1202,3383639),(1203,1544774809060671496),(1204,108210298300744259275636758),(1205,3383607),(1206,571987391796207624),(1207,572003885611655199),(1208,153937466810388),(1209,262468981064678267941168398340),(1210,2810137),(1211,1265563178176757782),(1212,1540282755446104086),(1213,9335115471769868869780),(1214,11437373172956055117855),(1215,1531274456680013844),(1216,7969952822025367224453),(1217,7969952822025367494789),(1218,1387141674136125469),(1219,1387154319325175837),(1220,1067452076055625780),(1221,139104798736604),(1222,138546787123230),(1223,2810197),(1224,136350113136704),(1225,136347495432222),(1226,16711139400),(1227,274854729019115366590001463342),(1228,122060556402889),(1229,2941271),(1230,2548021),(1231,107606942186582415551791124),(1232,3416405),(1233,864746108868886568),(1234,968378385771675798),(1235,1040449725718405270),(1236,1121514518809403542),(1237,972894631594926281),(1238,25692699239116721896177684),(1239,2629943),(1240,79173293252617),(1241,1387138925356941332),(1242,136905774579798),(1243,139103590645948),(1244,1121518367436087431),(1245,10134659193),(1246,16711876791),(1247,117110606307475),(1248,106115624304809),(1249,1139548159443738805),(1250,130875555151805764021444661),(1251,139104998891581),(1252,881507003707162507061395488790),(1253,120960709206164),(1254,12544240884268099248157),(1255,255046176864326375480163336233),(1256,16711868629),(1257,9335025395928627650708),(1258,3416373),(1259,139102986543292),(1260,139101979771037),(1261,810742502269427844),(1262,9335047916675275423808),(1263,1535756613347213332),(1264,25692699239112873404039188),(1265,2924885),(1266,30528992889958886600376340),(1267,188022327394323),(1268,855784546259771542),(1269,9076770979995400429718),(1270,139102986403949),(1271,1265562078530797588),(1272,3383655),(1273,414377899525832712),(1274,9076798003793396162710),(1275,1139532766012637389),(1276,15384967400829514850324),(1277,139104999612573),(1278,1603411766250586148),(1279,968374537145335958),(1280,1139511323186667668),(1281,11437553318590417354790),(1282,2531625),(1283,1387154318989631508),(1284,314473646274691918429740843030),(1285,3813571725788028250200155760373684982306095108),(1286,1031427681043259565),(1287,1139539361270243502),(1289,100617461989524),(1290,1535771458297954312),(1291,1396149973036736550),(1292,1540287703248609299),(1293,3514711),(1294,30528513198026485101936648),(1295,2150190453584585897409895756611588),(1296,1139511323186667653),(1297,1531278304836354068),(1298,9335160511064878760114),(1299,8412616123095850721344),(1300,1400671166997774358),(1301,130849199235121),(1302,3514697),(1303,29058301960),(1304,12544240884268099321929),(1305,98966516178965),(1306,27917451272),(1307,106115489980583),(1308,102770058275970783453151252),(1309,1477220814650114089),(1310,8412616116498780954676),(1311,18791718932),(1312,8412616117598292582454),(1313,103366375415972),(1314,1387155418165714980),(1315,1053948428361834670),(1316,32644723813290777401393160),(1317,900805693085909013),(1318,544986138151632916),(1319,103366375415941),(1320,99517749108884),(1321,1387155418031472676),(1322,2695449),(1323,22078980104),(1324,1481731012152557588),(1326,92368641007625),(1327,11437445230550092947487),(1328,279253416017051656),(1329,2793753),(1331,153934379515921),(1332,1265559329550417942),(1333,391859901523484692),(1334,26297162157928486757777430),(1335,1950105371452784676),(1336,414377900465373204),(1337,3394583760612337287176),(1338,30528992813381748808515604),(1339,153935319212039),(1340,819741999438938135),(1341,423386199433068564),(1342,153935184723973),(1343,10920927384338228887560),(1344,389300641935207681905832873525591345864708),(1345,1108007568553975958),(1346,7084252354570109820981),(1347,391859901523484701),(1348,112163609419941),(1349,972895731307806868),(1350,2924887),(1351,9335079442970970595496),(1352,1261055727171174407),(1353,1139529467276443844),(1354,292764214899236872),(1355,19931496456),(1356,1333105625097642022),(1357,15237506057473788264470),(1358,819740899793092629),(1359,12544348967910376710164),(1360,1531292598621872157),(1361,9335174023512826806453),(1362,954848893044170884),(1363,2040023),(1364,188567720722440),(1365,314467903028403915167793053704),(1367,2150128559605231334346751075393563),(1368,3136315825084940058632),(1369,1135024764445753439),(1370,16712122581),(1371,105565935476894),(1372,117658348609669),(1373,116558702747783),(1374,118211795779732),(1375,1108005919353659590),(1376,972895730301067411),(1377,9150553435095270719608),(1378,1108003719927611542),(1379,1116958684661604383),(1380,3468402264857574031380),(1381,109960826789897),(1382,869298644079460476),(1383,238045743972360),(1384,841868142865338988141386137620),(1385,116010624778388),(1386,9261373529272213880982),(1387,1107986125592780823),(1388,1107994922022486151),(1389,74960337616136971368841336),(1390,314470321470415540720478142508),(1391,1121522765616701574),(1392,1612380483202375778),(1393,32644723813297375276466196),(1394,85837127803408787481796628),(1395,107603732844979539262873668),(1396,138001327235220),(1397,102768029566521018336034884),(1398,13208364209366475923529),(1399,13208364209366677250121),(1400,9076798004892840640662),(1401,881479806750528373025441333284),(1402,103366240837765),(1403,139105000005820),(1404,1135023662853726292),(1405,31133566489239492302766102),(1406,3166850113202627131669033295454382120826470417),(1407,986407080079966358),(1408,100063947726902),(1409,1040432131183132807),(1410,7822131125819338842196),(1411,74357571847317936231596180),(1412,1031423832416747653),(1413,1612349146651205670),(1414,1040435979809603759),(1415,864743361096572992),(1416,25692699261640218597556232),(1417,37726159635387299315964970111592738426963691094020),(1418,13208332683068834390054),(1419,1261055728110698504),(1420,1026940575633997924),(1421,2924825),(1422,139102986346669),(1423,8389599339),(1424,1139529467276443796),(1425,1139539361538744494),(1426,12544348966810663952413),(1427,1135011022027219100),(1428,869295344537821334),(1429,1130533264211607716),(1430,9335115476717939490980),(1431,9298185943824139460677),(1432,122060556378313),(1433,153933574111237),(1434,13208364209366676987945),(1435,1396149973036482579),(1436,170428463505427),(1437,74961333785352945877303326),(1438,1531305792627163204),(1439,139100838273117),(1442,1697904892972613687),(1443,3394583749619435692052),(1444,139102986404027),(1445,887303695062114436),(1446,1026932878649893029),(1447,13208332681418425950249),(1448,13208332683067693391913),(1449,1535760461839351828),(1450,9335025395928628043977),(1451,8117540287063797440645),(1452,981897982156210240),(1453,12101519022650443767849),(1454,119860593524862),(1455,7932924193449842868350),(1456,1396149973036711967),(1457,972894631594852373),(1458,31133566412661804285370376),(1460,864776896066879509),(1461,37480722203628425615786028),(1464,1639378441399271473),(1465,25390246441303524251942918),(1466,103366375415956),(1467,1040432131183288470),(1468,195720251220004),(1469,1139542110049312935),(1470,1612345296145506342),(1471,9298127387684947132540),(1472,1396146124343336982),(1473,1540282755446358035),(1474,311992929939422357805041467422),(1475,153937332477957),(1476,3088741),(1477,544994935452770340),(1478,6896281739058667973788143892611076),(1479,126451958202433),(1480,869298644079050780),(1481,1139516820879220884),(1482,5132014188719394347099830604890280),(1483,8120352776),(1484,1603340847884836932),(1485,12618036865013211799574),(1486,1139516820879220900),(1487,37480722217145821701881900),(1488,1603336998922854436),(1489,139102986404019),(1490,9335043396581295685780),(1491,9335043399330074755220),(1492,107606942186589563183054925),(1494,92367097438248),(1495,66526292205588),(1496,990910129817288852),(1497,1477224663142154281),(1498,887312492832915590),(1499,153936527171604),(1500,74357461157846294518423702),(1501,9335165015761937146024),(1503,76472970796820940031697064),(1504,959376134184804486),(1505,1333121018260430853),(1506,28789882900),(1507,968378385771700374),(1508,76170185763930494244798588),(1509,1265537886321950728),(1510,216195324518236168),(1511,128655813984433),(1512,74356870862035935812698271),(1513,1603372184301772868),(1515,195720251220036),(1516,1396146124410372127),(1517,70730204196258027646017668),(1519,14905446628855839596585),(1520,981902380337037398),(1521,869298094457880751),(1522,869298094457880735),(1523,614085362838499057492575682680),(1524,7969961829224622252167),(1526,76473819410093227157823638),(1527,1265555480655724552),(1528,12101519016052702380037),(1529,31133566403654604560826376),(1530,959372835784401053),(1531,10920936392636995239944),(1532,138001327235236),(1533,1396163716931960851),(1534,999917878961037335),(1535,14094388902452215398462),(1536,68916741670855888258367620),(1538,1031424932129874068),(1539,23958028296),(1540,544987237797502998),(1541,8412562074958963245224),(1542,139104999669933),(1543,9335178529859219923118),(1544,609133602681357536392912289938),(1545,45640750174646680762785830),(1546,2941239),(1548,1121517267924459668),(1549,139101979713693),(1550,216195324652470280),(1552,995412075881840772),(1553,1878060425020194884),(1554,139102651064516),(1555,981897982155661433),(1556,869287647956467848),(1557,1396198901773951014),(1558,8523395679932774531204),(1559,2941209),(1560,981902380201853007),(1561,963857187447693335),(1562,15053002578593220976646),(1563,13134644785966536564809),(1564,1396161518579933215),(1565,9076798002144061571143),(1566,1067478469435760772),(1569,9076653868811560542377),(1570,1012738319093439253098075930628),(1571,139104999956668),(1572,1139529467276329108),(1573,139105000005852),(1574,12101519022649973981192),(1576,1603411766250586180),(1577,139102986404013),(1578,4990042280206309504225034221305990),(1579,108313439436965),(1580,8412530547011919970436),(1581,9076770979996407218326),(1582,15237474531176885067814),(1583,564567156693471053444235296900),(1584,235848801165334),(1585,104465886789671),(1586,609123930057148854216512536616),(1587,37480722203628425615786021),(1588,56826646987983072070380302455825514500),(1589,33249260510085932839911446),(1590,1544791303614152742),(1592,31133566480230643780583444),(1593,1031445275242807497),(1594,69520245214845237038596230),(1595,16711852215),(1596,139104060350652),(1597,1031423832416821381),(1598,1139529467410686085),(1599,107606942218116409841975316),(1600,990910679707410633),(1601,1531276106215890964),(1602,1540278906820018231),(1603,126041880375618785197236244),(1604,1387141674270367764),(1605,4464598510128509394985),(1606,990910679573217413),(1607,414377899525849108),(1608,153935184896022),(1609,36875853429412795251048468),(1610,999917878961578119),(1611,981901280825409620),(1612,3375225),(1613,11437553330685045162015),(1614,8117540287063193264261),(1615,122060556394697),(1616,1396149973036736543),(1617,972894631594926228),(1618,1540281106178916383),(1620,76473782453540939986329746),(1622,11363577191111095369757),(1623,1914069978505052168),(1624,544991086826258468),(1625,8523368657784919343254),(1626,3407993),(1629,1139548159443738781),(1630,1616832403098599465),(1631,1396185707164639263),(1632,153937466613768),(1633,8449581680390569533588),(1635,1053962173599522951),(1636,9076798002144061571207),(1637,8191327264457945694343),(1638,103374594981762692249214998),(1639,1860038328989499447),(1640,12544240880419607224340),(1641,1139528917520589001),(1642,1139548159443837125),(1643,76473671809139382561579140),(1644,1139541011276013700),(1645,153936527015953),(1646,792726454291046533),(1647,1652857348336697348),(1648,2302073),(1649,8120352788),(1650,31133566520765789206003734),(1651,8412679160296561352741),(1652,901327947572958998693593579561),(1653,423386199433338900),(1654,423386199433338909),(1655,262470492037476332790507159556),(1657,124833028351988749761298454),(1658,13909340484164552802326),(1659,999917878961954963),(1660,139104060407987),(1661,7822320307245963001928),(1662,954848888547090453),(1663,116558701961237),(1664,864795044384989340),(1665,17614096571487847391846150224063021060),(1666,66498890031625530464845957),(1667,8117526774614708363397),(1668,1396163717401862197),(1669,1540300897388216351),(1670,13909259409475521249300),(1672,10920927384338698674184),(1673,169878103498774),(1674,1107989974220185766),(1675,11437445230550093045801),(1676,3800308532600386011144),(1677,423386198426509320),(1678,1261054628464869384),(1679,1603336999258267693),(1680,3506297),(1681,74357424264358147099312296),(1683,2150190453584401461496005454520324),(1684,93696436993080272397582358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c1e48b1f18d1 0x10c40ce850d05e2 0x1f3c35684a90956 0x42407f87c71342) (w 0x122c26283891812 0x67631e87c512ca 0x674178c1931465 0x1f3c3638097170e)) (q (w 0x96204bc0050c7a 0x1bcc2a280030ada 0x1f3c363889f114e 0xe1c64187c512ca) (w 0x12ac1ce84a90862 0x18f43e389a10916 0x2c3c20940038a3a 0xa8437986fd0622))) (q (q (w 0x6a452982bf0b8e 0x1f3c35686c71916 0x12ac21883871906 0x1f1c4d0848b0952) (w 0x60a001c0030c7a 0x2a444b2889f0152 0x2edc1d340a9870e 0x1b1c0c1ca9101fe)) (q (w 0x12ac21883870f9e 0x1f1c4d0848b0952 0x172c15087ba833b 0x4c40cf81150b9a) (w 0x2a40ce81158992 0x28b43e289650006 0x1f3c3638a910f9a 0x12ac21883871906)))) (q (q (q (w 0x1f1c4d0848b0952 0x151445340038c7a 0x67644f891b0826 0x67426482190261) (w 0x1b1c12d851d111e 0x1f144b287cf0d5a 0x12ac21883871906 0xc54f848b0952)) (q (w 0x18f43e389a1012e 0xe1c0c14003800a 0x2a444b280a9022a 0x12ac21883871906) (w 0x338a054c48b0952 0x10c41c38c83033a 0x268424584a90956 0x177a08ac63d0f8e))) (q (q (w 0xa8468f86fd0f5a 0x6a42bb8a53057e 0x257c35681151916 0x12a42558431070e) (w 0x1f3451680a90916 0x1f3c36387c71342 0x205208ac63d0f8a 0x2a7c12d81838326)) (q (w 0x12a40548003022a 0x1f3c35686c70916 0x28b43e287c71342 0x25c002863d0f9a) (w 0x25e06e81b48007 0x223a054c2ef1149 0x37451980970326 0x1b1c5c380050006))))) (q (q (q (q (w 0x104a001c63d0f9e 0x3fc48d83a70792 0x84204bc3890212 0x20cc0c681158006) (w 0x6760018c09020a 0x1514209891b19c5 0xe9464184a90862 0x268424580dd0956)) (q (w 0x222c108c63d0f8e 0x14437888310ea 0x20ca0cec19d0006 0x67c0828219831a) (w 0x1f3c3638115033a 0x220c43a87c512ca 0x2684001886f01ba 0x16002863d0f8e))) (q (q (w 0x33ba08ac689111d 0x253a0cec39f0792 0x74436742598d12 0x1bc3e4425b87aa) (w 0xd8c1b3822685df 0x2f4a1a5c06f05c2 0xd7e33b8ba50bae 0xaa641782a90676)) (q (w 0x97a1b0c6e50e5d 0x9ec37b43698d12 0x68c18782be871b 0x6a41ab87b88753) (w 0x101e34288a486af 0x102e40b83351151 0x103e289850d0e9d 0x207a1c6c27f0719)))) (q (q (q (w 0xcc457b44118a66 0x129e32788a688b3 0x255a1abc7ad06ad 0x108459644a7894e) (w 0x17844db83030843 0x20a227ac93b0987 0xf440ce44f98a66 0x287c2c9419d8732)) (q (w 0x68c18b82be8a3b 0x75433f82308a9b 0x146a118c2d305a2 0xfea28dcba109e6) (w 0x5721e8c3d100be 0x2cda175c2f305d6 0x1bc113410f821e 0x26e037809a844f))) (q (q (w 0x1c0a179c06f06c9 0x1bc3c9436580de 0xcae037832a8aef 0x291a193c06f064d) (w 0x1bc591460f80de 0x19360378a0e8c93 0x2a327c06f160d 0x1bc121400b80de)) (q (w 0x3e037800e8487 0x303a008c06f0021 0x1bc5e7466580de 0x1a8e0378bda8cff) (w 0x331a141c06f0505 0x1bc43546b780de 0x19d603786748d77 0x1e3a037c06f17d9)))))) (q (q (q (q (q (w 0x47416e46df8016 0x2c008878a8dc7 0x1c06008877a8dfb 0x11f423b86b70016) (w 0x11f423b8b5c8e07 0x44007878c8e3f 0x7d400147218016 0x1cbe06e8a4c8007)) (q (w 0x263c5cd4737914e 0x64c0c6880e8ec3 0x4400786de8efb 0x1e1606b82548dbf) (w 0x29323c4c18d10a1 0x1d523c2c48b0f0a 0x23623aac00b0022 0x15b42bf47858f0a))) (q (q (w 0x1e9e06e888c8f27 0x9723e4c0dd1069 0xf4264425d8082 0x414660869d1037) (w 0x1c02425c48b01a2 0x1e12380c00b001e 0xc3c37c478591c2 0x94c326430f860a)) (q (w 0x234e57489fa90d7 0x35c41788ef8676 0x1f1c4d084a90196 0x1e163c2848b0c7a) (w 0x32c06b8a01105d 0x283e2b68580931f 0x1cda508c0dd1135 0x212a39bc48b0f0a)))) (q (q (q (w 0x104c5c28baf01b6 0x15a23c2c73709e6 0x414097484b88da 0xa141468226948f) (w 0x296e0828c90949b 0x29960c381931071 0x290a54fc18d106d 0x145c12a4aad837a)) (q (w 0xdb41134b078e6e 0xb7419b836d86de 0x165c1b581cb1276 0x214407c8b77128a) (w 0x115c22d85470992 0x2c1c0c745478556 0x2c1e2d28944831f 0x1bc0c980b90a61))) (q (q (w 0x229c25388651386 0x23644ab850b0946 0x2ebc3c444a79182 0x1cdc46c84a701ba) (w 0x129e0c780031116 0x32c15384310955 0x122c0a98a010a8e 0xc445873709e6)) (q (w 0x151e0c7895711fa 0x24ec0ee886b1559 0x251437288070b2e 0x3fc00c8b770d26) (w 0x115c22d80f90212 0x1e142558ce3026a 0x151c417851501ae 0xc445848b0556))))) (q (q (q (q (w 0x1b1c460818f12ae 0x25943e389a10f9e 0x23f431e87c513e2 0xe9427a41dd8e6e) (w 0x63c4ab850b0de6 0x1cdc47e87cf0d5a 0x122c06e84ab072e 0x13d631e87c71342)) (q (w 0xde411a80a50109 0xb9c09f834502b6 0x18d40f486b30d92 0x164400c89450d2a) (w 0x184c14f8135057e 0x13d465683110536 0x132407c810901fe 0x10c43c2845708b6))) (q (q (w 0x229c06e8baf0956 0x26844b289f103ba 0x1cb436386ad0da2 0x18f43e787c70f8a) (w 0x1cdc279848b094e 0x230447e80031116 0x37415488a6814b 0x25c406584a501ae)) (q (w 0x1f3c3e386c712be 0x255c39b850b0c7a 0x233a052c0a5031e 0x268c2d783a51416) (w 0x302209fc8c70916 0x3c009415b8216 0x13ea0c7c00b0022 0x3c3aa41dd8c8a)))) (q (q (q (w 0xaa600786fc846b 0x2f8c253c363044d 0xcc414984f38706 0x4143c444f590ca) (w 0x23640528c0909f7 0x6450545478d16 0x4d4218850f0b2f 0x20bc06b84ab0952)) (q (w 0x191647e848b030e 0x6dc5c585d70ce9 0x2ab4161893b0342 0xaac5bb89450676) (w 0x143c2cb81348ceb 0x142c2188675105e 0x255c4c784ab0952 0xaac5bb89450a8e))) (q (q (w 0xc445848b114e 0x3e40ad88c111fa 0x1b1c0528c090212 0x25943e389a10f9e) (w 0x224a2a3c63d0f8a 0x165e1f883cf160e 0x2594082864510a1 0x1b1c3e389a10f8a)) (q (w 0x3024084863d0f9e 0x16bc4a24645814a 0x12ac2cb89110c8a 0x2594262854701ba) (w 0x18f43e387c51342 0xc44580a50916 0x151e1558b76814b 0x22a446b8a011031))))))) (q (q (q (q (q (q (w 0x19160f4828a8b2f 0x1df233ac6850149 0x234c40c46e581ae 0x1b9446b80d70692) (w 0x42c67146e58196 0x2e4c37eca9f0de7 0x78c1134737931a 0x1d561798b290602)) (q (w 0x31c43c2c5c1107d 0x1bc3aa8845108e 0x68405c80bb0a8e 0x2e744328531155a) (w 0x64c24584a30556 0x1cdc4c686fd0662 0x152433a86e50dfb 0x1de239bc0a5000a))) (q (q (w 0xb7408e8755822e 0x2dd432681e306de 0x1645674789918a 0x246c622869d0eee) (w 0x27941d183a50826 0x2e42a388cf0ada 0x23340d080f30162 0x128c5568a4311e2)) (q (w 0x2942a2853f0916 0x230c37988a90556 0x3cc1428cdc8163 0x78c1b782dd0172) (w 0x62c3fb80b10c9a 0x22a43c484a3030e 0x2942a488390de6 0x1b8e0f386e28163)))) (q (q (q (w 0x1b9439b80b111ad 0x19d40528549000a 0x2c4190888e8163 0x205a058c0a50a92) (w 0x35c0c9882d1726 0x2c433a815b0196 0x19d437e80048dcb 0x2ba44e146fd8dca)) (q (w 0x170452047378662 0x201e45f8331136e 0x202c03685c1121d 0x2f8a435c195025a) (w 0x270c32982270506 0x201c435833110ca 0x142c36389a10956 0x257456487770ede))) (q (q (w 0x1424586fd020a 0x56c05886e50cea 0x1a142cb46e58162 0x165e0ad80cb01ae) (w 0x19cc3bc80b900dd 0x1d5237ec2ab11e2 0x78c14282dd19ba 0xdb437186fd0c9a)) (q (w 0x1e24564850b163a 0x2ec18082268dfb 0x1b8c16e877903c6 0x23c40db836d00de) (w 0x1be3c482ab1486 0xce4326836d13d1 0x1bf407c806f0eab 0x1bf62e08ad080df))))) (q (q (q (q (w 0x1bf23c4c8a9180a 0x15c10746fd955a 0x78c142812d100f 0x1e2437e864d0582) (w 0x1ddc3b786c71342 0x1bc41c810512ba 0x22a42cb867511ae 0x29424586e502b6)) (q (w 0x223a037c0b1000a 0x170444a42f185e2 0x1ddc363812d00da 0x63441a810512ba) (w 0x223c17881950fe6 0x1be00280b100de 0x83a058c367094d 0xe7c68142f193b6))) (q (q (w 0x34406d869c894f 0x26842b68ba88b2f 0x1a24037467592be 0x61c3e4406f814a) (w 0x122c3fc82b71466 0x1b96052854900de 0x67c48d801914f9 0x104c252806f0422)) (q (w 0x2942a2853f0862 0x26843e786c7070e 0x18f43e289650f8e 0x122c037872f0dca) (w 0xf3c4b384c48033 0x1bc24586588423 0x1a242da8ad08cb3 0x20640828a648dcb)))) (q (q (q (w 0x4fe1c3813e8dfb 0x4fc082818d0f09 0x4fe24584c50086 0x59437247858a1e) (w 0x3024082877c8dcb 0x259404b84c48f13 0x143c31e87c51812 0xe7c1ce86e50f12)) (q (w 0x10c4252848b07e2 0x259409f4097814a 0x1bf431e850f0f8a 0x203a09fc4310006) (w 0x25940c9818d0f0a 0x4fc31e81050f8a 0xc34480971812 0x19642188019014a))) (q (q (w 0x25e2d588ce8033 0x1bc24580190e5d 0x13d44a54005800a 0x66344868511a2) (w 0x634424854902b5 0x1be002868911a2 0x220c03780191171 0x253c002889f0006)) (q (w 0x9640024003800a 0xe06e80028033 0x23440c68baf1091 0xe00280030032) (w 0x1608e811711ed 0x665cd899b1629 0x20aa037c5bd1129 0x35c41740a581ae)))))) (q (q (q (q (q (w 0x11f41d78404827f 0x96606b880e82b7 0xaac528834b0c9d 0x12ac5318970875f) (w 0x31b464246598916 0x1bf62ab87d28dcb 0x250457d895b0031 0x1cbe142848b0b56)) (q (w 0x19dc32885e50fa5 0x1e26300860c8f0b 0x1f26326866d050a 0x1fe60c380a514e1) (w 0x1d8624587611461 0x26843628a1b033d 0x2baa435c7130e2e 0x104a469cae713c6))) (q (q (w 0x42c5e2495b8b2e 0x266e06b8658931f 0x35c469833b104d 0x23bc40f49a38196) (w 0x20924edc0cb01ae 0x23be06580d711de 0xb2c15681b7044d 0x1c5c59c4a01858a)) (q (w 0x2e6a532c69d131e 0x225444e885b12ce 0x205419a888e92cf 0x11438b82d494fb) (w 0xa9c543898f14ca 0xe8c1d284a50826 0x2fbc09944a58216 0x29963a283fc931f)))) (q (q (q (w 0x2552567c68711a9 0x2ba60018ae78d0e 0x20ac0c98ae711a9 0x2b22575c0030a2e) (w 0x264c583c1050a92 0x1a1c46a8193014a 0x2bae0018aeb12aa 0x89c07c80490e5d)) (q (w 0x194c1778937121a 0x27ec27388f70b82 0x38e58e8a2101c6 0x4b44a082090d79) (w 0x82610780570b56 0x6f449b820d0e5d 0x193452681e30412 0x826001848b0652))) (q (q (w 0x19cc07980b905dd 0x8361558b7511e2 0x3e408287551099 0x82600182090e5f) (w 0x8243aac5c11219 0x2c7407180a5041a 0x38e00189530946 0x8263cb856d13f9)) (q (w 0xbbc3b389410ce2 0x3cc05c84a90a8e 0x23c449b81a1036e 0x128c5568b751486) (w 0x1f22106c0a50556 0x14bc3e9820d08f2 0x38c28585330a42 0x122c45e8aeb12a6))))) (q (q (q (q (w 0x2a7a071c5bf0006 0x197c611420d820a 0x42c5638ac88f93 0x64c4158517014a) (w 0x38c57488d51326 0x32c32c4a218006 0x266c415833b11a6 0x2ba6001848b073a)) (q (w 0x2ba4575c5b5126d 0x2ba60018953121a 0x266c28785450949 0x40c3882b19da) (w 0x122c3fc834d059a 0x170457444a58216 0x15f2071c0e31442 0x1f243b747f98cbe))) (q (q (w 0x38e2df80e28f93 0x38c00185bf1145 0x1d843e48b9a81c7 0x1cf23b0c48b0ada) (w 0x25742648545007a 0x122c35f876f0262 0x15141ea8c6a807b 0x28862a284a68f93)) (q (w 0x25943628769033d 0xe420cfc7050e1a 0x4743bd4ae995b2 0x15e42554b0f822e) (w 0x174e2e985dc963f 0x32ba2eec68712a5 0xdbc1734b23879e 0x2ca60c9882a86df)))) (q (q (q (w 0x145c5384b378a2e 0x28be517876a9683 0x2d0e1eb83d519dd 0x4c20a1c14312b9) (w 0x42435f876f1036 0x148429787d29037 0x160e14e858296cf 0x32b25b6c5e7044d)) (q (w 0x14cc41580e11022 0x152428248118a16 0x2dbe42689550a0b 0xc07180dd030e) (w 0x2e860c58808970b 0x159c5d4c06d1469 0xc4406e839d1757 0x2f164a48378977b))) (q (q (w 0x62c4048bbd0ea9 0xc5c2882b01c6 0x38c06e800316de 0x2dba3aac00315d6) (w 0x235407180dd031a 0x13ca575c0030eaa 0x19dc279c2930bce 0x4f609e817896df)) (q (w 0x1642071c0dd01c5 0x142c26141798f46 0x2f3e2df8aea970b 0x131c28589c50eed) (w 0x271606e848b1592 0x2ca5e9c18d107d 0x29d438283a513e2 0x6a42b6801f057a)))))))) (q (q (q (q (q (q (q (w 0x16f443c401f853a 0x6a41ce89e0857b 0x2f5619a885c93c3 0x24c24efc9df0951) (w 0x22ba5edc5a70b62 0xe744694bdd8b7a 0x226c51e89ce91a7 0x15d44c44beb87e2)) (q (w 0xcc42b18a8e97db 0x300e31f85b117df 0x21fa217c42f111d 0x291425581f90af2) (w 0x1b1c35689a10262 0x1ddc3b78a1b0c2e 0x27144ae819b0c82 0x374245810b053a))) (q (q (w 0x7c405c82e28af3 0x219c10e80f30c2f 0x302c5278a8f02d2 0x5a619882ab1726) (w 0x219e4f0861313c9 0x1da401e83a30955 0xf6522870d13aa 0x21ac4ea81a91489)) (q (w 0x42c6848c058e26 0x278401e4c0981ba 0x42c06e848b0352 0x7e4098403d853a) (w 0x66c3bb8a450d8e 0x42c14e895d033e 0x25720cdc0dd0916 0x8c435e49e19552)))) (q (q (q (w 0x68c0fc86fb0262 0xd4c1ac82d3148a 0xa74604886b033e 0x67e06e848b0216) (w 0x219a118c1951595 0x66a435c1a9073a 0x7c01e419b833e 0x2aa45cd401f81ba)) (q (w 0x67e2a48218807b 0x2916082854913c1 0x2112554c86b17a5 0xe1c2534c09831a) (w 0x2aa42d88c08894f 0x122c2de8231148a 0x291410c4aa981ba 0x13bc3f8887900da))) (q (q (w 0x37431f8aa9032a 0x303e5f7863e9553 0x22540ea810b0031 0x276a60bc89d111a) (w 0x122c60b833111a6 0x26244a648d38196 0x1cda4c4c6571466 0x32c4698989084a)) (q (w 0x234e038803c884b 0x227444688ff1129 0x169c2128c03182f 0x1096554848b0b7a) (w 0x2aa42128c0310dd 0x35c5c98182884b 0x253455241838196 0x293c0df85890696))))) (q (q (q (q (w 0xaac5c98b9d02d2 0x169c52283210662 0x18fc27784a30462 0x6fc05841698306) (w 0x2e745f78a4f18ca 0x21bc19882ab1726 0x2aa421281690c7e 0x14fc00f41698b7e)) (q (w 0x12a200fc19b0af2 0x1ab43b482bf138e 0x175c2bf879b0f32 0x22d40d4856d0d2e) (w 0x4245801f116e 0x141454f401f81ba 0x186400f85750336 0x5a431880010c5a))) (q (q (w 0x271200fc5bf01ba 0x7c438810b033e 0x5a431886190b7e 0x60e1988bba803f) (w 0x21742858a3314e1 0x67e085848b0ce6 0xcd451985050641 0x67e30c8183033e)) (q (w 0x50e2a4835b0285 0x11642458989182d 0x18640cf85750b6e 0x2a8a0cfc6310c5a) (w 0xcc44e181830ac6 0x16fc0cf888d084b 0x7c0b486310c32 0x67c212886e833f)))) (q (q (q (w 0x16fc0b48619003e 0xb7c51b8d22803f 0x67e2a687d082d3 0x122c49d886b1329) (w 0x13ec01e442581ba 0x16844888231128a 0x122c06e84250b6e 0x303c4534425803e)) (q (w 0x109400f85bf0b62 0xa7460282d2884b 0x234c48844598216 0x116445381830b6e) (w 0x2f54085882f01ae 0x1b9c47e88c103aa 0x122c21286190c62 0x7c445801f0b7e))) (q (q (w 0x175c3dc401f8b7e 0x1dbc33b86ad12be 0x2b24263850b0eee 0x1ab415f44258916) (w 0x10944ae83030eee 0x215c3dc44258352 0x16f446344fb857e 0x21cc245886b0af3)) (q (w 0x162600f85bf01ba 0x7c2c485b11199 0x18b6546857e8b13 0x7e00f8589085d) (w 0x2b8a22cc0dd08b1 0x234c49e4589873a 0x24cc2dc85a11106 0x18fc27789090b12)))))) (q (q (q (q (q (w 0x3742e585c70916 0x4140c6884890af 0x35c27c873691a7 0x2b2c01e49898196) (w 0x16840ca8883127a 0x26242c489330b72 0x122c31f84ef1212 0x162646985cb0b8e)) (q (w 0x234c2c48857113d 0x28222c4c01f11a2 0x634424854906b6 0x18c44a788b90216) (w 0x17342e488d10b12 0x1c1c098401f803e 0xe0c2f382f28b13 0x44c0a145cd8ce2))) (q (q (w 0x215e2ff86488287 0x1bbc3d188850165 0x15b4389871512be 0x2bf2441c29d0352) (w 0x1ee244fc15f0106 0x26844af84a9167e 0x14144c947b993aa 0x15244c948d381ba)) (q (w 0x21324e2cceb1313 0x22f40c2829b0286 0x32c0528b93058a 0x2f94082884c8287) (w 0x714285823f1592 0x24324e3cb9d151e 0x29164a08a098b52 0x234c4514a8d803e)))) (q (q (q (w 0x234a554c33111a7 0x75422c48d3803e 0x7c469895488b3 0x27140c280a495c7) (w 0x1ddc38c8c9b109a 0x754085801f12ba 0x271a4aec01f1312 0x7c0a181f50b66)) (q (w 0x22f44c482ab11e2 0x2554571801f12ba 0x634426495d803e 0x25742e08886938b) (w 0x2a3400f890d003e 0x7c4aa801f1552 0x2a36024807c92bb 0x44005800f0eb1))) (q (q (w 0x836085820c9553 0x2b8e49d85b31221 0xafa4aec00312b9 0xc4694afd8e0e) (w 0x28c4285835e91a7 0xd7e1ce89a112be 0x32c1af86bf0265 0x1c4245839d1562)) (q (w 0x167c4a0435f8216 0x262408586a7167f 0x234c198835f126e 0x19fa1afc95d003e) (w 0x2c41c186a78812 0x25765ce8331037e 0x23c44ae8989138d 0xd7c45e82ab0286))))) (q (q (q (q (w 0x7c469833103ea 0x50c57588868287 0x25520a1c003003e 0x50e0018143003e) (w 0x23521afc52113b9 0x7e0a1801f0006 0x104425483110929 0x169c50441438a16)) (q (w 0x12562f28b5c8823 0x1ab43cb8c4506ad 0x277c3b587670542 0x27941d183a50952) (w 0x37424581a90ada 0xa8414f87c286af 0x94c35687bb0752 0x15fc113879b0f22))) (q (q (w 0x175c2f386410ca6 0x19dc339881b074a 0x3740a187b913ca 0x241448381a90ada) (w 0x122c2de890911b6 0x345a0a1c01f0822 0x241c457834d1106 0x1ba3e1c5bd120a)) (q (w 0x13bc48341438286 0x1a5c104870a9107 0x1c22104c1a9057e 0x109407c82e7068a) (w 0x72c19f81530a36 0x2f7c67481fd0452 0x2de434d87810f5a 0xa8414f8357188a)))) (q (q (q (w 0x259437787971036 0x27541c383a51926 0x190432987050e16 0x82415f89e50c46) (w 0x195c24581a90ada 0x37400f830306ea 0x82427789048413 0x18c431f86311106)) (q (w 0x26520a1c1430822 0x104400f81430f86 0x50e4aa806f80de 0x1a6c50f8bdf02c5) (w 0xea452983050542 0x1e4c3cd86ad057e 0xd5c28586770bae 0x15b44f283a50cae))) (q (q (w 0x1bb40d4876f07b6 0x251c245801f0f72 0x318a0b1c0dd11ea 0x2dc411481fd06da) (w 0x3e448d87ad19d2 0x1414426812f0352 0xe8c1d288f50cae 0x1e4c2b6848b13ca)) (q (w 0x1c22104c8a30352 0x1b1410443058502 0x1c2c38686ef0f2e 0x58c18181a9057e) (w 0x24dc20889410286 0x228c06e806f1146 0x116445e414380de 0x23d445189410286))))))) (q (q (q (q (q (q (w 0x1be208806f128e 0x16cc48641438b62 0x221a037c06f0286 0x24ea037c06f057a) (w 0x50e24580dd10d6 0x58e24580dd10d5 0x8262858a2f12fd 0x9d42d381eb15bd)) (q (w 0x284235860b0ad2 0xdb423c85570c02 0x179c2f28b19044e 0x19cc33b86510ca6) (w 0x141403888450412 0x50e0a181631422 0x132426281091441 0xa84104c19d0916))) (q (q (w 0x1af44ea89650576 0xd5e28781350d7e 0x12ac1ab81871049 0x1c44228a2f0952) (w 0x239c49d8a110a0a 0x50c18181631266 0x58c03741438916 0x22d40cd893a86af)) (q (w 0x50c00083571266 0x165c42a414380de 0x2c4452481090a8a 0x259c5f5856d0422) (w 0x229c2d3889d10b6 0x28f4448848b00e2 0x1bc0a1889b07e2 0x62c3f841438b62)))) (q (q (q (w 0x20cc0c38813177a 0x7c3b586c7148e 0x122c1ce80dd0956 0x16c443f419b90de) (w 0x50e03781430336 0x25043e885f715d9 0x16341cb859f07a2 0x1d142a682bf0342)) (q (w 0x1d8c3b386ad13e2 0x38418884a90ed6 0x14cc4aa86131056 0x26dc30f850b1022) (w 0x23d44a3848b15ee 0x58c49b85e1003e 0x320c2a282a68337 0x25943b484c512fe))) (q (q (w 0xe6426187050e1a 0x84632b848b072e 0x17c35683a90fa1 0x8442558b110ed6) (w 0xf3c06e801f0916 0x94c4aa859f1282 0x251c0a985330656 0xc0c0b1893711ea)) (q (w 0x50c45188870336 0xf3c2ea405f80de 0x69c4f8859f1282 0xa7c34b87630346) (w 0x19ac25486130542 0x251c245850b1022 0x24dc2f0801f11ea 0x287a108c19b02c6))))) (q (q (q (q (w 0xa7c2ca8b1100d2 0xf3c3cf86130542 0xe5c4a089f9135a 0x8a41228b2d0b3e) (w 0x8446258653067e 0x23d44a383750916 0x58c49b85e1003e 0x20ac070819b0606)) (q (w 0x50c443805f1146 0x1ac5e6405f80de 0x1be34d830e80d3 0x50e2f585390cdd) (w 0x58e084805b13c1 0xdba0cdc2f7067d 0x2d2a108c63503da 0xaac17e402f805e))) (q (q (w 0xbf626e8c7c8453 0x3292187c38b12e5 0xe1c1d343578922 0xe9e1c4873c86df) (w 0x2d0a0cec3890339 0x3545d743a98712 0x2ce0d480b287a3 0xf0212dc38904b5)) (q (w 0x11142c38c8d0b7a 0x19bc275861b096e 0xf6e55a86190a56 0x1412212c39d139d) (w 0x122c505444581ae 0x13be0388b1688b3 0x317228dc0f90ed9 0x31c4588876303f2)))) (q (q (q (w 0x122c49d889319a2 0x26542d883cf07e2 0x7e62d389451116 0x14e6245876519a1) (w 0x2a3a2eac5bd120d 0x185a2fbc33b0a66 0x302c079821d001a 0xaac3188a4f058a)) (q (w 0x27c433c8b0a8c17 0x72c0978a7b0d7a 0xdb43b682df01f2 0x17dc30583390c9a) (w 0x128c2de8905107e 0x141431885d50556 0x7e402f85a70b62 0x20fc0c3881e8bab))) (q (q (w 0x10c41d346178a0a 0x266c53881d503a6 0x1af429f896b05aa 0x2a1c4b88ceb08ae) (w 0x42c2de89090c2e 0x7c5ee834d0916 0x15442908568874f 0x7e42ea83a68863)) (q (w 0x146c55842bd857a 0x18c45ed839d0c9a 0x3e43b6864c874f 0x17dc30583a7007a) (w 0x128c31885a70b62 0x2904588403d8916 0x22dc1e785b107e2 0x1c4245803d0b4e)))))) (q (q (q (q (q (w 0x24cc2d0893c807b 0x43c64284ab033a 0x26844b5896519a2 0x278435f86bd0a7e) (w 0xd3408584ef11fe 0x7c2458071007a 0xce41b682de807b 0x17dc29c860b0396)) (q (w 0xaac31884a310fe 0x141441985b11102 0x29ac01e88710b4e 0xf42d38881079e) (w 0xf602f81f9057a 0x19cc33b865316d9 0xaa20cec32b021f 0x7e633989d90ca2))) (q (q (w 0x4d201ecbcf0079 0x14cc0ce42bd80da 0xcae1d48594833b 0xf41d3c755003d) (w 0xf41d3805e88af 0x186431182e6874f 0x14e62a886fc8a37 0x1d8c3638b871625)) (q (w 0x1ac5d045a18ed6 0x12a43b586c7026a 0x1dcc2fa81788bab 0x1a7422c83a90826) (w 0x143c2d084ab074a 0x25042b685d50a2a 0x23d44a3848b0b52 0x3fc4438163056e)))) (q (q (q (w 0x21340c3882b14f6 0xf41d389550a0a 0x2045e241638b82 0x1ae439580ad02b2) (w 0xa0409a86c30d8a 0x1d74404847300d6 0x145437a86ff0316 0x175444388f5128e)) (q (w 0x15141f8848b110e 0x21340c3882b0a7e 0x255400f81630a92 0x24da056c5c1007a) (w 0xf405681598b66 0x58e5db8886815b 0x33443b586c708ae 0xf4056890d0916))) (q (q (w 0x122c4ac8b3e82f3 0x286410483fa874f 0x14fc59f8071079e 0x1b0c4b28745074e) (w 0x251c44381630d7a 0x2b4486895511ea 0x2b601e8179126e 0x2bdc16181bf05dd)) (q (w 0x16d405643a78556 0x2b601e8179126e 0x195c252417999d6 0x7c282884d128e) (w 0x56401e8955015a 0x82432c4159807a 0x1af44b589651672 0x251c0bc853f12e2))))) (q (q (q (q (w 0x7c056834d11ea 0xf40ac890d12aa 0x2b660a8594807b 0x10120acc6af0d79) (w 0x14fc2634179840e 0x1c5c33a8a1b0752 0x7543ba82d50e26 0x1b943098a6c840f)) (q (w 0xca447d42098216 0x115e3c989408753 0x241c498839d1345 0x11ce2de89da88b3) (w 0x1164239801911dd 0xdb42e182df0396 0x71407c82271572 0x16f41d783a914a2))) (q (q (w 0x130431882ab1426 0x17c01e80cb0916 0x194c124870e8033 0xcec2938677174a) (w 0x2a721d4c53313f6 0x32c02f83a90032 0x35c4094019807a 0x2094103882688b3)) (q (w 0x35c068810b1052 0x11642d3848b01b6 0xea400c813f069a 0x17c00f803d0196) (w 0x32c1d440198b62 0xde200fc05f007a 0x7c052405f862a 0x228a00fc019007a)))) (q (q (q (w 0xf405280dd09ce 0xf4071801f0032 0x7e06b88268033 0x6201ec5ef0015) (w 0x4743c140198006 0x19345a4822681c7 0x11ce008883c840f 0x25da252c61f0ce5)) (q (w 0x13ea282ca47020a 0x13ee0d489d512be 0x3fc2d0c977025d 0x275464345d58926) (w 0x39424d89d28bdf 0x196601884be8c2f 0x19d609781051325 0x1a5e290852f192d))) (q (q (w 0x1abe2f583b50b19 0x414419806b0fd9 0x149429a87d28dcb 0x14d613282268a4b) (w 0x18843288b550fa5 0x1bfe53286c28dfb 0xc1e18383150df1 0x1fb218ac43d0781)) (q (w 0x6c45aa443d80da 0xa7c15d41b18bca 0x168c39889368e13 0x275436284ef121a) (w 0x221c14e87130e2e 0x13bc2c1895489df 0x21dc37b44ef8216 0x168e301859c8b07))))))))) (q (q (q (q (q (q (q (q (w 0xe3a301c4e91641 0xeec1da800f0022 0xd8634983608e1f 0xfea39ec1931041) (w 0xec099442b8856 0xb3400081f503be 0xa7408582d30d8e 0x1f3c38c8d0906b2)) (q (w 0x1c42d5888a8077 0x1d960858a788eab 0x44634a811110ed 0x285a14bc493052d) (w 0x23b21acc359039a 0x1dce27d87bf0196 0x12863df84a1057d 0x2a4a3bac0b106c9))) (q (q (w 0x281415f47818782 0x1afc4ea89868f73 0x141606a8a5b0a0a 0x1efe09787071911) (w 0x27544b289790575 0x32443e1c6bf0d7a 0x4ba3e8c10501aa 0x18a416f47c38f86)) (q (w 0x318438b48118c36 0x25f240dc1131a12 0x21561ad81131452 0x216e244861115e5) (w 0x1f1438c89651999 0x18f2435c63d0f9e 0x6dc161488399ea 0x173417986231123)))) (q (q (q (w 0x173619882931382 0x234e11f86a70389 0x236e404806d1219 0xcc429287851385) (w 0x23dc039809a8a4b 0x2c7439b80e701de 0x107c20a829310da 0x26a039c52508f6)) (q (w 0x87c1b94525809a 0x23c44694373843a 0x17345ce82ab17ca 0x90430647858662) (w 0x3c425e48d38bce 0x44005800f0726 0x206a473c5eb0e1e 0x20cc40988ed86b6))) (q (q (w 0x1c1c39848ef9116 0x304a47fc0d51922 0x24f616f82e10396 0x1af447f896512f1) (w 0x4d247fca5b020a 0x1e7453f46ff8dfe 0x2bf409a479d962a 0x25c618880d512cf)) (q (w 0x2b229bc5371975 0x185453682d30c22 0x169c4a240ad8412 0x25ce60a8b348413) (w 0xcc431f8aa30305 0x20bc1e888508307 0x229c4bbc193031a 0xe5c3de497992aa))))) (q (q (q (q (w 0x1ef631085d7097a 0x188430989fd0cdd 0x257c29587730e8e 0x1ef433947738352) (w 0x32c3b9830318f2 0x1dce4af852b09f6 0x1f423dec4fb1969 0xc0c0c688330a92)) (q (w 0xe0c058887092ff 0x194c0c6867f11de 0x25fc63c86730bce 0x23be29581931026) (w 0x1f3c3e386ad0ee5 0x1f44412497f8c7a 0x6344bf88450a92 0x22d23e8c3350606))) (q (q (w 0x25fc41288451036 0x19fc1c183450162 0x19cc2f38653031a 0x14ac0c987d118f2) (w 0x1c3436286748fa3 0x3541ba8303057e 0x25ac4be88bc9037 0xe0c35e83450162)) (q (w 0x194c4c9867f0cea 0x206c63c86730bce 0x64c0d4882b01aa 0xdd447787d1126e) (w 0x180c11846758a56 0x131c09980cb0912 0x20d42a4810519c6 0x1f144b287cf0d8e)))) (q (q (q (w 0x228c437818d0c7a 0x130a301c9790cea 0x12f233ac4bd0196 0x1e223e8c58d126a) (w 0x206e19286490cfe 0x24d638788ef88f2 0x187c31086510fa2 0x14ac63c866f0666)) (q (w 0x24ea301c6030bc2 0x234a4bcc88b12fe 0x25fc466497d88ce 0x25e4344897f90e6) (w 0x2626301831f0c06 0xd923b9c9d50ee5 0x250427788bd147e 0xafc38587970f26))) (q (q (w 0xc0c0cd882b01aa 0x221c45181a911aa 0x13be0c8880886cb 0x21341a883790502) (w 0x1c9c35f8365030e 0x228c44383030ee6 0x180c2eb85e711aa 0x18342ff85c486cb)) (q (w 0x2434038820504ee 0x13a437e499b910e 0x19443e984811336 0x25ea4d1c52b0cde) (w 0x11e44cd84e902ce 0x6a419f82271346 0x1bb4295866f0ca6 0x221c45189370ee6)))))) (q (q (q (q (q (w 0x58e0b1890c9347 0x1214598897d0df9 0x20ac06a816309d2 0x1dcc35f89a3067a) (w 0x19bc49b88a3110e 0x24dc4aa83650a56 0x229a1b2c6031312 0x25fc44746fd92f2)) (q (w 0x115a37ec6fd0d12 0x58c38585a90f2e 0x6a418880d5057e 0x1c46604457910e) (w 0x1ac0954979921a 0x644065880912fb 0x4144bc84e91642 0x115c4158187109a))) (q (q (w 0x23543b988870d7e 0x1bf444388a3126e 0x31e433985d70c42 0xd96295860306ca) (w 0x28b433a83971475 0x18f43e787cd0d5a 0x25144888457879e 0x31cc2cf88a71116)) (q (w 0x19d62958c4b0c42 0x21cc4678457118d 0x167c33a8689111e 0x14ac625862118e6) (w 0xde44d78d1688af 0x213416f8351117a 0x61c13b826304ca 0x1c3c30084790c1a)))) (q (q (q (w 0xc0c19f87d1044e 0x98e46a88a3110e 0x3541fd8a5502c5 0x20ac596839700e2) (w 0xf3c131833d048a 0x228c4aa8941121a 0x19446398457110e 0x186430f86210ca6)) (q (w 0x312c4db859f19f2 0x180c29583650bc2 0x44c1ad886a84c7 0xaac5ca42658a92) (w 0x14ac38e433d8662 0x115e0c6883c86cb 0x180e007800b0022 0x19d627488ad1641))) (q (q (w 0x98a2d0c5490b41 0x18a433a436586ca 0x4cc038891110c2 0x338c3e780cb0d8e) (w 0x14ac085888b0c7a 0x3e410889448dfb 0x330409983cf10a2 0xe5c48880711476)) (q (w 0x14ac59084bd09d2 0x14f459889108ee7 0x1f4609984c700e2 0x60605085570301) (w 0x414428836d092a 0x31c33787d101f2 0x14ac31084890932 0x1ac3bf47d18446))))) (q (q (q (q (w 0x1dcc0658baf026a 0x1b1c4b28a2d0fa2 0xaac3e787c50f9a 0x222c46082070c7a) (w 0x14ac58e886d0dfa 0x19d410988c68dfb 0x84e31e87cf0d8e 0x175c0d0867d1391)) (q (w 0x122433782c7098e 0x14ac10986210c52 0x1f1c4af87cf0e32 0x42c31e87c512ca) (w 0x22a408588ad0d12 0x84e344887304c6 0x187c2b58c510cdd 0x7b42ff86350b3a))) (q (q (w 0x28ec1e783c7119e 0x12f42748397118e 0x20e233ac52b1642 0x15241e3846b0142) (w 0x1dce26384c90a7a 0x41441c836d0301 0x11e4300877301f2 0x31c33785e516b2)) (q (w 0x14ac31084890932 0xdb416e47738446 0x1de441c81eb023a 0x32c07380ef175e) (w 0x28b410987730cea 0x1f143e6895f12ca 0x2334103863d0f8e 0x21b437e868910e6)))) (q (q (q (w 0xd94131852b163a 0xa8c0fb881c8427 0x151429f83790c26 0x333c39582d10a8b) (w 0x1af4362895f12d6 0x1c40998a610d7e 0x42c47a84e9121a 0x2d341634675869a)) (q (w 0x312431485e510c2 0x1bf62958b2112f6 0x1cac168854505a9 0x1b144af896b199e) (w 0x42c09786bf0d7a 0x2640574545869a 0x65c3b9c28900ea 0x12dc0178b550a72))) (q (q (w 0x15123bfc4850a56 0xc0c33a86fd0196 0x221c47a88bd151e 0x2c741038253126e) (w 0x151646a89550a56 0x21dc35281390ded 0x1b4c4b286ef02ea 0x4144bc86bd0d86)) (q (w 0x251c47a854906a2 0x160a33ac90d00e2 0xa041bc867d068e 0x1cac0c586a51012) (w 0x1b0c36289650dde 0x251c47a81330d7a 0x7dc42d458380e2 0x252433c837912b2))))))) (q (q (q (q (q (q (w 0x27c43528b1515de 0x1cb4378895f12ca 0x28ec3a487430e82 0x84434d8941079e) (w 0x160c07c80ff0212 0xb2c1818675109a 0x23d41e08015006a 0xaac46a8253128e)) (q (w 0x24340388937072e 0x1bbc4cd41f7910e 0x25e433a86c30356 0xb2e49b888704a6) (w 0x213400282110b89 0x179424083b70596 0x2c8425e84e903ee 0x2c74103886d1056))) (q (q (w 0xaac46a89550a56 0x98c1b282130a8a 0x15c01780ae83ef 0x31240cb846904ee) (w 0x13a459883791982 0x1ddc33a872d0d8e 0x4142d084c701a6 0x14ac426854906a2)) (q (w 0xbe23c882b11aa 0x11ac08e85c307d9 0xdb40508b310302 0x221c260802f0a72) (w 0xaac4aa8253126e 0x31c24483650a8a 0x19cc181822310da 0x17943e9860108f2)))) (q (q (q (w 0x7dc24c86210cde 0x14ac58e8213040e 0xe842c0402f84c6 0x243433a80c78356) (w 0x13a43bf8b30823b 0x184408e41f78a56 0xb7208ec1050b42 0x472002c36d000a)) (q (w 0x221c0b186bf12be 0x19bc2f2809a823b 0x188424c828900ea 0x47424281f7032e) (w 0x23dc0f58005109a 0xbc06580e701de 0x81c12989550a8a 0x84c49b88d51056))) (q (q (w 0x14ac58e886d06ca 0x315c163400584c6 0x2c8a017c621097a 0x1b0c4a28075872e) (w 0xb0409a859f165a 0x2444038802f0196 0x178467c8b1d1116 0x312c3108c73136e)) (q (w 0xa240cb409b8a56 0x18042b4860d0aae 0x2cb45ac84b308f2 0x81c01782c10d5e) (w 0x2c74436809b0d12 0x194430f85e119f2 0x1462589b70662 0x250204dc52b04c6))))) (q (q (q (q (w 0x167c59686c300ea 0xbc06582c102c6 0x26c443890d00e2 0x26dc67c862118e6) (w 0x2c7400285e11896 0x43a002c2630a56 0x2b5c58a402f8c92 0xf3c4b289f10996)) (q (w 0x31e4328849480eb 0x25dc45383311386 0x1f2c577409b8a56 0x24ec4888945021f) (w 0x113c2fd85c10b56 0x1a343f4874d0136 0xbc12983750cae 0x16ac31c409b8a56))) (q (q (w 0x242b582b50c56 0x12f41cb83c10afa 0x175c18182bb0196 0x194424c866f0ce6) (w 0x476111852b0832 0x180c2f284810c19 0x47614985c1023a 0x14ac32886070cdd)) (q (w 0xd4c0ed803a82c7 0xe5c5eb8d09019e 0x32c0d781ad097a 0xc0c31082bb0572) (w 0x180c2f28c790cde 0x1ab44af811d02c6 0x18f43e787c70e32 0x94c2608265053a)))) (q (q (q (w 0xb34000852b005e 0x33e13283208077 0x33c132803b1811 0x205c20581f88077) (w 0x4741e88a9e823b 0xbc208ec52b06ea 0x27a42e08ab9151a 0x6340ca80b103c6)) (q (w 0x22320b1c21d0526 0xbc0b1803b023a 0x1efa01dc4c10a56 0xec04d411d81aa) (w 0x994301403b800a 0x2f8c32885e50552 0xec19889c318f2 0x26c295802f0526))) (q (q (w 0x2bb4423403b800a 0x131c0508611107e 0x19f433d81cb04ea 0x27c468482d3068a) (w 0x1f14085871912ca 0x99431e829d0f9e 0xa4c2d585c1019e 0x33e295802f0c02)) (q (w 0x1f144b288f3153d 0x33c45788b70c7a 0x16ac04d84c102c6 0x33e295802f0b82) (w 0x20dc2b6862d11e5 0x1bcc45a88af116e 0x188c06582c30342 0x17344e18be30e6e)))))) (q (q (q (q (q (w 0x175c2d580cf0662 0x11e4300860d0b82 0x14ac017809b0076 0x215201dc0050526) (w 0x23b4415409b8a92 0x228c1ba81931326 0x14ac0178163117a 0x23ca067c9550982)) (q (w 0x16ac35e894112ca 0x2434065806d025a 0x2f8c39b87651012 0x1cc4aa85c1138a) (w 0xbc06783310b9a 0x14ac00282930076 0x1ce0d88b5c8077 0x2512067c06d1981))) (q (q (w 0x33042658755079e 0x14f42a88851020a 0x1f144b287cf0d8e 0x33c40641db8c7a) (w 0xcfc0a0819110a2 0x179c0ed850905f6 0x194424c866f0ce6 0x18f43e786c70a56)) (q (w 0x17cc5778944819f 0x29340a0c60d0b56 0x1794240866f0ca6 0x1f144f880cf16ba) (w 0x14ac49d89110c7a 0x32c08287c2819f 0x12e442881db8606 0x194424c84310ce6)))) (q (q (q (w 0x14f445380730a56 0x33c27484851662 0x39c62f40738a56 0xb4a067c1490012) (w 0x15f4309856d03be 0x33449f84bd072e 0x338c09980cb01a6 0x1f3c36387190216)) (q (w 0x1f144b287c712be 0x201c09a41f78c7a 0xf0425e80cb0582 0x7dc460822903c6) (w 0x126433786730bae 0x14ac0fa84190ca2 0x20bc47e828504a6 0x18f43e786c710da))) (q (q (w 0x12040a041f99276 0x27c40fc8b5d0bca 0x24ec488863d0f8a 0x14ac58e8207050a) (w 0x7e60658bae8283 0x1ce03985c10281 0x20e40a0c8f3012d 0x58419f42138aa2)) (q (w 0x179c109850905f6 0x194424c866f0ce6 0x18f43e289650a56 0x2bbc4674161918e) (w 0x293430685ab0be6 0x1794240866f0ca6 0x1f144f8816116b2 0x233429588c70c7a))))) (q (q (q (q (w 0x12e40ed883882c3 0x194424c84310ce6 0x6c45ac41db8a56 0x1214598853d03b6) (w 0x14ac447816109d2 0x15c555809682c3 0x12f406582c1041e 0x22a411481e30782)) (q (w 0x25e463810504ca 0x8a41b686e30ef1 0x14240a281f71152 0x175c04b88390aa2) (w 0x194424c866f0ce6 0x206446181f50832 0x81c142825310da 0x25e466852b163a))) (q (q (w 0x16ac2f9810f119d 0x2d642f284810c1a 0xa1446688c7012e 0x14ac0b08b1d040e) (w 0x1ce03986890b82 0x20bc03681911019 0x1f3c36383d11982 0x35415e40978c7a)) (q (w 0x62c417880d021f 0x1b1c04b8851030e 0x2444453863d0f9e 0x11ac29283ec812f) (w 0x311427b8876828b 0x1edc3d986f51236 0xe841cd85fb0f62 0x27c42be8a1906d6)))) (q (q (q (w 0x1f1c3e2895f12ca 0x25142b683cf0c7a 0x24ec4a788fd1222 0x180430685d70b56) (w 0x113c1038253050a 0x14ac04b8b1d08f2 0x32343c040978b82 0x25940a041618a56)) (q (w 0x1fda0a0c63d0f8a 0xbb40c580d5057a 0x1f3c36381411072 0x231c04b888f0c7a) (w 0x4ec09b8cee8283 0x5d41d0839b007e 0x257c33d857d02ee 0x1dbc6728c6b0db2))) (q (q (w 0x152447981050eee 0x18f201fc3cf0ada 0xd141b688a9168a 0x11ac1f681e504ea) (w 0xfc41c85570142 0x175c2d588cf079e 0x206414286010c1a 0x5044368b1d040e)) (q (w 0x113c29584c1118e 0x233446188d108f2 0x170403980970d12 0x15742b087b480e7) (w 0x146c45e40978982 0x9b463580f90216 0x18142b683cf04e2 0x18342f985ab1282)))))))) (q (q (q (q (q (q (w 0x12043378653149a 0x14f404b85390bca 0x25e48689370a56 0xf3c0a0c5ab1281) (w 0x644404806d12c2 0x152408285051056 0xbec2f3833e83b7 0x1264284866f0ce6)) (q (w 0x18120f2c52b0ca2 0x194c11388d30b56 0x120463c866f1a02 0x14ac0f287d30bca) (w 0x25c0ed884d030e 0x255448688d51146 0x31ac2fa803e812f 0x16ac4a0856d079e))) (q (q (w 0x414415894711ea 0x7de1e78c6a83cb 0x194433785d703c9 0x243449b884d0aba) (w 0x25c43684c112aa 0x14295803b00e6 0x1cbc45e41e58a7a 0x15b41e78c6b0216)) (q (w 0x18342d585f31282 0x14e42f2848118f2 0x243449b853d03ca 0x25c58e8207050a) (w 0x14295803b00e6 0x1264067850883cb 0x7da067c7d30ca2 0x16ac2f989410ada)))) (q (q (q (w 0x33c2f284810c1a 0x24dc4268549020a 0xa14111886d121a 0x33e2958b1d040e) (w 0x22f4085834d14c1 0x9d403681cb03c6 0x62c0bd817d1012 0x81c142890d02f7)) (q (w 0x14243378607163a 0x5f629586510932 0xe5c2268d070115 0x1b43d28a2d07f6) (w 0x20242b683cf15da 0x18842f9818b1282 0x1204337860d0b56 0x33c0be87d30bca))) (q (q (w 0x2c74103828503ca 0x24344aa809710da 0x1cc46a89370a56 0x142e0803b000a) (w 0x256433c836a812f 0x27c44c38141079e 0x1afc35e89d512ca 0x20ac40480d5057a)) (q (w 0x76c42681870316 0x235449b88a312aa 0x1401d8073121a 0x155c01f884c819f) (w 0x20ac227894711ea 0x51201fc5ab1282 0x50620f8415013e 0x258435e86791535))))) (q (q (q (q (w 0x22f408581458266 0xfb4029818106da 0x1b4050817b08d6 0xfc0a08809032e) (w 0x175c4a083cf12aa 0xa14300860d0b56 0x33c4368b1d040e 0x24dc29584c1121a)) (q (w 0xec002807311aa 0x142e0809708f2 0x2b2002c0050b6a 0xfe0ea803b8216) (w 0x14e0ea83cf0075 0xcc44e181bd17f1 0x25e05c80f080e7 0x2b6274847d0ad1))) (q (q (w 0x33e66786bd1981 0x2a4a0a0c1a912e1 0x1814306417b8c42 0x19cc2c3817a82fb) (w 0xbfa0bdc52b18f2 0x606295870f11ce 0x18840a1800f0725 0x604549861701d6)) (q (w 0x12075c52b0e1e 0x634420400587b6 0x24840c0c2650287 0x76e0028019123a) (w 0x1448e83d10e79 0x6400281430032 0x32c5d7884083cb 0x7de44b8b930f0a)))) (q (q (q (w 0x24740ed88b103ca 0x6020edc0050032 0x1a2449041818032 0x76c131c8c90427) (w 0x76e0028019123a 0x14c132c5a7122d 0xad643d80050032 0x81a067c549019d)) (q (w 0xad44804207963a 0xad6002801903b6 0x634420854911fd 0x140c989211042) (w 0x26f45f788970032 0xad4458891510f6 0xae600c800503b6 0x2102160c5491a35))) (q (q (w 0x24841e782c1030e 0x21ec03881411042 0x245448082b91192 0x76c1328019000a) (w 0x51215cc019000a 0xf3c326876d01f2 0x24842d389170c16 0x1c415c88970bee)) (q (w 0x21ec15a88b10c62 0x76c00c80051202 0x24720a2c1db0b7e 0x14c48041db8b62) (w 0xad6002801910f6 0x1400c83d10285 0x14c405c83a68573 0xae444b83311726)))))) (q (q (q (w 0x167c48b82b51162 0x5142f0894d1042 0x98c00c8005123a 0xad600c8005123a) (w 0xad615a85b10289 0x51615a85b50289 0x1400c81811241 0xad62de891c8303)) (q (w 0x1400c81450302 0xae60ca87fc8303 0x7dc0a285bd03c9 0x60445885bd123a) (w 0x98c0028019028a 0x51415a8019000a 0x89a002c019000a 0xe2c26241458512))) (q (q (w 0xd2453e41818712 0x7be0f7828a83cb 0x43643b810d0221 0x38a088c0651665) (w 0xf3c51d40e3822e 0x7de10c8872822f 0x6c6274852b0361 0x2cb2145c02d0385)) (q (w 0x156c18342b5872e 0x19241be8c428597 0x338a176c6290c36 0x19c5f842ff81aa) (w 0xc862498b82860f 0xa661e78a190531 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(2,2072663),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,16979255381),(15,1035913683047981077),(17,130868728892618215167950853),(18,792726454290980997),(23,139102986444974),(29,463918595073040422),(30,9335119974269313196165),(31,463918595073040425),(32,1612345298024325127),(35,129659876868988179732037639),(41,463918595274367017),(42,1035941177416278183),(47,11806208975237974171677),(52,216195324518236177),(55,2150098845719558045365482201071620),(57,9335083946570933510313),(58,8377244288122392044371283758735433),(75,810733704968315012),(77,4685864846376405737503),(78,71937838568131166416920721),(82,1116978477548609557),(84,138550545686580),(86,999920077851173065),(88,106115691372716),(89,7261835529744121302002566739337220),(91,1531274456545288211),(97,544982288719904821),(99,13134536697924534214661),(103,4685864841978359046152),(113,824246153117728894),(116,609133602681357536394053042308),(117,76473007681314534593249460),(122,116560313417877),(123,8412688192242479177875),(126,153935319040019),(134,983027757818548728225922801668),(135,1261048031395160081),(136,153934379589637),(138,864790093025452084),(139,12101528030948740333609),(142,270246217769000982),(158,389329884951174371177438964367626783047694),(159,85770363379733),(160,3726535066004918345736),(161,116561185243166),(162,102266461061265),(167,549710667369995835210221011076),(168,544759510679549850211432243333),(170,51177427936563469212387987540404125700),(172,1265541735216627734),(173,7969916788280344510597),(176,76472970778817538450620616),(177,7896075758893165568169),(178,2793593),(180,609136019684333936175377432744),(182,262460819745340580137078677510),(188,564567459035597412695129890952),(189,1139536614303375548),(190,8707899145068238733486),(192,188022797295683),(193,9335174016364457664680),(199,981897982155915292),(204,139101979811997),(205,7084410015749225414812),(206,16979968157),(207,51177427936563469212387985891740778502),(216,139102516781257),(217,10773348923201055662084),(218,98964167204916),(231,10920688690259443122183),(237,125908309442644),(238,126035128804232467466305562),(239,252559716987521837668862312452),(240,125357278396444),(242,1139514613868953628),(247,1040435979809603719),(251,92363272028190),(252,81921737154591),(255,9076770979996205637767),(259,139102986346670),(260,16711139430),(261,8120336392),(262,106115086606359),(264,8523220018653901873302),(265,116556353404993),(266,732948758531360015135107252228),(268,106114146697246),(269,1769972931565568044),(272,881501563282706316697627066372),(274,1333105625097642020),(275,12483674284),(276,959367338091946117),(277,93091900287288364071419924),(278,1134999473597915176),(280,109964115124233),(282,981897982156013608),(286,126034501461787381667758092),(287,139100369068205),(289,1139531664621707438),(298,12953042972),(299,93091014645392451370721300),(300,711654508736004117),(301,17614360255194815450199064448174727207),(302,886453927976544622506294968343),(303,1135012667737448512),(305,116561118437460),(306,136903425572948),(321,106115355779241),(325,810742502202318989),(331,1540282755446136851),(332,487341176016934536553771162314777223544836),(339,307041169708493860410606764060),(340,981897982156128310),(346,9335115476717939228741),(348,116561185243152),(350,153936526999569),(352,572004986129735688),(357,262463238002875734110222065670),(363,888879335660382870523494055958),(366,104465886920854),(370,1107989974220185750),(372,1333122117302255623),(373,10478164997471759212564),(374,9335002866933965447337),(375,9335183005420965167254),(376,54408155911284314405404804),(377,106115691282591),(378,126035017979635242799349786),(382,139102651064453),(383,66524010487830),(386,160950945671151464656895377425),(387,1477236208014245893),(391,32039670540121858879045636),(394,1026935627428962436),(399,105565196853300),(400,188022797295635),(403,103915996954781),(405,59485103001838242485684987619474292740),(411,1031424932129906845),(414,76472970675218252400263336),(416,28789866504),(421,9076667379610442629270),(427,188022595969055),(428,11437553313092724973609),(431,1139532215585603648),(432,49183504813245866964854251157456994308),(436,138551351042169),(437,1612349146651205702),(438,105015642783903),(439,30225949719762040749342724),(440,968374537145360519),(441,105015575683230),(450,80273342496835),(454,14610298719827592028177),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,15436906723),(468,9335079421529151479956),(471,1107986125795016852),(478,1026937276964864197),(479,954875284611965077),(481,1026937276696404100),(482,1026937276964839556),(492,12027664488512367419431),(493,16980582613),(494,12027736550504854511622),(501,1035941177416278150),(503,1035945575865442438),(505,108202661326185793906581542),(515,1135006070667681844),(516,139103590383803),(518,1139529467276435661),(519,119688268305299409180672066),(520,15503130696),(521,15053020595190753755202),(523,112709740839044),(525,896324638145159302),(526,113809252466820),(528,6247608626919665849943406823251988),(529,120406322233476),(530,31133566511758590756855849),(531,1121518367436087446),(533,12101428946259380060168),(535,1139547607807819828),(541,126035128835749417312296977),(542,711647910860931081),(543,7969961830873688367239),(545,139101979844796),(546,572004987136368669),(554,1612345298024800335),(555,869275001425002526),(556,756690505009790997),(558,130568047225458517709733902),(560,9076770979996205965462),(569,65894058146376852752597022),(575,7969916788280344584325),(586,1139541012484046974),(592,69292256807205571728195901653097193508),(594,139103456428220),(595,262470492295739760873408970758),(609,93096623194273017586163732),(617,999917878962077846),(620,118211393167510),(627,139103590326429),(631,136349978918928),(633,9335119960524209971369),(634,1139516820879220905),(636,139103052849180),(637,126039851738173835412054036),(639,138555311235258),(640,1130525566757953671),(641,28412044404934394966654998),(643,118210990170247),(654,487302628465916385529092530473523625476100),(657,995408780232728640),(659,139102919237789),(664,76472380379407893694480530),(666,105015844151468),(667,1139548158973976733),(668,1117015316825890936),(675,1040432131384615062),(678,11363433064927097757716),(684,614083549412826601206813065336),(691,1878047778421571637),(695,1031445275377049801),(696,9224480049372071608498),(697,1135037413527748780),(699,9076622342513382047892),(700,136902083149888),(708,169876023050248),(715,1842018981268070406),(717,131405062922374),(721,74357461319989076585472166),(726,16711868599),(737,1040432131183337631),(743,15385039467770274086965),(744,12544348975607361216585),(745,32947139744644019507281964),(746,51682885140499),(750,1135043454063018049),(751,1639378441399271468),(759,15385071001762416369684),(760,131407076188334),(763,1139536062198382749),(764,1648378493358686254),(765,1648386740299874350),(770,131407076245678),(773,5050889512643931194787782383173788),(775,106115557138606),(786,1022438075987951764),(802,1040435979809603753),(804,139101174472878),(806,139100905971886),(807,9076662876011016405140),(810,8191327264457543311495),(812,8117540287062857785477),(813,1387141674270367773),(818,1139548157161939118),(831,12953534641),(839,1751936540138848260),(840,1396185707164516383),(841,1769950938648330244),(842,1787965337157812228),(843,1139532215988371540),(844,126033025614159698469126149),(845,1823994134176776196),(846,1842008532686258180),(847,1603340847750471748),(848,128450877253388956818538501),(849,8043748802220925706372),(850,10920927390935567114248),(851,1139536612759666865),(852,3514653),(853,14646976032994075500562),(854,3547445),(856,1139510222534189204),(858,3350797),(859,119860794826887),(860,3481873),(861,981897982156251301),(864,3449113),(866,3514649),(867,3547417),(869,3416349),(870,38365811920806453636391324482660539411576364630033),(871,262470492037476332793191841836),(872,3547421),(873,3383583),(874,1108016912255041711),(875,3514655),(876,3547423),(878,10810269458237556883522),(879,981897982156111924),(882,6198817656678209740809),(883,136905774579814),(887,3481897),(888,3547433),(890,14499618272979467206722),(891,1783483730447679532),(892,1819512527466643500),(893,1842030525603495980),(895,360328107061837832),(896,1135026966690889852),(897,1135026966892191868),(899,2531609),(900,1387141674538803220),(903,1031444175731146949),(904,1265544484197122068),(908,3547447),(909,1878068121400131634),(910,9335079442971306139816),(911,119860794826878),(912,1035947774888738918),(913,1031442526463664276),(916,135802303979668),(920,11363649242107862130708),(921,1139532214645030940),(922,1860038328989442086),(923,1139531664957284500),(924,105561505865792),(930,3481929),(931,11363649245956354228265),(933,9224480048822248685746),(935,14610298737421724516418),(936,8449581680389965119635),(937,80273342496875),(939,1026900988382969956),(940,900800198816596040),(941,32039854998555396720312336),(943,954843394345042004),(944,309516143387834308217084084246),(946,100066162040855),(948,3514709),(950,1107986125795221654),(952,968391031363379333),(953,7674750854405274304647),(954,1040437629076996246),(956,864771401797632064),(957,1134987379439861884),(958,12952256540),(961,80273342496894),(963,963850593599782998),(964,1062963875161702575),(965,819735405523927094),(966,1035908187637710950),(967,810728206269186100),(969,1603340847884836900),(970,309521885785527021147976441885),(971,3481957),(974,255046176679795866753950859272),(976,3137895),(977,3481959),(979,819754093932625941),(981,269902968788186869195566759980),(983,981897982155816976),(986,1139531116745236680),(988,1337602078234935316),(989,1860053722890649650),(990,76472675203008811309015060),(991,270246217768943636),(992,1139527817203187846),(993,3468379732013882720276),(996,38387453520385335926317078),(1001,1117012568181407864),(1002,3394583755667622141972),(1003,3416445),(1004,544968543817842708),(1005,9076770979996205965510),(1007,3383679),(1008,13134536697925339783204),(1009,3726656680789190803464),(1015,2433145),(1020,13134644785966536695876),(1032,116011228913830),(1037,9335115465172194959549),(1038,59152694578462176571797440854736879652),(1048,869295345141858454),(1053,549711876443434446675709739143),(1061,122060556402769),(1065,7969952817076222886035),(1067,1139542112867983549),(1068,139102651064468),(1070,139104999669917),(1071,120960709157065),(1072,66498779297103047728365716),(1073,66526157971478),(1074,9334921796642577686697),(1075,2048733844561170060473979378106388),(1076,13134545706772720951337),(1078,139102516584605),(1089,4464607518425262374934),(1090,13134536697925339521029),(1096,846776247694762153),(1097,1026930674659663941),(1103,386578382959305066761281567924922548912145),(1104,13208332683068834127879),(1109,1117019166727536681),(1110,10000211990),(1117,262463237744594295481530769412),(1122,824258248953725061),(1133,1117002668415320073),(1134,138546787590209),(1136,16912425025),(1138,7785350250756039655556),(1140,122060556402895),(1141,139102919516314),(1142,4685864838129934131229),(1143,1139540461989929149),(1144,103366241173637),(1145,12618144960200697258015),(1147,1116972980930379896),(1149,1026924081684324520),(1157,17613609726801645310645872814238875652),(1172,139104060407869),(1178,626468994951350369809216315581),(1182,4989943235028163120981304092057673),(1183,12618969110134265028615),(1190,139104060186781),(1192,59153161081313119090358125309091921969),(1196,12618036868861838114889),(1197,262470492295739762522475110406),(1198,1139536612759625909),(1199,3416421),(1200,423386198426435592),(1201,1387155418501275701),(1202,3383639),(1203,270245117116448776),(1204,108210298300744259275636758),(1205,3383607),(1206,571987391796207624),(1207,572003885611655199),(1208,292763115253374984),(1209,11474370266437979136041),(1210,2810137),(1214,1261030437128667153),(1216,7969952822025367224453),(1217,7969952822025367494789),(1218,1387141674136125469),(1221,139104798736604),(1222,138546787123230),(1223,360328106927636488),(1224,136350113136704),(1225,136347495432222),(1226,16711139400),(1227,274854729019115366590001463342),(1228,122060556402889),(1230,2548021),(1231,107606942186582415551791124),(1232,3416405),(1234,968378385771675798),(1235,1040449725718405270),(1236,1121514518809403542),(1237,972894631594926281),(1240,79173293252617),(1241,1387138925356941332),(1242,136905774579798),(1243,139103590645948),(1244,1121518367436087431),(1245,10134659193),(1246,16711876791),(1247,117110606307475),(1248,106115624304809),(1249,1139548159443738805),(1250,136352394838046),(1253,120960709206164),(1254,12544240884268099248157),(1256,16711868629),(1258,3416373),(1259,139102986543292),(1260,139101979771037),(1265,2924885),(1266,30528992889958886600376340),(1267,188022327394323),(1268,855784546259771542),(1269,9076770979995400429718),(1270,139102986403949),(1271,1265562078530797588),(1272,3383655),(1273,414377899525832712),(1274,9076798003793396162710),(1275,1139532766012637389),(1276,15384967400829514850324),(1277,139104999612573),(1279,968374537145335958),(1280,846776247426293908),(1281,11437553318590417354790),(1283,1387154318989631508),(1286,1031427681043259565),(1287,1603338098971279396),(1289,100617461989524),(1290,1535771458297954312),(1291,1396149973036736550),(1292,1540287703248609299),(1293,3514711),(1294,30528513198026485101936648),(1295,2150190453584585897409895756611588),(1297,1531278304836354068),(1298,9335160511064878760114),(1299,8412616123095850721344),(1301,130849199235121),(1302,3514697),(1303,22884286472),(1304,12544240884268099321929),(1305,98966516178965),(1306,27917451272),(1307,106115489980583),(1308,102770058275970783453151252),(1309,1477220814650114089),(1310,8412616116498780954676),(1312,8412616117598292582454),(1313,103366375415972),(1314,136347495743560),(1316,32644723813290777401393160),(1317,900805693085909013),(1320,99517749108884),(1321,1387155418031472676),(1323,22078980104),(1324,1481731012152557588),(1326,92368641007625),(1327,11437445230550092947487),(1328,279253416017051656),(1329,2793753),(1331,153934379515921),(1332,1265559329550417942),(1335,1950105371452784676),(1336,414377900465373204),(1337,3394583760612337287176),(1338,30528992813381748808515604),(1339,153935319212039),(1344,389300641935207681905832873525591345864708),(1345,1108007568553975958),(1346,7084252354570109820981),(1348,112163609419941),(1349,972895731307806868),(1351,9335079442970970595496),(1352,1261055727171174407),(1354,292764214899236872),(1355,19931496456),(1356,1333105625097642022),(1357,15237506057473788264470),(1358,819740899793092629),(1359,106115086336030),(1360,1531292598621872157),(1362,954848893044170884),(1363,2040023),(1364,981897982156275784),(1366,1031427681043259561),(1367,2150128559605231334346751075393563),(1369,1135024764445753439),(1370,16712122581),(1371,105565935476894),(1372,117658348609669),(1373,116558702747783),(1374,118211795779732),(1375,1108005919353659590),(1376,972895730301067411),(1377,9150553435095270719608),(1378,1108003719927611542),(1379,1116958684661604383),(1380,3468402264857574031380),(1381,109960826789897),(1382,869298644079460476),(1383,1116998269227999352),(1384,841868142865338988141386137620),(1385,116010624778388),(1386,9261373529272213880982),(1387,1107986125592780823),(1388,1107994922022486151),(1389,74960337616136971368841336),(1390,314470321470415540720478142508),(1392,1612380483202375778),(1393,8456536136),(1394,85837127803408787481796628),(1395,136347831435329),(1396,9076694401208206639236),(1398,13208364209366475923529),(1399,13208364209366677250121),(1400,9076798004892840640662),(1402,103366240837765),(1403,139105000005820),(1404,1135023662853726292),(1405,31133566489239492302766102),(1407,986407080079966358),(1408,100063947726902),(1409,1040432131183132807),(1410,7822131125819338842196),(1411,4685887373722404511764),(1412,1031423832416747653),(1413,1612349146651205670),(1414,1040435979809603759),(1415,9297983259302731743356),(1420,1026940575633997924),(1421,2924825),(1422,139102986346669),(1423,102762421355449467036540948),(1424,1139529467276443796),(1426,12544348966810663952413),(1427,1135011022027219100),(1428,136352394838044),(1429,1130533264211607716),(1430,9335115476717939490980),(1431,9298185943824139460677),(1432,122060556378313),(1435,9150454324015550668885),(1437,74961333785352945877303326),(1438,1531305792627163204),(1439,136354810757222),(1440,4612068869477637472276),(1442,1697904892972613687),(1443,3394583749619435692052),(1447,13208332681418425950249),(1448,13208332683067693391913),(1449,1535760461839351828),(1451,8117540287063797440645),(1452,981897982156210240),(1453,12101519022650443767849),(1454,119860593524862),(1455,7932924193449842868350),(1456,1396149973036711967),(1457,972894631594852373),(1458,31133566412661804285370376),(1459,1139547059999326328),(1460,864776896066879509),(1461,37480722203628425615786028),(1463,9335043399330544672937),(1465,25390246441303524251942918),(1466,103366375415956),(1467,1040432131183288470),(1469,1139542110049312935),(1470,1612345296145506342),(1471,9298127387684947132540),(1472,1396146124343336982),(1474,93096623194259816534417428),(1476,3088741),(1477,544994935452770340),(1478,6896281739058667973788143892611076),(1479,126451958202433),(1480,869298644079050780),(1481,1139516820879220884),(1483,8120352776),(1484,1603340847884836932),(1485,12618036865013211799574),(1486,1139516820879220900),(1487,37480722217145821701881900),(1488,136350113136656),(1489,139102986404019),(1491,9335043399330074755220),(1492,228703317688337),(1493,25692367197723395124002833),(1494,92367097438248),(1495,66526292205588),(1496,990910129817288852),(1497,1477224663142154281),(1498,887312492832915590),(1499,153936527171604),(1500,74357461157846294518423702),(1501,9335165015761937146024),(1503,76472970796820940031697064),(1504,959376134184804486),(1505,1333121018260430853),(1507,968378385771700374),(1508,76170185763930494244798588),(1509,1265537886321950728),(1512,74356870862035935812698271),(1513,109964115378206),(1515,195720251220036),(1516,1396146124410372127),(1517,16710942820),(1519,14905446628855839596585),(1520,981902380337037398),(1521,869298094457880751),(1523,614085362838499057492575682680),(1524,7969961829224622252167),(1526,1067479017848799284),(1527,9335079441322038698152),(1529,31133566403654604560826376),(1530,959372835784401053),(1531,10920936392636995239944),(1533,1396163716931960851),(1534,999917878961037335),(1535,14094388902452215398462),(1536,68916741670855888258367620),(1539,23958028296),(1542,139104999669933),(1544,609133602681357536392912289938),(1548,1121517267924459668),(1549,139101979713693),(1550,216195324652470280),(1552,995412075881840772),(1554,139102651064516),(1555,981897982155661433),(1556,869287647956467848),(1557,1396198901773951014),(1558,8523395679932774531204),(1559,2941209),(1560,981902380201853007),(1561,963857187447693335),(1562,15053002578593220976646),(1563,13134644785966536564809),(1564,1396161518579933215),(1565,9076798002144061571143),(1566,1067478469435760772),(1571,139104999956668),(1573,139105000005852),(1574,12101519022649973981192),(1577,139102986404013),(1578,4990042280206309504225034221305990),(1580,8412530547011919970436),(1581,9076770979996407218326),(1587,37480722203628425615786021),(1588,56826646987983072070380302455825514500),(1589,33249260510085932839911446),(1594,69520245214845237038596230),(1595,16711852215),(1596,139104060350652),(1597,1031423832416821381),(1599,107606942218116409841975316),(1600,990910679707410633),(1602,1540278906820018231),(1604,1387141674270367764),(1606,990910679573217413),(1607,414377899525849108),(1608,153935184896022),(1609,36875853429412795251048468),(1610,999917878961578119),(1611,981901280825409620),(1612,3375225),(1614,8117540287063193264261),(1615,122060556394697),(1616,1396149973036736543),(1617,972894631594926228),(1620,76473782453540939986329746),(1622,11363577191111095369757),(1624,544991086826258468),(1625,8523368657784919343254),(1629,1139548159443738781),(1630,1616832403098599465),(1631,1396185707164639263),(1632,153937466613768),(1633,8449581680390569533588),(1636,9076798002144061571207),(1637,8191327264457945694343),(1639,1860038328989499447),(1640,12544240880419607224340),(1641,1139528917520589001),(1642,1139548159443837125),(1643,76473671809139382561579140),(1644,1139541011276013700),(1645,153936527015953),(1647,1652857348336697348),(1648,2302073),(1649,8120352788),(1651,8412679160296561352741),(1657,124833028351988749761298454),(1659,999917878961954963),(1660,139104060407987),(1661,7822320307245963001928),(1662,954848888547090453),(1663,116558701961237),(1664,864795044384989340),(1666,66498890031625530464845957),(1669,1540300897388216351),(1670,13909259409475521249300),(1672,10920927384338698674184),(1673,169878103498774),(1674,1107989974220185766),(1676,3800308532600386011144),(1678,1261054628464869384),(1679,1603336999258267693),(1680,3506297),(1681,74357424264358147099312296),(1683,2150190453584401461496005454520324),(1684,93696436993080272397582358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3452111c223040d 0xa621a4c1e90c6a 0x1a6214cc96513e2 0xe8406f807f00c6) (w 0x18544f24063835e 0x37e0d4839d14ea 0x1d4a0d7c0ef1611 0xd96007800b0022)) (q (w 0xe2e24b84dd09a1 0x35c1ce8c0717ad 0x201403681931052 0x1b5430643a7832a) (w 0x103467c82870783 0x14ac0b08c3d005e 0x125c26e82fd184a 0x18dc2ba83a71232))) (q (q (w 0x24d40bd43a79212 0x178426e8c250f6a 0xf4606b820a82f7 0xe9c499817b1232) (w 0x201403681931052 0xf020bdc909032a 0x19dc67c86490702 0x157c2a783650bca)) (q (w 0x13e21d3c6370aa6 0xd9426c80f910c6 0x14ac290852f1232 0x121427183a70ad2) (w 0x1a244a588d102f6 0x5ee2d689470d0a 0x253a1b2c39d17ad 0x5ee45c892702f6)))) (q (q (q (w 0x242a1d3ca070951 0x10e404243ed839a 0x10c62d9890e8817 0x184426244399272) (w 0x2c92229c45508a6 0x19ba234c0e116a6 0x15a432885210c12 0x1b410544938a42)) (q (w 0x13de0818ce2898b 0x232c27cc689125d 0x146e00289128a0b 0x98a292c0051195) (w 0x19442908673066a 0x14dc27c852484c7 0x1944131800509ba 0x312c61e42638926))) (q (q (w 0x52400480bb097a 0x2ee33982fb0cde 0x2ea29bcc4b1245 0xbec126833f031a) (w 0x1264339866f0a12 0x1484328891309d2 0x2ee00282630926 0x270c292800509f1)) (q (w 0x2ee29086510176 0x354105806d0571 0x84c46489c3112e 0x138c26e88211202) (w 0x148432882630176 0x31fc44d40bb8926 0x6543f94213947a 0x2254105826380da))))) (q (q (q (q (w 0xbee3288ca88573 0xcfe0588bb9044d 0x314a24cc06b0415 0xfac19f84f98666) (w 0x3040a380c509b6 0x6340c982fb001a 0x18dc4758521083e 0x153c24984e3093a)) (q (w 0x225c00c88988183 0x19cc0b18648818b 0x30432885211386 0x4ac14d8710828f) (w 0x1dd40f680f905be 0x21f406a849883db 0x226441187ff1256 0x270c2de8147000a))) (q (q (w 0x65406086510a42 0x1afc2e78536828f 0x19cc4898303026a 0x1b4105892b07b6) (w 0x208c3ff890301aa 0x30429089c31132 0x2402060c1950ca2 0x30217dc7fd00da)) (q (w 0x32ea060c147000a 0x30606086510a42 0x51e57b85e111dd 0x14ac27a8163005d) (w 0xcfe141838282c7 0x244c26dccf70a61 0x1c745f7852b0abe 0x1496002895d0bee)))) (q (q (q (w 0x1ac0d487ef0401 0x21ec48e8915112e 0x269c61e45378ffa 0x7c429b8c2518f2) (w 0xb8c10e83330396 0x18dc553811b0696 0xacc00680090a4a 0x72c418802e8a6f)) (q (w 0x1bb4095820101f2 0x151606a84fb0d7e 0x14ac03581931046 0x21f43ff892319ce) (w 0x1429b88991226 0x134229bc1950a4a 0xbfc410455787be 0x2c22adc0f90326))) (q (q (w 0xb74311837d181a 0x1fbc10081cb05c6 0x1ac0d4891d0ab6 0x245444b8637154e) (w 0x1448987fd10f6 0x2c822adc1950a4a 0x125c26e82fd01e2 0x339c03585448b03)) (q (w 0x21f43ff89231046 0x14ac0c985811132 0x140ca85370ab6 0x64c41145378a4a) (w 0xa2a2adc0d50a8b 0x113433b8b2d0666 0xa2e23e83ad0bd6 0x138c1458c81192d)))))) (q (q (q (q (q (w 0x134431081468b07 0x160c34b855307be 0x51e31b80c109c6 0x160e0c98cfd0415) (w 0x21ec0a3890100e2 0x2a9c48e4147912e 0x142928913028e 0x154c07541478a6e)) (q (w 0x125c26e82fd17ce 0x33dc07445a19256 0xbf407585530716 0x3a631b849709ba) (w 0x16822d6c0710415 0x22642ad83db0416 0x1ffa2adc0c101d2 0x156c2d0c06b032a))) (q (q (w 0x51c06080e910fa 0x3a600285250a6e 0x110c008414782c6 0x33dc170855306fa) (w 0x64c2c082b30236 0x18dc26e8c2509ea 0x51e07480c1028e 0x58e22185c10779)) (q (w 0x101432a80790839 0x154c67b847707be 0xef617d858280f3 0x138c03c869716dd) (w 0x225c0ca8163077a 0x1e62da8aa7123a 0x1b1409585c105f5 0x3e414d82bb0e1a)))) (q (q (q (w 0x19240f189e905be 0x35403c830306fa 0x20840ca8637112e 0x46c1a540798326) (w 0x58e15588650a62 0x244c31b819300f2 0x1e600280e9028e 0x532074c63702c5)) (q (w 0x46c17080c906c6 0x32631b82b3093e 0x157c1c8803d0ced 0x138c26c84d509ae) (w 0x13542b18b6e807b 0xf456280550aa6 0x19c201ec6370182 0xdf401e862109e6))) (q (q (w 0x2ddc170834b05c6 0x634064863706e2 0x192201ec0c10326 0x19ca02ac37d13d2) (w 0x18a402a8c4715e2 0xf631b803d0c46 0x51e15882d9067d 0x5361c183010505)) (q (w 0x134431585990729 0x58c2448a7282c7 0x17b4124820f00ae 0x534058837f05b6) (w 0x311c339850b0ac6 0x64c0a586370ce2 0x51c07c80c1031a 0x6e40128250828f))))) (q (q (q (q (w 0x158c33484d10722 0x1b7a012c6210abe 0x52e0c787d305fe 0x2c416d8025005d) (w 0x194c141838306ce 0x64c5198637028e 0x6340c980c90246 0x9d2012c03d0182)) (q (w 0xe44005846508c6 0x14bc2af856309a2 0x117c220800a828f 0x1fca0a6c4d10ad2) (w 0x1f6444a41638fb2 0x58e46d816300da 0x5342a985e50015 0x107420b814a829b))) (q (q (w 0x52e0a38aa7029a 0xaec2eb8bed0425 0x63e1ce8b98829b 0x27544d0895f0299) (w 0x138c0b1812d0d7e 0xa6c0a38cf90296 0x192417681e305be 0x94181837d0702)) (q (w 0x32401e80f90246 0x65407480f51466 0x30432b8193031a 0x2a9c31b80790946) (w 0xf6231860c804b 0x35c0ca84c50ffd 0x16fc49581931046 0x32601280790032)))) (q (q (q (w 0x142c2978c311719 0x1644d084f30cee 0x18f410587c700c2 0x1ffc166817b0182) (w 0x64c41180d7032a 0x3a600c85bf1256 0x240c07485b31245 0x9403c80190192)) (q (w 0x3a62df892a8193 0x32402a80f905fe 0x64c41184f51132 0x9603c8019004a) (w 0x8469383d316f9 0x15340cf82bb057e 0x24944ea89f913e2 0x4d40f686bf0d7a))) (q (q (w 0x208c44c8a3304a6 0xcd419886490162 0x6447183030666 0xb7c2b18ba280ab) (w 0x90a064c367146e 0x32606483830ac6 0x19dc27d85ed1245 0x17b438e889881eb)) (q (w 0x158c43e867701ea 0x32405881350d7e 0x16f4481823100aa 0xb340bd802510fa) (w 0x1e400c8631137a 0x3745c9889880ab 0x24aa064c0190196 0x168409a40f58416))))))) (q (q (q (q (q (q (w 0x21f402a892b19c2 0x1e400c80c9004a 0x3261b3802e80ab 0x24dc5ce85ef1145) (w 0x4b62eb85ed0492 0x51e2a984e30aad 0x163445181a11471 0x24341ce893712ba)) (q (w 0x19c430f8621028e 0x2d9c4f98397025a 0x27544d080c90a16 0x67405281350d7e) (w 0x15431b8079154e 0x1ac1b386490162 0x1b3c13d81ce8193 0xc244868399094e))) (q (q (w 0x123c24682bb028e 0x153425486150912 0x1b0c4ea89a10dde 0x113c09a89f30d7e) (w 0x142c2998b671056 0x4b606e806b11ea 0xb7a0a5c3970985 0xe0c3118243146e)) (q (w 0x52c4fc414d8ce6 0x2a9c03c84fb126e 0x4d435f89d500aa 0xcc4451414b80d6) (w 0x2940a683030296 0x2a9c31b80790326 0xe0a0a5c0c900aa 0xcc44ae833d047e)))) (q (q (q (w 0x5ec0a5812d1146 0x9416680790032 0x2a9c40480c90c6e 0x94443819500aa) (w 0x2092064c055154e 0x594256412d87a2 0x2fbc26d414b9466 0x15401280790946)) (q (w 0x6a4686863c829b 0x52e519814b147a 0x52c48280710259 0x58e0b289cc825b) (w 0x4b4409887910fe 0x9403c8553029a 0x14cc28580c900aa 0x44298814a825b))) (q (q (w 0x14cc09682351632 0x128c060850b0a5e 0x4b601280c900f2 0x28cc3e384fb0571) (w 0x32403c812d177e 0x52e064863d004a 0x28cc0a585ad1209 0x32403c812d177e)) (q (w 0x175c34f414b804a 0x26844af86770956 0x30c3e38303029b 0x21e443f839d0c7a) (w 0x1e4519814b10de 0x940968bbf0192 0x2b2c43c412d8326 0x10820a5c20b14ba))))) (q (q (q (q (w 0x30c3e783970d5a 0x178433b83030c7a 0x25740c980c91466 0x28cc15c8079025a) (w 0x4b44ae80c90326 0x6540a5416580f2 0x5942998a33033b 0x324012812d12ba)) (q (w 0x14bc145412d80f2 0x6e624c87ae82cb 0x73e07c848914e1 0x320426c81470a16) (w 0x6e411a41ed89c6 0x28cc0b281b983da 0x18dc01280c112ba 0x32403c812d00aa))) (q (q (w 0x28ca0b2c193032a 0x1fca0f6c0cb1726 0x84e24c88010f7a 0xf84440856d04b9) (w 0x188466a423f878e 0x1ba411f8ac5080a 0x3e407d89f10d36 0x1f1402b805900c2)) (q (w 0x1fc431e820b19c6 0x84c43a887f03ee 0x6e4297847d177e 0x6540c9816503da) (w 0x9406082cd06ea 0x15409684e30c6e 0x4ca012c0c900f2 0x6464b405980d6)))) (q (q (q (w 0x3c1f5406197c2 0xe3c612407988be 0x3262a784928183 0x943c58cbf08ad) (w 0x5962aa8124825b 0x49426b8619188d 0x6e619880250aaa 0x6e4269818d0249)) (q (w 0x94271812d0f1e 0x4b44b58c98825b 0x13440b284d6825b 0x107409687d30c5e) (w 0x32435180250f06 0x16cc1e2412d89c6 0x14ac0dccc95080a 0x1adc0078c810aa6))) (q (q (w 0x138c06486a3025a 0x229c0618920825b 0x154c0dc41ed92aa 0x125c1c986b7001e) (w 0x138c06486a3025a 0x64c5198ce2825b 0x32fc27d87128373 0x208448a80d50427)) (q (w 0x225c43d88b11082 0x228c1098936847f 0x6e445e884d110e 0x83c0f6823f1466) (w 0xcc41c081c9154e 0x110c1d683030666 0x1240288405072e 0x334c297802501f2)))))) (q (q (q (q (q (w 0x138c0c9818d08fa 0x186456a41b987c6 0x17940f6c66f0393 0x138c29783e30372) (w 0x2c096c12d082e 0x1c09241b98022 0x8fe18d865a8427 0x5e0998017025d)) (q (w 0x1c3c121c529096d 0x9763148ca284a3 0x1342076c0ed1395 0x134213dc61d0c52) (w 0x1e0a141c3910726 0x64458428b8d12 0xc46542b99166 0x2ee2a880ba85b3))) (q (q (w 0x349a16dc2b10cfd 0x1e443528747018e 0xbb62b686eb0e0a 0x2ecc3c985f31455) (w 0x1d143cb8aef040a 0x1c1438589f10dde 0x6a406a831b057e 0x24f217fc3cf00e2)) (q (w 0xcb4058818d160a 0xbfc44b82ab0c16 0x248448a86311042 0x247c2d3891703ea) (w 0x1560c984c100aa 0xbfe248853f12b1 0xe6c34e85f50826 0x21a40638a1915de)))) (q (q (q (w 0x1bac4af896513e2 0x1ba180c56d0dda 0x25943a3806f9432 0x1e6c3c88d270d5a) (w 0x15b452487930742 0x7440eb81a9079e 0x1ba184c0710f3a 0x257c50d82ed018e)) (q (w 0x2bbc3cf87a513e2 0xc242eb860d0be6 0x9dc14087fd090e 0x74418086a5040a) (w 0x237c0d4879d03ae 0x1be2b680711232 0x4d407c80cb0aed 0x19e457741d78266))) (q (q (w 0x75c35e89f100ea 0x210403788970556 0xf3c02a88c90582 0x18c403885a7122e) (w 0x21ea02ac921122a 0x280202ac0550b7e 0x1844668406f8c1e 0x1444c407581be)) (q (w 0xbb6344877883af 0xc0622a83cb07ed 0x1d2184c5eb0b19 0xf642c8407581ba) (w 0x59c22143338b26 0xcfe29680ec867b 0x13421b8c9ed0af9 0x1a6a1c9c62f09ca))))) (q (q (q (q (w 0x12ea1cdc0d101b6 0x1c468e43ad89c2 0xf6626e84b6877b 0x12da1f0c52d096d) (w 0x154c66443f789da 0x11062a78cc88843 0x12ea221c00512a5 0x11a222acca31512)) (q (w 0x17414c44578636 0x16fc4aa429980ce 0x11a6029891088cb 0x230437380531329) (w 0x2a9c4de8ab5125e 0x14c37344939116 0x13ac24944db936a 0x1196490895508ca))) (q (q (w 0xeb2249c0350cb1 0x47c3c143ad892e 0x14497411f8232 0xd2c158822689db) (w 0x26cc0818d128563 0x124092434b81aa 0x101408f80b90c6e 0x2d7438f84d9028e)) (q (w 0x125c4d5851f0d46 0x90c5ae44df89be 0x125c2a9854f0e1e 0x15bc01884de8487) (w 0xec649087230762 0x2364470852b136d 0x6f42d6888a89bf 0x11941d889110196)))) (q (q (q (w 0x149614e87d889e7 0x255c67b831b1182 0x14b4295882f01e2 0x12c445380cb0486) (w 0x3423c814e8963 0x64c298c0f1012e 0x12c426e82430ad2 0x14c226fc03109be)) (q (w 0x1374121856902ce 0x13cc01884df0962 0x90e1d884651242 0x119e231846709a5) (w 0x90c490849708a9 0x1c45fb42438762 0x115608d8b5e8763 0x90e49084dd0485))) (q (q (w 0x12c601a80310975 0x1f6a018c0311515 0x328a26fc63307ca 0x137407c8497115a) (w 0x52441d878289e7 0x147c25c80ed0172 0x47c26e84970a9e 0x3004394814681db)) (q (w 0x13cc0768b5d115a 0x71c0e2821f048a 0x12c426e80f9092e 0xc2076c49709ba) (w 0x154c665403189ba 0x147c0738b5d0f06 0x71c25b84bb0a52 0xc626e84970062)))))))) (q (q (q (q (q (q (q (w 0x2444460807117e5 0x13541f189450c6e 0x244208fc4d3185a 0x1aec4d581498b5a) (w 0x1e0c08f85530a9e 0x125c0d080cb01ce 0xe5c26e888b1276 0x3b40188035038e)) (q (w 0x47e490824308ca 0x300428f84d90d75 0xd408f84b91946 0x119407684dd0062) (w 0xc61218921092e 0x3002076c56d1961 0x3b44a2411f806a 0x16bc49d81a101db))) (q (q (w 0x13741cb8497023e 0xd2c5bb88c0823f 0x39405e88a7105e 0x135c1f487831782) (w 0xd424b81a10c66 0x3b4428811f0966 0xc41cb893b0342 0x2f649084650486)) (q (w 0x30b2076c0ed1275 0x68405e80ed0aaa 0x47c2598035072e 0x248423282430062) (w 0x3e4456811e817b 0x90c2328921017a 0x170401840bd8062 0x1b45b1820a8063)))) (q (q (q (w 0x1a2c46c8195101a 0x2f40188911092e 0x255a018c92108ca 0x248405e8031184a) (w 0x2f647088d88063 0xc649084dd0061 0x47e4df81e70f05 0x1f1414c85c11221)) (q (w 0x25142b6863d172e 0x6dc49d80b10692 0xb3447e81f5037a 0x3345b941c781f2) (w 0x17645cb8ce300e2 0x251407687931142 0x2fd441780f90342 0x1f1c4af81c71116))) (q (q (w 0x255c31e87c513e2 0xc44978921000a 0x23c210fc93b08ca 0xaac2e180e30c1e) (w 0x2ebc0658c588487 0x87c12188511572 0xc449781c70556 0x13a43a8421f88ca)) (q (w 0x186c2748cc28487 0x90c3c1805105be 0x330406580711222 0x2c40718851175e) (w 0x1b1c10f81bf0382 0x222c155863d0f9e 0x1194018892f038e 0xc6c15f40519242))))) (q (q (q (q (w 0x1ab412a80e381aa 0x68400289570f9e 0x71e49788a70c7a 0x146232803100a2) (w 0x214403581891019 0x203210fcbaf0416 0x8040358243832a 0x2dd41be82dd0396)) (q (w 0x1f3c378821f0196 0x24bc0d0888b0c7a 0x183c08f421f838e 0x6ec05889e905ba) (w 0x1440e3821f036e 0x14601884651242 0xb4414d81f90589 0x42c31e87cf0e32))) (q (q (w 0x27041a282f310a2 0x2304018892f08ca 0x17ea08fc1b700a2 0xfd457684cb08b6) (w 0x15b45c5843316e6 0x16ac3d8894501da 0x5c066893f0d26 0x68447e8ce3172e)) (q (w 0x1c64129893b0216 0x27c44b287cf0d8e 0xc4497863d0f8a 0x183c197882f08ca) (w 0x14446081bd023e 0x6341a5885081db 0x229c0d08193105e 0x3b602888c101da)))) (q (q (q (w 0x2e040328cdf0bf5 0x2fec0fe82011106 0x42c01f81d507aa 0x24ec2d489451142) (w 0x222c0d088fd0b66 0x27c43e786f10e32 0xfe497863d0f8a 0x244408fc071172d)) (q (w 0x24bc445810b007e 0xc402888c101da 0x24bc00280bd08ca 0x19fa018c4650062) (w 0x18441b8403f91f6 0x257c2b384ab0606 0xe5c5c240519342 0x27d2076c4ab0952))) (q (q (w 0x39c25c41bd8a9e 0x10d41b741c78936 0x12b405b805b00e2 0x4bc088813502be) (w 0x35c36286a90ed2 0x2de4de88be80b7 0x44635183df0015 0x223a0fcc687114d)) (q (w 0x109444a41fd8d0e 0x87e2d385bd113a 0x1bac269896b1855 0x27ac1734245878e) (w 0x164c2c881cb078e 0xa6608884d684ab 0x3002179c00701e1 0x32f42ca4349812e)))))) (q (q (q (q (q (w 0x2a9c062436f8ada 0x225a062c8a50946 0x31645280c507b6 0x297a1b8c35b168d) (w 0x145c10f43d592e6 0x64c55a8815112e 0x2254029888d0c62 0x16c42de886f1136)) (q (w 0x226444e80c50b7e 0x75c203421f954e 0x10d61e983fa87eb 0x64c3f98a330931) (w 0xa8c1f64465832a 0xb6e16d838287db 0x29dc08381d302b1 0x169c10f41598c2a))) (q (q (w 0x1924353421f9146 0x17434a4499850e 0xf2c25344b180ce 0x87c0fe44b387a6) (w 0x1342279c0c503fb 0x14c631784e1092e 0x3220dac1b51145 0x164229bc1d709c6)) (q (w 0x1844268853f878e 0x13dc41a454d8912 0x225c2a8c18d1466 0x75c012888d19a6) (w 0x64c32b80c51146 0x195c06288a3022a 0x21bc23281148aaf 0x320429588970b82)))) (q (q (q (w 0x138c29b85570dbe 0x195c06288a303ae 0xfa465941d7914e 0xacc08d82e287d3) (w 0x1a140fe44658c6e 0x101a0ebc1d7114a 0x18ec27941fd9642 0x109c05c8390880f)) (q (w 0x1612213c5311372 0x125c0fe42338466 0x4520fec4071146 0x228c065834104c6) (w 0x225469081fd080e 0x45620388a303ae 0x14220ebc00d05e5 0x4520fec4b70836))) (q (q (w 0x109c60c411589ba 0x98e24b84e1191a 0x14d2179c45108a5 0x90610782f70482) (w 0x1a5217bc0d51045 0x24ba1a0c0fb0202 0x1a1449044078d0a 0x101e203892c8837)) (q (w 0x2892213c6850f05 0xee41844453893a 0xb220e0c1c10016 0x28320dfc1bf0672) (w 0x2c0a184c0b10c1e 0x6449543b98246 0x14a411a44f3923a 0x35409a45098a3e))))) (q (q (q (q (w 0xe6c2478cd08a63 0x19c36d86e10d1e 0x1234255439b80ba 0x1cec39f86f50b2e) (w 0x147c29487d28a6b 0x155e11d840a8a6f 0x2b22adc32d1121 0x13a44d540ad8a52)) (q (w 0x110624e84408adf 0x2f421f0c4eb07c1 0xd9c184449d8c6e 0x2ce14e80b28613) (w 0x1a22c0c5f50f91 0x60408640698502 0x60631b8254821b 0x2f2028c0dd00a1))) (q (q (w 0x1a1445f40bd86d2 0x160e058864484ab 0x11aa2c2c6851289 0x6448a459988f2) (w 0x41c2cb45a19246 0x3f22d7c1350266 0x19c02e869d0b2e 0x2c416f405d8b5e)) (q (w 0x235416c88c881fb 0x16be18d898485b3 0x19603280db0261 0x24922e6cb8f1281) (w 0xcf439045eb800a 0x30941318c190aa6 0x17ac27280c90a66 0x15a403c839284c7)))) (q (q (q (w 0xcf6390855310be 0x22045ed81a90609 0x211c4a283510b7e 0x644401818701ba) (w 0x227419a88cf0606 0x98e13189170676 0xcf2182c55311d1 0x19dc31085e509ca)) (q (w 0x1394064826310ba 0xfaa131c5eb0a66 0x15a428084d108fa 0xcf63108619082a) (w 0x64c46782630b99 0x11f6002888884c7 0x10d2280c5a71285 0xc043a7830f0962))) (q (q (w 0x334221ac48d091e 0x16fc44445cd8916 0x17b62de890e8bd7 0x24b21eec53507b9) (w 0x14d62f58053154e 0x275439880d90165 0x1c543d186ef0e26 0x14d42f640b385a6)) (q (w 0x170c4a145358a02 0x193c07c812715f6 0x240038b91064e 0x3164162882d0342) (w 0x18c406580d71426 0x24e406282ab125a 0x1d1408b8500824f 0x2cbc09385cd0ece))))))) (q (q (q (q (q (q (w 0x17ac48781f51272 0x13ac48f84e5125a 0x2aea093c535117e 0x7c42bb836d066e) (w 0xb943b682e3109e 0x167c15580f9020a 0x202c04e884e866f 0x9dc14081cb1982)) (q (w 0x81410088d70daa 0x20b40d08b91064e 0x32c06b8a13058a 0x259435e86eb0262) (w 0x167c4a183371736 0x7d406282ab024e 0x1c429a88bf0c62 0x24b424585eb121e))) (q (q (w 0x276275891f09ca 0x122c5cd89750779 0x122c52c8116824f 0x2cbc0d48866822f) (w 0x27406e85b11272 0x13ac496891f0916 0x27648785eb09ca 0x37c3b5861314dd)) (q (w 0x37403ac1a900ea 0x26844af899e81bf 0x27429a80b6840b 0x14b464e409d8b7a) (w 0x1c644f88968816f 0x254a193c7cf0f8a 0x28da19bc09d0006 0x2b3452143bd964e)))) (q (q (q (w 0x123424784a68a03 0x27fa253c4ad0952 0xd6c5b045778556 0x334421684348b87) (w 0x28b43b48b5b095a 0x15b43c8879913e2 0x10dc187442d873a 0x10de1ce84ad19a2)) (q (w 0xcbc2e6c6871195 0x1d8c3dd829b0586 0x15b44938437061e 0x32f41b5432f8c86) (w 0xcba21bc5f50796 0x238c216818f186e 0x15b406f8899124e 0x15f2197c39d086e))) (q (q (w 0x28ec308845116d6 0x1d1466886a516b6 0x143c4d0895f0dde 0x27cc35f86c30a2a) (w 0x24b45f788cb026a 0x1c41ce857511c6 0x10de0fa80df1132 0xe7421b851713e5)) (q (w 0xcbc497443780e2 0x15b450788850342 0xcbe1ce8a3b07a6 0x1a411786b5010d) (w 0x144c20986f11786 0x6ac25685d10046 0x1e6c3cc842d0ed2 0x2d6c51d8451065e))))) (q (q (q (q (w 0x24940a98071073a 0x13c447189270b4e 0x1c452b83f10946 0x1a60c988ca8047) (w 0x17dc49640238046 0x37c44c85750046 0x10dc411402383ea 0x221418740238046)) (q (w 0x18440ac8451010f 0x1d146688b5b1476 0x1b0c28a89a112be 0xe7409a89f30d7e) (w 0x18443fc415980e2 0x1512117c4ad19a2 0x24ba187c8cb01ae 0x1b1c5db432f8d0e))) (q (q (w 0xea61d48822885b 0x24b421680cb01ae 0x37c44c81f5065e 0xea444c432f8aea) (w 0x7d406580dd01ae 0x11c415343a98aea 0x2d6c51d848d08a2 0x1b0c4d0874519a2)) (q (w 0xe7409a89f30d7e 0xea449388e300e2 0x1ffa0a9c92d02a6 0x3d20a9c1530322) (w 0x22640fa80710306 0x24b41d4802301be 0x18f44de892a81eb 0xcbc0ac87cf1166)))) (q (q (q (w 0x54c41180f51196 0x249c49683a90046 0x1dac3cd822e8047 0x3d6011839d065e) (w 0xe7425685170a89 0x3d607a88cb0046 0x21e3088c37010d 0x3d60388a2f01e9)) (q (w 0x21c34a840f1461 0x2d6c51d84510086 0xcbc3a4876b0f36 0x238c06880db061e) (w 0x21e011839d124e 0x15b41e98c3712b5 0x36e2cb8c3481a3 0x30dc28986111461))) (q (q (w 0x11d41408c1c82a7 0x1140a986f50eba 0x174422880d101b6 0x1dac3cd8b5b1476) (w 0xc3c043832f0e92 0x238c038802301ea 0x15ca011c39d124e 0xff2043c24f0896)) (q (w 0x1ecc37a84b10856 0x12fa068c5fb0f62 0x1b5469140f5876e 0x223c0fc80c482a7) (w 0x512062c63b043e 0x184411041458522 0x4d466880670736 0x60e06281b482b3)))))) (q (q (q (q (q (w 0x31445180250151 0x228a054c183111e 0x15420c1c0c5063e 0x31445181830326) (w 0x45444b80a9111a 0x228c45383f5114e 0x1b45cb40a9818a 0x1f146948734818b)) (q (w 0x45608587cf0e32 0xa4c1988499007d 0x60e4db8a8e807f 0x2a20dac81b0ce1) (w 0x170443e41f98c1e 0x3145cb890300d6 0x210c08181950ffe 0x87e01288b3031a))) (q (q (w 0x69413f80810479 0x8be4af85db1a3e 0x63a11ec21f080d 0x1412127c63d1712) (w 0xcc4054427f847a 0x8e01189128523 0x183c03789bf1791 0x2b340478274854f)) (q (w 0x1b644e0829302ee 0x31ac3bb85f30cf6 0x2c3c4278ab311e6 0x255c05882dd01f2) (w 0x130415582290ab6 0x15b42e0890f079e 0x144a185b51272 0x1a0424880d0811f)))) (q (q (q (w 0x132c2648a1908b6 0x2d144b28a9b145a 0x18f40ec87c50f9a 0x23c45f810b0076) (w 0x250c2e0890f079e 0xee00288f91296 0x14260818d1565 0xaac2ad8582811f)) (q (w 0x42c456806e81a3 0x1be00280d1117e 0xa5c022801703bd 0x7d447c84cb0e6a) (w 0x23c4b2810b0b1e 0x1f14363806f04a6 0x34445f863d0f9e 0x4544ab4017800a))) (q (q (w 0x72c4a1863d1106 0x5c01d80050216 0x78c0f382a680df 0x5c01d806f117e) (w 0x1c0c2024017800a 0xdd45d7898c8077 0x22fc3078b750196 0x2dcc2488b9a80df)) (q (w 0x283c34e84330826 0x1bc44af896505d2 0x16043e787c70f8a 0x24e42b68b8b0c7a) (w 0x10e2047c8f91296 0x23c2ba8b9700e2 0x33406982c70342 0x255c07c8ce30196))))) (q (q (q (q (w 0x20b415584a305ba 0x23a068c8bf17ea 0x1c409489570862 0x18f43e786f10402) (w 0x33406982c70342 0x2fd441684a30196 0x2c344a180d10396 0x222445f83670556)) (q (w 0x13a4429408f80de 0x72c54b8200822b 0x1ac0c4880a8253 0x4a644481a10252) (w 0xb1a0efc0e71791 0xaac0f581df0252 0x4a45d7884e8253 0x2c344a180d1011e))) (q (q (w 0xaac444806f06ce 0x2744a9406f917e 0x2af2037c06f011f 0x2dfc0ef82c7006a) (w 0x34649682ab0246 0xebc0ef84dd03fd 0x125c31b80d105c6 0x22fc155806f125a)) (q (w 0xfec2a98c3a80df 0x12ec28f83970016 0x1c426e825d0972 0x18a430e8771121e) (w 0x2b341e385a281a3 0xe5c5da890f1476 0x158c0ef84bb1306 0x213a094c51f0016)))) (q (q (q (w 0x336c660880b0312 0x3234274890f00e2 0xedc25e41298252 0x250c0ef81290a52) (w 0x42c16981cb03aa 0x1c6414d80d1125a 0x1f3451687cf0d8e 0x18a4157877b0c7a)) (q (w 0x3460ef861d0c4e 0xf1c01d811f121d 0x18f43e28965190a 0x13f4257892d0216) (w 0x12ea01dc489092e 0xa401a803b0ac6 0xa60ef80d1058e 0x15c201dc7ef0761))) (q (q (w 0xb14191863309fe 0x24b40858b96823f 0xec4a1811f0253 0x126c08a890f00e2) (w 0x684014877b18b2 0x222403780d1058e 0x162c25e402983be 0xb1c0d7877b0936)) (q (w 0x77c444806f01a2 0x2ec409441158052 0xb1c08a8c59006a 0x77c444806f01a2) (w 0x218448741158052 0x1bc068811500e2 0xa601481df1112 0x3462208421001d))))))))) (q (q (q (q (q (q (q (q (w 0x338c06585b318b1 0x1c283884f0206 0x40c4c641158c3a 0x68416380cb19c6) (w 0x250c08a890f0076 0x22241ba861d0c66 0x13da01dc02900de 0x1554651884f0196)) (q (w 0x137401d8cc901a2 0xa624b802900de 0x1ac01dc1951015 0x18f43e786c70266) (w 0xa4496810b1112 0xd4c17a402980de 0x254a08ac64b0546 0x1be03780290a6a))) (q (q (w 0xfb207ac52901e9 0x32343bc411f854a 0xcdc48f4129838e 0x7540594189925a) (w 0x16bc38385308167 0x8a606e8ac8835f 0x24920f9c26903e5 0x8c44b642538b4e)) (q (w 0x16fc43c81d517a6 0x169c48389bd115e 0x20fc28b8b068463 0x64c0c6881f1496) (w 0x13ac4808019066e 0x8c62de89110462 0x8c42de8aa71205 0x2ce14e80b28463)))) (q (q (q (w 0xac2134cbb51515 0x18dc5e382dd077a 0xbe469142978162 0x5a214dcb270686) (w 0x15c5cb416985b6 0x153c266800b02b6 0xa5c07c84e30aa6 0x15ca0adc0250326)) (q (w 0xaac14d42978892 0xe0430685a902a6 0x14ea0a9c485004a 0xa6e2a9885f0716) (w 0x18142f88415083e 0xf7c2a9846a854b 0x100c4568036854f 0x6f455f80f90802))) (q (q (w 0x21c12482a70016 0x28c152860d0bd2 0x6541bf80b106ce 0x63431b800702d2) (w 0x12142d480250326 0x1832051c4e30b82 0xd9c1bd824d054a 0x18dc24280250162)) (q (w 0x54c10e82a48563 0x18dc24280250c1a 0xa5c0ad8c9e82a7 0x54a0adc025049a) (w 0x54e0c982b10702 0x5a40a985b302b5 0x54e2e085a90c6e 0x54c15885b30145))))) (q (q (q (q (w 0x17ba051c5a90326 0x20bc445893b01aa 0x107c1ef829a82a7 0xc20d415b882a) (w 0x940b4c18904fe 0x1572152c0a30537 0xa94056c0ad031a 0xa9605184150832)) (q (w 0x147c68285a907dd 0x13a400384850016 0xb6e1bf8c748563 0x54c171c685109d) (w 0x18f467187c7020a 0x32c07780a9080e 0x21c2b98249006e 0x18342d984030bae))) (q (q (w 0x118c0c68ab905b6 0x9405b8007090a 0xecc15885a90b82 0xb8c428403789d2) (w 0x18f43e786c71982 0x634012827f00ae 0x13a41d98037080a 0x3746864037890a)) (q (w 0xa9401b829a80af 0xc41040378146 0x309c38040879046 0x4bc372820a8147) (w 0x2de31e87cf0d8e 0x204a0a9c2ab18b1 0x1df43f5810500b2 0x32c0a980a901aa)))) (q (q (q (w 0x18f43e786c7016e 0xb7205bc5c10b66 0x2da025c04b0092 0x9fc0ca818d0326) (w 0x109c3bd40b7806e 0x2b040de811082a7 0xa9631b84e30236 0x48c22084d9001d)) (q (w 0x54a158c63709c6 0x2dc1588025054a 0x48c4d240b7806e 0x54e2718be90c52) (w 0x19fc0bec5e902f9 0xac61b180b106ce 0x54e20a848502a6 0x46c17084150561))) (q (q (w 0x163c0a984170566 0x250a0a9c637090a 0x54c01285a90b0a 0x54c056829a82a7) (w 0xdc05b84150832 0x243c3428910806f 0x2de01b8025015b 0x2a20a9cbf50151)) (q (w 0xcc40c1429b8cca 0x5c01442b189ea 0x87a00bc92d0312 0x9c20e4029800a) (w 0xb6e0028922843f 0x25c2171c4e50191 0x15448042f580e2 0x1e9c52084aa80ab)))))) (q (q (q (q (q (w 0xbe645a8a410d3e 0x27cc35f850b0299 0x64411414d826a 0x37c463430f9042) (w 0x128218fc8cd1192 0x2c32191c1a913aa 0x1a1c04e432f86ce 0x15602a89128663)) (q (w 0xb52126c24d0ae5 0xb3400082d1023e 0x9a613480a8823f 0x24e2162c2c50151) (w 0x2da425442d185b6 0x30ca16ac50b0a46 0x124c56942db8216 0x4ca1a1cb5701de))) (q (q (w 0x248a1b1ca3114c6 0xd9e48180238046 0x231a17dc2fb0265 0x3745d4437b8462) (w 0x3542c485ae86ff 0xea62958b308737 0x8d21d7c62f157d 0x29744b043b38a9e)) (q (w 0xf3c2a48113032a 0x2744438821910fa 0x8c42d3888118ee 0x2a9c43e41139116) (w 0x7dc0c98813088a 0x44c43d888b06ea 0x86638784b68227 0xef63178497028d)))) (q (q (q (w 0x4c21f6c8f10151 0x31206cc06701b2 0x1a1423e43ef8206 0x44c443888b10fa) (w 0x221c22c8ce287eb 0x6c411643fd8226 0x40c1fe887b1116 0x44c443803710e2)) (q (w 0x10060c9818d1066 0x142420083b31661 0x64c08183fd10f6 0x44c443803710e2) (w 0xece1fa818d1066 0xff443d852b0459 0x217c08988871116 0xecc0c984d901f2))) (q (q (w 0x267411f422d87ea 0x2c7c529423f9942 0x1f3c35686130c22 0xece06e87c71342) (w 0x21ea19fc33f0151 0x1e841b543f593a2 0x51430685f30d06 0x194c226816b032e)) (q (w 0x19bc33b83c30c82 0x1794240800706a2 0xf1c1f588330a5e 0x135c4d482350a7a) (w 0x44c439846109aa 0x220431784e505c6 0xf0e2d8887f0b4e 0xd040af86b30815))))) (q (q (q (q (w 0x19c4419850b0606 0x175c11b818b0cde 0x4d40c787f100ce 0x1b443cb82bd025e) (w 0x33443b587670d8e 0x21d4409845913ca 0xe742d388810ada 0xff6244862110f2)) (q (w 0x1fc418180dd1755 0x27ec0c8885d0152 0x21e42d8887f073a 0x16c443f862107fa) (w 0x18343ef8bfe87fb 0x65c09781450d7a 0x21cc419835108b2 0x336c2b386be8803))) (q (q (w 0x64460d87f10152 0xc0c29e85550802 0x19dc2b486410ca6 0x44c2f284810cde) (w 0x21e42d8887f073a 0x128c1fe83c301f2 0xc1411a440189ca 0x8d617184e50802)) (q (w 0x142c2998459191d 0xff41e180f9046a 0x222c2d8887f073a 0x16f41fa84a310f2) (w 0x2224343888a846b 0x44c439823505c7 0x21f400282e2846b 0x44e11a811310e6)))) (q (q (q (w 0x221a11ac48113ed 0x1fc2171c113175a 0x21e40ca81f707de 0x2224012822d10e2) (w 0xb8c439888b0d0a 0x882089c113110e 0xabc05441f78dba 0x6de0db80a88443)) (q (w 0x2a2116c2c30151 0xb9405442af858e 0xb1e19680a88587 0x3c2164c2c90151) (w 0x39c05440f1856e 0x3be07780a881cf 0x2a20ddc1bb0151 0xab405442ab8556))) (q (q (w 0xb8e19480a8855b 0x2a20e1c2b70385 0xce405442e58676 0xcb652180a88653) (w 0x2a219ccaf50151 0x1934054433b94a2 0xfd656d80a88787 0x2a21fec76d0151)) (q (w 0x231405444019676 0x101e5e380a88807 0x2a2205cb930151 0x3dc054440f9836) (w 0x106642980a881ef 0x2a220dc9830151 0x2dec0544421974e 0x10b65dd80a88857))))))) (q (q (q (q (q (q (w 0x2a2218c9fb0151 0x31ec05444339386 0x10e658e80a8886f 0x2a2224c4e70151) (w 0x21b4054444b8a4e 0x116e5e080a888b3 0x3402230c2b719f5 0xbbc0544463856e)) (q (w 0x11c635880a885df 0xbc223ac5470151 0x2ab405442f1856e 0x124e39b80a888fb) (w 0x66a039c0730151 0xadc075419b856e 0x88e11180a881d7 0x25a103c2070151))) (q (q (w 0x71c0544097856e 0x126662c80a8838f 0x2a21a4c2b70691 0x193c05443098612) (w 0x7060e080a88937 0x75a0dfc1bf0151 0x15dc05441d7856e 0x12ae28080a88943)) (q (w 0x2a2094c1290151 0x77c0544017802e 0xfe01f80a883bf 0x2a2158c2b10151) (w 0x1bc05441838306 0xade15b82f880df 0x24aa054c3430151 0x99448e42f984fe)))) (q (q (q (w 0xd0e0d182be84cb 0xa7416983591175 0x69c0d18a1706a6 0x7d42d88ce68347) (w 0x1cc42d88922834f 0x2f64421818505ee 0x8c41d886eb12d6 0x169c49281d5053a)) (q (w 0x278c4e641a7834e 0x19cc2eb850b031e 0x25bc42143538ce2 0x68c1d84359831a) (w 0x1c14385896b0dde 0x249c0ea81a70347 0x12be2d3892511c6 0x8c425785bf10f9))) (q (q (w 0xd6449744bb936a 0x11ca1accab51226 0x210a239c00f0016 0x249225ec8410032) (w 0x862264c2650032 0x243210cc4dd092e 0x154c29b44cb976e 0x13c606685d489cf)) (q (w 0xeac1fb873911a9 0x13d624b8cd311ae 0x255227ec4970add 0x323447b44ff98ee) (w 0x138c24b8be9006e 0x13f4152403798ee 0x17744aa4037806e 0x13d41fb88e10a03))))) (q (q (q (q (w 0x125c1528cd30756 0x334c46e4505806e 0x13d4345803709ea 0x13d41fb8501006e) (w 0xdc24b8cd30756 0x2c2a78998806f 0x125c31b814709c6 0x3043bd4037806e)) (q (w 0x16f447b86850183 0x125c5f480370f06 0x22fa01bc50509c6 0x7f400843ab9602) (w 0x25c07884d909a6 0x125c2718619191a 0x6f414c41fd89fa 0xa6627180d1024a))) (q (q (w 0x138c26c8aff001d 0x133c59843e387c6 0x12dc1c783e387c6 0x125c2718299191a) (w 0x27d21fbc4fd006e 0x1364008854f03fa 0x138c00681c70172 0x155459841fd89fa)) (q (w 0xf8a0fec1fd07ee 0x64c17643e389fa 0x18bc1f188f70f06 0x7f407284e3193a) (w 0xf8c0c3829887c7 0xdc24b81fd01ca 0x125c27184b909fa 0x3962e08112806f)))) (q (q (q (w 0xd6c11f41fd8166 0x21144128939047f 0x7f61d581fd1276 0x2554426823f12a5) (w 0x7f60fe88bd1056 0x4640fe85c10831 0x14b415283bd01f2 0x136405c872309c6)) (q (w 0x14ac294851f0022 0x1a1c4a14119806e 0x250c2c2894083fb 0xef42958119047f) (w 0x147c00884e309be 0x46624b80370a52 0x12d42028c95043d 0xa963428938843f))) (q (q (w 0x16f401b852b047d 0x8fe24b84e309be 0x2224059806f06d1 0x1be12a82a50d0a) (w 0x24ec44580b30931 0xd6c1ea42559182 0x22f449b884d110e 0x87c2e0825500de)) (q (w 0xdc2958125000e 0x16cc2de84850232 0xf7c2a984d901f2 0x51c31b861d09c6) (w 0x1072037c23f092e 0xf7c24b821f1302 0x138c0378507043f 0x154c2428119006e)))))) (q (q (q (q (q (w 0x1664027821e80df 0x46401b806f0be6 0x138c2a984d9090a 0x28c29b406f87be) (w 0x147c29485bd00de 0x44201bc0370a56 0x2d3a037c5210a5e 0x28e4f882cf0c26)) (q (w 0x187431482210531 0xbf466c8c248233 0xcda10fc03718f2 0x2c841b4423f8032) (w 0x332454182830172 0x235431984dd092e 0xbf41b442558b4e 0x23642d388d504aa))) (q (q (w 0x20640c887f684ab 0x23544638c91018a 0x309412f42998b4e 0x28b41fd839704bf) (w 0x21cc038863d0f9a 0x235446c8037118e 0x3e426b83c70b4e 0xa96319849709ba)) (q (w 0x23642d3825f11a9 0x66c63c88d684bf 0xb9c55b81910d0a 0xe4403682b30fee) (w 0xe5c1db8c3d07f6 0x18f43e68a2d04be 0xf1c15281e90b4a 0x40c26b83e91152)))) (q (q (q (w 0xdc463863301f2 0x153c5ac85551072 0x236424b84dd09be 0xa6212fc5a711aa) (w 0xdc31e87cf0d8e 0x97e12f85a711aa 0x4a41f489bb0971 0x153c5ac852904be)) (q (w 0x235424b84dd09be 0x4c2094c2550b4e 0x19dc08081e501ae 0x11441ee835f0bca) (w 0x2d6c3428c4d11ae 0x167c466831f144e 0x230c2d488c700e2 0x10a42c784c111a2))) (q (q (w 0x20e42a78b5910e6 0x26843e786c70aaa 0x18f43e68a2d0f8e 0x232446c85ab0aa6) (w 0x9562d388d50252 0xa9a12fc61d055d 0x121464f82d502fe 0x220c16985f30c2a)) (q (w 0x20e42aa84d301f2 0x138c0ea88d90d22 0x1f1c4d087cf0e32 0xa6601b88c90c7a) (w 0x20e416a8555193d 0xc9c5a781030c22 0x27c414c83c707be 0x18f43e387c51342))))) (q (q (q (q (w 0xa660ea80371192 0xe9a043c0871055 0x24aa152c9d51342 0x21f425782cf847a) (w 0x8c417c42d39166 0x2ad401142d385a6 0xbe443e82310b62 0x1d9416d88b285ab)) (q (w 0xc7e002827e85b7 0x67a193c0051255 0x1140b6419f83a2 0x5b606e82bc808b) (w 0x1ab406e822b00ad 0x11041f5422b8f9e 0xaf631784e5075e 0x384656861501d9))) (q (q (w 0x15a419e807881c3 0x104a03cc62109a2 0xaf2076c5430a96 0x1b7215ec5a7083e) (w 0x840d9848d0732 0x37402b84a9095a 0x8ca010c7c71342 0x114462640578472)) (q (w 0xb9433b41b387fe 0x56606b81588467 0x4ba11cc52f13ad 0x1f3c3638193027e) (w 0x214449081030c7a 0x6342de803712aa 0x6411e433789da 0x18842af84d0867b)))) (q (q (q (w 0xd7e33886770c32 0x6e627180c90371 0x3420285c100f5 0xf7c0ca812d078a) (w 0xdc27181b908ee 0x84e004821286d3 0x16ec03d85870809 0x84c0968369001a)) (q (w 0x11dc26c8195031a 0xb342f281b907be 0x26745b0400d89c6 0x24744c9896306b6) (w 0x19ac0da407b853a 0xf7c23b885f06be 0x1ea096c00d09c6 0xa4431f8cff0a4a))) (q (q (w 0x14bc33b898b0606 0x344a6812d0372 0xcdc1ba803709c6 0x13ca03dc029001b) (w 0xfc4006807b0462 0x4b625d835880f7 0x186431f800d064d 0x1ec274852b0866)) (q (w 0xb4a03dc00d0052 0x3419b82cd000a 0x1efa006c5c100f6 0x63416682db0606) (w 0x14ac2a989b700f7 0x6d6065852b11d2 0x188424b807b0ce5 0x3406581b502c2)))))))) (q (q (q (q (q (q (w 0xbda03dc52b082a 0xb6c18187bf000a 0x12e431084970ce6 0xb340c9818d00f6) (w 0x1374014407b8a56 0x13ac26e832700f6 0x2a9c49b402980f6 0x27144b7895480f7)) (q (w 0x6e601481b5923a 0x4b600c8aa70259 0xc3c01488ed1241 0x4b455381931226) (w 0x4b40a181b90052 0x50a096c0290372 0x32fc49041b98052 0x1f3c38c81b905a7))) (q (q (w 0x6e6014812d0c7a 0x6540c684c50fd9 0x13dc0dc80dd025a 0x4b609681b901ba) (w 0xa4096818d08c1 0x1c82014c00d059a 0xb52096c7d30b4e 0x3a4002892b0976)) (q (w 0x153c3e940e9800a 0x18342cd81ec8373 0x75c04b840d0bca 0x2c8419a82870fa6) (w 0x137410f802f0192 0x2d9c0da82fd092e 0x2a9c0748029001a 0x215c2e2402f81d2)))) (q (q (q (w 0x19dc24083810c1a 0x3222074c52f0bca 0x66433b830319fe 0x1f3c356852f0bca) (w 0x21020ccc02f0c7a 0x2ee64b80bb05a6 0x21141ce83b30af9 0x6d63e3895f107e)) (q (w 0xb4e48483651265 0x26dc2eb84f70369 0xc0c06e800d0cee 0x18f43e786ad12c6) (w 0x13dc23941b5805e 0xbc01481b50a42 0x66405d818d01ba 0xa431e87cf0e32))) (q (q (w 0x9b417840bb805e 0x30f4113807d0c1a 0x75c0b080e9062a 0x65419283350702) (w 0x87c59080c901d6 0x309417e849709ba 0x14ac00284f9047a 0x34017863b0176)) (q (w 0x65417d40298052 0x146c553891d19c2 0x40c0a1402f801a 0x14167402f805e) (w 0x17944db816109d6 0xa4463c800d043e 0xa429584330c42 0x137c03c402f805e))))) (q (q (q (q (w 0x1e631086190aa6 0x24dc486839d0299 0xa0c0b281c880fb 0x34400580110722) (w 0x186431080790bca 0x3416684330cee 0x1e606480290522 0x4940a740bb8abe)) (q (w 0x346007800b0022 0x3a611082910589 0x135430c8af70859 0x10f441f40eb8522) (w 0x5965a3820b0287 0x20ac48683531281 0x27041a28165126e 0x135430c8af701d6))) (q (q (w 0x137c07480cb0172 0xa45538291093e 0x654299850b005e 0x1e429780bb01a2) (w 0x2e6166800d0192 0x10741f3827b0589 0xa414880b901e6 0x344299802f0946)) (q (w 0x32403c852f0176 0x30a205cc2cd001a 0x27040dd833903e6 0xfc30685e10b8a) (w 0x84c269846707ca 0x34423c80b9000e 0xa4400682cd0176 0x14bc0648029154e)))) (q (q (q (w 0x50a01fc18d00f2 0x287203cc20b09ee 0x236c49b8103073a 0x1e4415884d121a) (w 0x32c311822d0342 0x158c249843300e6 0xa440c98195031a 0x340178029154e)) (q (w 0x29403e4073807e 0x243403882910326 0x26da03cc113154e 0xbc14880790ac6) (w 0xa4039800d007e 0x1f6525814a80f3 0x2cf201fc563007d 0x7142be84210c22))) (q (q (w 0x179458c800b073a 0x10cc32889b709f2 0xfc14886770bae 0x1f1c4af89a10052) (w 0x1e4039802f0c7a 0x17141f28ac48173 0x24003818d024a 0x10842f08249038a)) (q (w 0x2a9c00682cd0196 0x188430c82910cee 0x1cc014803f0866 0x1cc006819d0172) (w 0x65403e400980f2 0x1cc03c80090326 0x3462004c02f001a 0x24bc089835b00e2)))))) (q (q (q (q (q (w 0x249400689030b72 0x12f416682db0b4e 0x6419e84f3031a 0xfe004802f0946) (w 0x6843ff806d1439 0xd4c311822d032a 0xc3c01f85a1073a 0x24940c6819305b6)) (q (w 0xcf448184f30b4e 0xbc25180190012 0xb3400680290522 0x16fc00282f88013) (w 0xbe18f84f2801b 0x334403385150869 0x28b43b48135139a 0x1e443cc86c713e2))) (q (q (w 0x35c1ce856d0f36 0x141ed892a807f 0x169c02984c880e7 0x44c03984f30046) (w 0xb7a006c31f001a 0x11f408940738482 0x240c1ed802280f3 0x16fc08985b10b7a)) (q (w 0x1c454b83b080fb 0x2ee14981128173 0x44a068c0b1080d 0x94409640e98b7e) (w 0x6a43dc8d1081d7 0xf0c0f1807281e7 0xaac20183ed004e 0x179c11940278376)))) (q (q (q (w 0x2fc47240738a66 0x11d417783950c56 0x11f415582c507da 0x115205fc32d036e) (w 0xfb405f81258d12 0x49205fc2ab0c6e 0xf0c1fe8637004e 0x9e18f8637017e)) (q (w 0x18340f685f30a7d 0x2d742b6852f0bca 0x5142d484d9128a 0x121427180c9032e) (w 0x2fe17182e51276 0x49622985210949 0x5240a381cf09b1 0x18dc2858533027e))) (q (q (w 0x1a244908b5d0306 0x18dc092821f0226 0x8e41558027063e 0x40c45682c4804f) (w 0x19cc31180271182 0x4961458778804f 0x23dc004828b0531 0x16a43c681130b7a)) (q (w 0x94004878a825b 0x516002877a8287 0x3060a280c10f0d 0x4b20a1c1430249) (w 0x108c06080610b82 0x4b63bd841d082e 0x1e2c3c180b705d9 0x2aa42de88f7025a))))) (q (q (w 0x4b62118417083a 0x1dea0a2c39d00a1 0x37c07441438286 0x50c3e985b10eae) (w 0x108c060875f025a 0x182096c41d082e 0x105c21180c1154e 0x1f2030c77b083a)) (q (w 0x2a8411f4143800a 0x52e23b82a6828f 0x3f20b2c5330465 0x171c2e940fd8556) (w 0x36e1c480da8307 0xccc5c9132d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,8120885333),(2,2072663),(4,16980123703),(5,119860593524869),(6,1139536064412196919),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,9298122889581065871412),(12,16979255381),(15,1035913683047981077),(16,513163423616188120063032123501390636351528),(17,8412679184485817327657),(18,16980123831),(19,626464157735024515496221769759),(20,139101173375029),(23,139104865665236),(24,11073994836),(27,14430150857),(29,138551418126352),(30,1062963875161890992),(31,883921228384465493431780130845),(32,1612345298024325127),(34,262464748901864310168371920935),(35,129659876868988179732037639),(37,104465886683271),(40,126039851738173837559758901),(41,463918595274367017),(42,75264044950195159594098772),(43,1603336997245001773),(44,153934379532305),(45,129660983916861619886694429),(46,15090697706924220629047),(47,11806208975237974171677),(48,1121476580557750396),(49,126034243265919892595023877),(50,1261054627659563013),(52,117658280968256),(55,1139532216189657287),(57,139099832033332),(58,3726625148993387438100),(60,1031427681042202664),(61,125358754955364),(62,139104932773974),(67,1117010369560412188),(71,16912449656),(75,702644564997996597),(77,4685864846376405737503),(78,16913473660),(81,1022632168001088806074351689766),(82,1116978477548609557),(84,990910679572586548),(86,138551887863880),(88,106115691372716),(89,3800484172986658922518),(91,106115153993800),(92,3800358072196287201300),(93,12953460776),(94,16913006713),(95,487326390891072342249113427545374917115956),(96,959346993972412540),(97,544982288719904821),(98,66525352607761),(99,13134536697924534214661),(100,139102919524567),(103,4685864841978359046152),(104,7932969247040047595572),(108,1261048031395102725),(109,30830781623002576042762246),(111,454910296507981865),(112,841892323337252785723164499997),(113,1387177408263913501),(114,1646632),(115,117107988783156),(116,2039848),(117,567042432419825985219522920550),(118,123315119551120690450546719),(119,117107988668468),(120,702643465285042229),(121,30527590793275403088855048),(122,972894631258914949),(123,8412688192242478899252),(126,9076667379610039926836),(134,119998505593084561550729220),(135,1261048031395160081),(136,981902929958609095),(137,1376296),(138,15385156547615750807578),(139,31133049971391631775309844),(140,64987289981191984310894644),(142,270246217769000982),(143,767554863178799545422083964932),(146,864771401797632121),(147,31133049971391630768676886),(148,1040449725718331456),(150,657599221734539317),(158,389329884951174371177438964367626783047694),(159,85770363379733),(160,3726535066004918345736),(161,16980582614),(162,126039851738173837559799861),(163,186922815889437),(164,900789202827157524),(165,1071974922707345550),(166,76471494521307306263740424),(167,549710667369995835210221011076),(168,544759510679549850211432243333),(169,959372835784204340),(170,51177427936563469212387987540404125700),(172,484618588364562009499214416030353422876701),(173,9298267016869340323996),(176,76472970778817538450620616),(177,4464566979983315640349),(178,139104059891764),(180,138552828133497),(182,1261054629807300625),(188,564567459035597412695129890952),(189,7181353014),(190,69520909401230075711832237),(192,7261637493191042687327402715832418),(193,4021840609816753848364),(196,138552828133500),(199,13134568225872584286281),(204,33551455035463848864268334),(205,7084410015748688412725),(207,419245490406791952519344049422618696253446),(209,51344007465686460214930986561232511014),(211,762646327728140965562447994921),(215,562979093835128840),(216,139102516781257),(217,99135643833551885590626312),(219,95119098552372),(220,9150589481488167305336),(221,92919806599220),(222,1108005919353659542),(223,9335083923479846879284),(224,76473007717344430653481012),(225,774711505958502453),(227,990910679572701236),(235,85771907293237),(237,125908309442644),(238,126035128804232467466305562),(239,9298118361792853803060),(240,125357278396444),(242,1139514613868953628),(247,1040435979809603719),(251,3969676941845516742880371011539385401087426564),(252,106115557081140),(254,1135033558458220609),(255,9076770979996205637767),(258,15385039467770273890324),(259,139102986289204),(260,16711139430),(261,8120336392),(262,106115086606359),(264,8523220018653901873302),(265,100066162565253),(266,732948758531360015135107252228),(268,8449599697538193727694),(269,1769972931565568044),(271,139102651064508),(273,139102986395700),(274,1333105625097642020),(275,12483674284),(276,3468402264857574285334),(277,13909408041459511631908),(278,103366039732276),(279,1032479775422553786822154231825),(280,16711688264),(282,139103120851149),(284,16980222140),(287,8322211925),(289,12953042960),(290,735403486688466248008510922790),(294,1135037413527748797),(295,4464598511229095026761),(297,136903559790678),(298,1040454123899060288),(299,93091014645392451370721300),(300,711654508736004117),(301,17614360255194815450199064448174727207),(302,972894631259168916),(303,135800693096500),(305,139103657238630),(306,116556286443604),(308,65289927318511755197464628),(317,999917878962077875),(319,14362288214),(325,657599221734514753),(328,139101174472756),(331,1135037413527888044),(332,532374972499243869811176300585),(333,1139548157161881652),(338,15384998935372755279892),(340,981897982156128310),(341,12282388532),(342,12550823988),(343,97867541938228),(344,1139531664957300788),(346,9335115476717939228741),(347,7221379687042859964890011155218485),(348,1139528367697477686),(350,136903896260808),(352,572004986129735688),(353,1107989974219931700),(354,103366039601204),(355,106115557072948),(356,846774597487591476),(357,262463238002875734110222065670),(360,125358687879268),(361,1603406825092112469),(363,888879335660382870523494055958),(364,1117010369560707136),(365,117659959279639),(366,104465886920854),(369,139100906020916),(370,139100905775156),(372,1333122117302255623),(373,10478164997471759212564),(375,9335183005420361007156),(377,13209409044479287631951),(378,2693517397877183512605),(380,16644751446),(382,139102651064453),(383,12618144960200965808201),(384,108210962383546307593183300),(386,120960776331471),(387,1477236208014245893),(388,1031430430359216180),(394,1026935627428962436),(400,188022797295635),(401,1032508491654038715962998825001),(403,139104865665144),(404,139100905906228),(405,59485103001838242485684987619474292740),(406,103366375276596),(407,1040437629077045423),(408,138555176247361),(409,886463599641378489965073776712),(413,97868145918004),(415,118211795460148),(416,1787965338030366724),(417,11363464594522804396052),(420,4624924244112600568734388795244597),(421,247727118979686429),(425,626473224678568031429828616221),(427,188022595969055),(432,49183504813245866964854251157456994308),(433,30528771529030002421186568),(435,8412679184493467844649),(437,1612349146651205702),(438,105015642783903),(439,31133566426180850846867494),(440,4685887372620879618068),(441,105015575683230),(445,136902620020800),(447,1873544179129688081),(450,80273342496835),(453,1108007568553976006),(454,14610298719827592028177),(455,108311694327940),(457,1121518367436062918),(458,15436906723),(461,4611924736697375571976),(468,139103120826569),(469,138550679904310),(470,1121514519011033236),(472,10920936402533539455012),(476,1040449723704950919),(479,954875284611965077),(480,74357645706351824906617007),(481,139100905914420),(488,66526157971464),(492,990910129817403588),(493,16980582613),(496,1121513419298078877),(502,103366039478324),(503,544975690777485329),(505,108202661326185793906581542),(506,74960337616120477553459252),(510,1107986125392363572),(512,74961333785319406343454750),(516,139103590383803),(517,1139516820878950452),(519,139101979516980),(520,15503130696),(521,15053020595190753755202),(525,7969952822025367101492),(530,31133566511758590756855849),(531,657599221734547577),(533,1139542110049198132),(535,1139547607807819828),(536,139104999415860),(537,1139548159443738676),(539,1031422181739896884),(540,139102986281012),(541,126035128835749417312296977),(543,7969961830873688367239),(544,1108005919353659527),(545,136347764326487),(546,572004987136368669),(548,139103590129716),(549,139102919041076),(553,9335160511064878801074),(555,4612068869479248314397),(556,139102516387892),(557,959376132037197876),(558,130568047225458517709733902),(561,864795044049289269),(562,118209782268051),(564,7379265139667557081129),(568,1139500876215517236),(575,7969916788280344584325),(586,1139541012484046974),(589,9076662876008936013876),(590,7932955736241568268447),(592,968374536339898420),(595,841831266642862133021270769670),(597,7121267466852214210612),(600,1787969188669833225),(601,262474421489152474352848510994),(609,93096623194273017586163732),(613,10331293683944152965140),(617,999917878962077846),(620,118211393167510),(621,9187591007089449164841),(623,1040450275608510671),(627,9150589484787306242168),(631,136349978918928),(632,51682885214227),(633,1139547059529613432),(635,66524144721940),(637,126039851738173835412054036),(639,117110270312568),(640,138555109081153),(641,28412044404934394966654998),(654,487302628465916385529092530473523625476100),(667,1117014217918627960),(668,1117015316825890936),(678,886439425257565840973453123667),(683,1207024624592855044),(684,614083549412826601206813065336),(691,1878047778421571637),(700,136902083149888),(708,169876023050248),(716,1071978770998018190),(726,66525352763412),(727,1387177408264028189),(737,1396185707164614687),(742,963875881897402454),(743,15385039467770274086965),(750,1135043454063018049),(751,1639378441399271468),(764,1648378493358686254),(770,131407076245678),(786,1022438075987951764),(831,12953534641),(839,1751936540138848260),(840,1396185707164516383),(845,1823994134176776196),(846,1842008532686258180),(848,128450877253388956818538501),(852,3514653),(853,14646976032994075500562),(854,3547445),(858,3350797),(860,3481873),(864,3449113),(866,3514649),(867,3547417),(869,3416349),(870,38365811920806453636391324482660539411576364630033),(871,262470492037476332793191841836),(872,3547421),(873,3383583),(875,3514655),(887,3481897),(891,1783483730447679532),(892,1819512527466643500),(893,1842030525603495980),(895,360328107061837832),(900,1387141674538803220),(903,1031444175731146949),(908,3547447),(909,1878068121400131634),(921,1139532214645030940),(930,3481929),(933,9224480048822248685746),(937,80273342496875),(939,1026900988382969956),(940,900800198816596040),(941,32039854998555396720312336),(943,954843394345042004),(944,309516143387834308217084084246),(946,100066162040855),(948,3514709),(953,7674750854405274304647),(956,864771401797632064),(957,1134987379439861884),(958,12952256540),(961,80273342496894),(963,963850593599782998),(964,1062963875161702575),(965,819735405523927094),(966,1035908187637710950),(969,1603340847884836900),(970,309521885785527021147976441885),(971,3481957),(974,255046176679795866753950859272),(977,3481959),(981,269902968788186869195566759980),(986,1139531116745236680),(989,1860053722890649650),(990,76472675203008811309015060),(991,270246217768943636),(992,1139527817203187846),(993,3468379732013882720276),(1001,1117012568181407864),(1002,3394583755667622141972),(1003,3416445),(1007,3383679),(1008,13134536697925339783204),(1009,3726656680789190803464),(1032,116011228913830),(1038,59152694578462176571797440854736879652),(1061,122060556402769),(1068,139102651064468),(1071,120960709157065),(1073,66526157971478),(1076,13134545706772720951337),(1090,13134536697925339521029),(1097,1026930674659663941),(1103,386578382959305066761281567924922548912145),(1109,1117019166727536681),(1133,1117002668415320073),(1142,4685864838129934131229),(1147,1116972980930379896),(1172,139104060407869),(1192,59153161081313119090358125309091921969),(1199,3416421),(1200,423386198426435592),(1202,3383639),(1203,270245117116448776),(1205,3383607),(1206,571987391796207624),(1207,572003885611655199),(1214,1261030437128667153),(1221,139104798736604),(1222,138546787123230),(1223,360328106927636488),(1224,136350113136704),(1225,136347495432222),(1226,16711139400),(1232,3416405),(1240,79173293252617),(1243,139103590645948),(1246,16711876791),(1254,12544240884268099248157),(1258,3416373),(1260,139101979771037),(1266,30528992889958886600376340),(1267,188022327394323),(1271,1265562078530797588),(1272,3383655),(1273,414377899525832712),(1281,11437553318590417354790),(1287,1603338098971279396),(1290,1535771458297954312),(1293,3514711),(1295,2150190453584585897409895756611588),(1297,1531278304836354068),(1299,8412616123095850721344),(1302,3514697),(1306,27917451272),(1312,8412616117598292582454),(1314,136347495743560),(1316,32644723813290777401393160),(1317,900805693085909013),(1327,11437445230550092947487),(1328,279253416017051656),(1331,153934379515921),(1332,1265559329550417942),(1337,3394583760612337287176),(1344,389300641935207681905832873525591345864708),(1345,1108007568553975958),(1346,7084252354570109820981),(1349,972895731307806868),(1352,1261055727171174407),(1354,292764214899236872),(1356,1333105625097642022),(1358,819740899793092629),(1359,106115086336030),(1362,954848893044170884),(1363,2040023),(1367,2150128559605231334346751075393563),(1370,16712122581),(1371,105565935476894),(1375,1108005919353659590),(1377,9150553435095270719608),(1379,1116958684661604383),(1381,109960826789897),(1383,1116998269227999352),(1384,841868142865338988141386137620),(1387,1107986125592780823),(1388,1107994922022486151),(1390,314470321470415540720478142508),(1392,1612380483202375778),(1393,8456536136),(1394,85837127803408787481796628),(1395,136347831435329),(1396,9076694401208206639236),(1398,13208364209366475923529),(1403,139105000005820),(1404,1135023662853726292),(1413,1612349146651205670),(1421,2924825),(1428,136352394838044),(1429,1130533264211607716),(1435,9150454324015550668885),(1439,136354810757222),(1440,4612068869477637472276),(1448,13208332683067693391913),(1452,981897982156210240),(1453,12101519022650443767849),(1454,119860593524862),(1458,31133566412661804285370376),(1477,544994935452770340),(1483,8120352776),(1484,1603340847884836932),(1487,37480722217145821701881900),(1488,136350113136656),(1497,1477224663142154281),(1505,1333121018260430853),(1509,1265537886321950728),(1519,14905446628855839596585),(1521,869298094457880751),(1534,999917878961037335),(1536,68916741670855888258367620),(1544,609133602681357536392912289938),(1552,995412075881840772),(1554,139102651064516),(1559,2941209),(1563,13134644785966536564809),(1564,1396161518579933215),(1566,1067478469435760772),(1573,139105000005852),(1574,12101519022649973981192),(1578,4990042280206309504225034221305990),(1581,9076770979996407218326),(1587,37480722203628425615786021),(1588,56826646987983072070380302455825514500),(1595,16711852215),(1604,1387141674270367764),(1606,990910679573217413),(1607,414377899525849108),(1609,36875853429412795251048468),(1615,122060556394697),(1622,11363577191111095369757),(1631,1396185707164639263),(1639,1860038328989499447),(1640,12544240880419607224340),(1643,76473671809139382561579140),(1645,153936527015953),(1649,8120352788),(1657,124833028351988749761298454),(1660,139104060407987),(1663,116558701961237),(1669,1540300897388216351),(1683,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa0cec5c70f55 0x44a0dac39d0ec2 0x6dc08941c9851a 0x73e2da8112836f) (w 0x44a0f6c5ab0225 0xa1408941f3852a 0x6ee0dd81128443 0x44a0f1c1e30225)) (q (w 0x79c08941e983d2 0x44e107811283cf 0x7120f8c1f503e1 0x7d40e141c583ea) (w 0x1dec00481248387 0x23da092c06111ee 0xac2030c0610516 0x1843bc840b1842))) (q (q (w 0x3043bd81250f16 0x3062138061825a 0x4b62d8812591ee 0x23da0fac68500c1) (w 0x16f43ac420f8d16 0x8cc31e88f68467 0x2e2a119c9d50f8e 0x8c447b863d0456)) (q (w 0x8cc15f83130ef2 0x37403081a901be 0x4b609687568457 0x16a43ac422b8456) (w 0x4b4115878d01be 0x4b606088f701d2 0x1d644de80b90f15 0x16c43ab81a90b7a)))) (q (q (q (w 0xeb43c680cb01d2 0x1d7c1c785a709c2 0x7d447b40b9825a 0x31205cc7830172) (w 0x14c07440c581f2 0x31dc3c6878b03eb 0x1e1c09285a70462 0x6a417a422b8172)) (q (w 0x16c407487590eae 0x4c34588f70b7a 0x4e115877900c2 0x349c50f86471925) (w 0x1d0c3b789e7060e 0x9f41e7879d0ada 0x1d5c038832301e6 0x16f42d880e90eb2))) (q (q (w 0x169c1f0878d0912 0x2e43c38753070a 0x8ac3bc80610626 0x4c29684bf0196) (w 0x8ac3bc820f071e 0x13ac092401380c2 0x4b43af40138026 0x2b5c1b740138026)) (q (w 0x1d5c1ce81b500c3 0x1e2c15586310b62 0x1d641e7801300a6 0x4e2d3878d0b7a) (w 0x3a205cc10b0369 0x7d43ac40138026 0x4962d3878d0b7a 0x1d7c0928c770f15))))) (q (q (q (q (w 0x1e1a009c8f70026 0x4e47b8013154e 0x5c4a940c18182 0x2945724125813a) (w 0x8c4468412d9056 0x88411341f5928e 0x154c0dc41c98392 0x83e27283048373)) (q (w 0x22a113c49707b1 0xb601681c302a6 0x189401581930115 0x1642015c02d0b1a) (w 0x17cc2b5810f185e 0x1834415858d065a 0xa3c04482470496 0x2024240844d0056))) (q (q (w 0x73c02988bd079e 0x24ac4a084e9121a 0x13ac29483b5044e 0x1402015c1950bc6) (w 0xed4113892b000a 0x13ac01588d50a52 0xb6135859c8057 0x233a015c59f0055)) (q (w 0x315462d40898252 0x25e64680968117 0x2a2a059c10b0165 0x10fc00941298776) (w 0x125c045401395d2 0x1240268c5a8117 0x13618587088093 0x324c1508d270655)))) (q (q (q (w 0x12a42ed850d0cba 0x27c43cb87690f26 0xe94382870b0e1a 0x6a44f282bf0746) (w 0x54e11f848b0ada 0x4241eb8a691521 0x70e03583d08213 0x3f201ec45f0079)) (q (w 0x3f616381f903c6 0x319a115c0d709ed 0x15b40c78a0f0602 0x18340f686048467) (w 0x3c00880c0847b 0x14bc290800b8016 0x4fc06e8164801f 0x1a2448885ad0023))) (q (q (w 0x1a2449085e10483 0x592123c5b3039e 0x5640c7882f0bae 0x1b1c4d0895f00a2) (w 0x23f431e87cf0f8e 0x20ba028c689128a 0x1a24285853302c6 0x63c2eb824082b3)) (q (w 0x14431e87c712be 0x224c49d894502b2 0x1252028c6891222 0x5220acc1650896) (w 0x37c0ac8149827e 0x9a0acc6891222 0x27c428819705ca 0x11ac06f82070142)))))) (q (q (q (q (q (w 0x154c23c85fd07ca 0x1413f81ed02b2 0x9e344891106ea 0x14cc0f6813f0fa9) (w 0x224c02880270a16 0x9e344893b1222 0x3e427d89f1017d 0x18f467187c70f8a)) (q (w 0x8e42f280e50022 0x327c42f855516ba 0x9c27180c906ea 0x24ec002827f1242) (w 0x338a008c689048e 0x3c26c80f9027e 0x91c01380110a66 0x1413f86891242))) (q (q (w 0x9e30880408023 0x232400480251161 0xc0c1cb80c28083 0x14606e89b70986) (w 0x12341808057173d 0x15b42e7818f095a 0x1444668a2715a2 0x26844af89f1145a)) (q (w 0x1f1c3e287cd0d5a 0x195c06e863d0f9e 0xf4202bc8c71186 0x26dc0e781e500e2) (w 0x27e00888c70082 0x33e4214845316b1 0x175c11b85df1316 0x1740c787e10f5a)))) (q (q (q (w 0x1f3c3e386c712be 0x230c32b88a90c7a 0x8841e0405d8ada 0x17940f280d70b5a) (w 0xaac2298b590472 0x1413f805d0c6e 0x17610380110082 0x175c3a1895f031d)) (q (w 0x1944036866f07fe 0x12042438b590fee 0x44020805d08da 0x183445581c880bb) (w 0x2842eb824e8143 0x289c02e84790c02 0x88c04f8395119a 0x231c4678057040e))) (q (q (w 0x15e00880410c76 0x22d42eb89290b9d 0x26844af8051056e 0x18f43e787c70d5a) (w 0xf1c2cc4051915e 0xe0c036826f189a 0x6543cc87f5145a 0x175c2a98601031e)) (q (w 0x8e433b88b50552 0xa443288287136e 0x22dc0288433040e 0x15c0048025115e) (w 0x44020800504fe 0x12a401384a680af 0x1b1c4d089f10262 0x18f43e787c70f8a))))) (q (q (q (q (w 0x58c466402780e2 0x35c01381cf00bb 0x234446388cf0e66 0x113c28580110082) (w 0x8204fc057001e 0x268415289cd062e 0x1342010c63d0f8e 0x188433480bf807a)) (q (w 0x22d42b183530c32 0x2ec0108291039e 0x22dc40b8a9d004e 0x940bd8001115e) (w 0x113c2a9809f0012 0x15c2858533001e 0x44020800504fe 0x2e5c02180da8043))) (q (q (w 0x28b40d98c4d0b5a 0x7b4038863d0f9a 0x231c2cf88cd144e 0x842c780110082) (w 0xb42354027800a 0xaa42a9847907ca 0x187c32885ff0472 0x14421982070522)) (q (w 0x1040138009004a 0x9fc01086330022 0x1743994027800a 0x22d2016c50b118e) (w 0x94457881702c6 0x14cc2cf802d0012 0x10401080270a16 0x3743de40218022)))) (q (q (q (w 0x16cc466804101ca 0x327a013c0110042 0x9c40c0402d84aa 0x18344f880f90be6) (w 0x22a414487c519c6 0xa640cb863d01ae 0x15b410382e503ca 0xb446780e5004e)) (q (w 0x8e42f285b3119a 0x324008804116b2 0x138c64f855510be 0x84242800504fe) (w 0x1fd40e180e4804f 0x940ca8193102e 0x4402080270012 0x218c02040278042))) (q (q (w 0x8400784d901f2 0x44399800504fe 0x2a74671402d804e 0x3e40168009004a) (w 0x9c299800f09b2 0x9fc00880410042 0x1240574011800a 0x99c07b81970182)) (q (w 0x284302827308c6 0x19bc2aa81670ca6 0xc5411a84471316 0xc143878161187a) (w 0x216424b863b043e 0x309417e80370a56 0x9fc00884dd0192 0x16b40f64021800a))))))) (q (q (q (q (q (q (w 0x216406586891222 0x9fc00880370042 0x842c78089000a 0x86002827f0022) (w 0x1b442c80cb0415 0xdc45781950fea 0x8400480250022 0x7da008c00504fe)) (q (w 0x57c0ae801b0276 0xc045078b990cc2 0x1b444f887450f2e 0x12b43b587630ece) (w 0x1e5c61b401b8ada 0x35c4e687670036 0x31c634401b8ada 0x9e00880bc8043))) (q (q (w 0xb64a18053117d 0x972021c4790015 0x5a2028c2b301e2 0x2be449040578022) (w 0x44056405d8022 0x27e00883aa8113 0x28642783ef1015 0x1a1409f84f710a1)) (q (w 0x6340ca80a0815b 0x9c04f80890022 0x21441f782428143 0x2240508685031a) (w 0xea050c09f004e 0x1b1c0c9882d021e 0x9c008863d0f9e 0x43c121403b8112)))) (q (q (q (w 0x1a140138193105e 0x18f43e786c70076 0x6dc255403b8112 0x3f41c18be30162) (w 0x17406b85ad0176 0x64c41680170c6e 0xec04480110142 0x6dc05840bd804e)) (q (w 0x2ec07e8383065a 0x12840ff808a8163 0x2f424b84dd018a 0x5c31b81951016) (w 0xec05080890022 0x224c00d40bd804e 0x16b407e80791276 0x17431b851701ae))) (q (q (w 0x253c47e808900ae 0x21440c9882f128a 0x9c01d80a1031a 0x44a00dc0bd0d0a) (w 0x16b406081e30096 0x7e406580ef01ce 0x8b4157837d0702 0x1a1400d84a30062)) (q (w 0x28401d82ab017a 0x7b400dc089004e 0x7e40ef826880af 0x5c19783b909ba) (w 0xf4448f801b0556 0x2240388193105a 0x44013803b00ae 0x5c1f7809e802f))))) (q (q (q (q (w 0x440ca898d1016 0x5e044802706ea 0x7e40a480310659 0xfbc46082ab065e) (w 0x6340ca8851101a 0x15c00b86850326 0x9c044801b0076 0x255c4b7884e802f)) (q (w 0x40c18d87be8037 0x6c3428851105e 0x6340c9805d19fe 0xfc400880b7013e) (w 0x20b200dc027002e 0xc64ab884f11da 0x6a401dc0e5002d 0x2144417893b0696))) (q (q (w 0x16cc13f80310d0a 0x2dc04f801b006e 0x9c0088193031a 0x20b200dc01707e2) (w 0x1741ba898d0456 0xfc400880b7013e 0x2b40138193002e 0x2dc04f805d031a)) (q (w 0x9c0c9801707e2 0x6544d88b968063 0x2dc342809f0216 0xdc13f803b024a) (w 0x5c1f8801b0062 0xcb2008c011004e 0x48c2504017836e 0xca400b401b83ce)))) (q (q (q (w 0x9e4d080e0802f 0x2a12018c4cd08fd 0x73c49b403b8626 0x59c10f40578b9e) (w 0x24742ee805d90b2 0x1e65538955154e 0xde41cb85670e4d 0x20240b58281089a)) (q (w 0x179424081910606 0x21343e9835113b2 0x2260c380c9060a 0x1afc0d082b50acd) (w 0x1784181813512ce 0x1c406f8937136e 0x37404484e3121a 0x24340a2837e8113))) (q (q (w 0x20240e780e5126e 0x5b4277409f8322 0x226044809e8143 0x177455380790a16) (w 0x37c49b4079954e 0x1e44aa409f921a 0x2adc0cd4079954e 0x167c04f891c815b)) (q (w 0x2b0c0f882fd08fe 0xb8416f8123099a 0x6e42f28cf91316 0x4ac0fd8378813f) (w 0x27543628725057e 0x40c389871712d6 0x65c04f88bd197e 0x2b423183510ac2)))))) (q (q (q (q (q (w 0x2554188884d0472 0x20ac06a85010372 0x8f204fc3750aaa 0x118c04f819703e6) (w 0x140424085e50472 0xdd42a985550372 0x24dc4ea8026813f 0x132c06f89530d7e)) (q (w 0x138c48e890d0a2e 0x1e441580d509ba 0xc140054027954e 0x1404056c2350192) (w 0x1e404f8027016f 0x2da013c50b154e 0x142c5538079013e 0x250401f8232816f))) (q (q (w 0xe743cf874303da 0x251c47a831100ae 0x145428b81cf126e 0x138c48e890d0a1e) (w 0x20ac01380b709ba 0x12e2013caa700f2 0x7540d14057812e 0x25e18c834280f3)) (q (w 0x140c4ea81570575 0x32fc081835b0e26 0x22f205bc0d5053a 0x862012c009004a) (w 0x53a05ec54f0aa6 0x323425c805703ae 0x13741828057892e 0x142c4158517123a)))) (q (q (q (w 0x9c46a802512a6 0xfc401388d50326 0x1a0c1ae80448187 0x1f7c56e8b0b06d6) (w 0x6b435e829f13e2 0x190c4b38135035e 0x2b62022c31b01aa 0x22c62d800700a2)) (q (w 0x251c05b804480a3 0x1444214853d11ea 0x65446d8555109a 0xfc401289531056) (w 0x73c49b894112aa 0x9c46a80c30372 0x14631b8050808b 0x23540c981ed0089))) (q (q (w 0x2cdc48e4045804e 0x22e0128953006e 0xc1402b80bd1155 0x137402b40c389ba) (w 0x1fc1d086a080af 0x4ac07d810106c2 0x38c35f86ed0e16 0x2dc49b81a90646)) (q (w 0x163c02b853d017a 0x21344aa88090186 0x13740c68195060a 0x145c06a831b123a) (w 0x254c47a850b1056 0x24340228071004a 0x64c01388d50116 0x9e553802711aa))))) (q (q (q (q (w 0x116247848d0965 0xd040b8838d0155 0x4e4035807f0256 0x3542c48c8880af) (w 0x6f4005408b8636 0x22a055c4e309b2 0x32fc4c9408b8206 0xa742d7870512d6)) (q (w 0x255446a802512a6 0x14205bc8d51652 0x14dc425405183da 0x175c2bd803d07f2) (w 0x1f5c3a282bf0cce 0x24dc35f86c313aa 0x3e41e381cf0256 0x2ec0138a830716))) (q (q (w 0xc6c06a8637121a 0x2dc45e81931056 0x236c26e802512a6 0x117201ec8d5032a) (w 0x2abc0aa83cd08de 0x19ec1ae81730102 0x18c366815d02be 0x1b1c36086cb13aa)) (q (w 0xc6c06a812b0d7e 0x18c07c805080c7 0x6e405e8429126e 0x236c01e853d09ce) (w 0x6340ca884d1012 0x23d44a3802709ba 0x22f40c9882b121a 0x944a98643016e)))) (q (q (q (w 0x1afc087403d91aa 0x9c01e891d054a 0x20ac18d80d5121a 0x202401289530326) (w 0x3944aa88d5032a 0x64c045882a807b 0x944a9818d109a 0xf403888bd11aa)) (q (w 0xd742a58a8080a3 0x1fc0418183033a 0x25c02686670276 0x1f5c369815d02be) (w 0x1afc35e86cb13aa 0x190c18d80d50256 0x2a0c27380bc80c7 0x9c2ba806301f2))) (q (q (w 0x944a988f5128e 0x14431b803d00e2 0x654404818d109a 0x14646a81931056) (w 0x5740af80a700ad 0x1c3435c86c50d52 0x6a407980e30e16 0x15e18d80d500e2)) (q (w 0x15c49b805112a9 0x21340c988091056 0x251c013818d032a 0x2354012895311ea) (w 0x132a028c90d007a 0xc6c02bc2a50d7e 0x23540128953004e 0xf4028891d01ba)))))))) (q (q (q (q (q (q (q (w 0x16cc028c8d51652 0x2b7400e851c80c7 0x176452288690ada 0x9c32186670bb6) (w 0xc6c1f888f5128e 0x24dc01289531056 0x4b409c813712aa 0x1aa43ee815d02be)) (q (w 0x1c3435689f10f2e 0x6a407187050e16 0x20ac18d8063126e 0xf40128953004e) (w 0x37446a818d109a 0x64c0288037123a 0x27c26a401d91aa 0x137417e852b0692))) (q (q (w 0xf600e891d092e 0x137429580bd0159 0x18e343801c80a3 0x14ac66b407f92aa) (w 0x247401e82fd184a 0x25042ab8b98807b 0xa8425881ed0d66 0x19c0368cad02be)) (q (w 0x27cc35686d10f2e 0x27341ce876b0ece 0xc4406a890d11ea 0x1b603f895280cf) (w 0x73c49b8067007a 0xf600e80271056 0x3741ce89ef0141 0x1404013805d123a)))) (q (q (q (w 0x7401e81cf126e 0x15c48e403d921a 0x14ac04f80ac80af 0x15c03684dd003a) (w 0x9c41580d50622 0x255201ec03d003a 0x14cc02e891d0112 0x74280803d003a)) (q (w 0xf202bc0e5007b 0x25f404240678b66 0x1eb434786b5016a 0xe9411d85df0f52) (w 0x21a417487930746 0x37447a85a91282 0x1aa40ae815f0352 0x1c3437787970d8a))) (q (q (w 0x19c49b82570e16 0x247406e80270cae 0xc4402b803d006e 0x254a013c01d1056) (w 0x9e4aa802700c6 0x247400e85330111 0xf40138955006e 0x7600e89550bba)) (q (w 0x2eca013ca150959 0x26843a284a9008a 0x1c401386bf0d86 0x2f4294800a804f) (w 0xa9451a403d8aa6 0x2092022c0dd0622 0x245a02bc845030a 0x72031c93101be))))) (q (q (q (q (w 0x504413401d954e 0x1f4a033c93104c6 0x24aa015c0eb0056 0x1652036c01d0886) (w 0x184c3cf86ad033e 0x51c22b82a50ed6 0x122c06e831b0a2e 0xc6c08e407f847e)) (q (w 0x85c130813c8103 0x43436487b30bf2 0x3641ab83210d06 0x1af436b8a1b0fce) (w 0xf2466787170e32 0x26c040835b197e 0x2062a48643020a 0x35418d8ac70f85))) (q (q (w 0x24ac4c8884d020a 0x23540128953003a 0x2160c988d48107 0x552041c0831056) (w 0x2b74341866306ba 0x1f940328097009a 0x1ddc50d86c70d5a 0x8a468585130a1a)) (q (w 0x42408286430a92 0x1b2032c0dd0916 0x13ca036c08315ce 0x4ec0ee40838752) (w 0x1a1c22140898a82 0x14ac279408b91aa 0x21634380848137 0x27e2d3810b116d)))) (q (q (q (w 0x24b2050c0710dfd 0x1e449740a780fa 0x249448188cb034e 0x1b42d3801d124e) (w 0x251203cc2cd0002 0x31dc45940b588d2 0x2f6074806c816f 0x2da061c687014d)) (q (w 0x7448985bd00f2 0x1b406180bd00da 0x1e600e892f003a 0x232c11885b10045) (w 0x1e4251801d00da 0x740538687017a 0x8e00e892f00da 0x1e6036801d0285))) (q (q (w 0x15205bc23111b1 0xa445b40c38b62 0xa603685a7119e 0xa402983db0571) (w 0x2f4011806d003a 0x2041cd877c8053 0x233c45b809f053a 0x8c014802d00e2)) (q (w 0xa605e806d0b4e 0x1c44b08549153d 0x2f41068053079e 0xa402988a90046) (w 0x15e2014c023017a 0x1b4014802d8462 0x7f42d880668053 0x169c05e802900e2)))))) (q (q (q (q (q (w 0xf6c458406780da 0x14c343823f013a 0xa4011806d00ce 0x16f44804067817a) (w 0x1a1c11f809d07b6 0x1b4011802900ce 0x19e104806c8053 0x14c46040818052)) (q (w 0xa405e80230102 0x2b8c05988c0813f 0x2f404f80290046 0x15244b040298102) (w 0x1b463b80288103 0x2ce241800a813f 0x1b42d385b100c5 0x640204063817a))) (q (q (w 0x104c2e58aec8033 0x25c17f82f315ba 0x27544b289f1009a 0x28409a86bf0d7a) (w 0xe7c34e83cf00e2 0x49c07f848b0212 0x10606e81170732 0x102026c5b11265)) (q (w 0x30c06e8117070e 0x2f403683f100c6 0x8c00c81890052 0xea020c09f003a) (w 0x20e44668153030e 0x232403280dd0b6e 0x231c0fa88cf1186 0x2f42d380410462)))) (q (q (q (w 0x8c00c818900da 0x62200cc09f003a 0x27c00e80790d0e 0xee03380198032) (w 0x10646c85b100ad 0x30a02bc01911f9 0xa400e83f1013e 0x1b4016801d80da)) (q (w 0x1fc08280408053 0x1341e781270212 0x1b402b807500c6 0x122c2518019017a) (w 0x2dc01480dd0046 0x112014c01900da 0x61c428402d8a2e 0x49c0828019105e))) (q (q (w 0xb401d80bd0046 0x8c038801d047e 0x248200ec029017a 0x24ea016c019013e) (w 0x23f448881530b6e 0x2f42d38945129e 0x37400e801900da 0xa4011823f0626)) (q (w 0x2b200cc011005a 0x10a00ec4dd0a56 0x154c05f40238902 0x209a014c00b049a) (w 0x1272016c94304c6 0x8fc480403b86da 0x18dc05540419206 0x16c44a940438242))))) (q (q (q (q (w 0x3bc09440458022 0x1160288044809b 0x1460088953064e 0xb8c2044057813a) (w 0x1140a140638032 0x28a022c05700a2 0x444aa405192d6 0x1244288808880af)) (q (w 0x134c22d825e80cb 0x19e00c84dd1506 0x112026c0190099 0xf2036c01115ce) (w 0xf626e8a83037a 0x64008833f1055 0x2441e9804680eb 0x34c10a86db0d1e))) (q (q (w 0x1bbc362812b019a 0x40c34887150e2e 0x6340ca884d1012 0x75403882cd0002) (w 0x243434388d50032 0x73c022857512aa 0x4449580750b66 0x110422d8abe808f)) (q (w 0x137c29b802b0972 0x137402389410c66 0x64008892b092e 0x11e1ad80ce8057) (w 0x1c402286871326 0x16cc48681cf0056 0xae00889550022 0x13408d81230181)))) (q (q (q (w 0x24ac31b84dd007a 0xae008802b117a 0xf60c682c11099 0xac1e781cf00e2) (w 0x167c4a085b3121a 0x2554008806d11aa 0x33ca015c5b10022 0x8fc053404592d6)) (q (w 0x1b6008891c809b 0xaba03ac0190459 0x6416140798032 0x22600c82c480ff) (w 0xb22048c019058d 0x6407340978032 0x28600c80ee813f 0xab2051c0190555))) (q (q (w 0x6417240a78032 0x2f600c8328816f 0xcea05fc01903f1 0x641e140c38032) (w 0x31e00c83f4818b 0x1002067c01907f9 0x6435540d38032 0x36600c829a81ab)) (q (w 0x3da06ec019081d 0x6420d40df8032 0x38e00c842a81c3 0x10da073c01907d9) (w 0x6421c40eb8032 0x3c600c844881df 0x1162079c0190895 0x6421740f78032))))))) (q (q (q (q (q (q (w 0x3f600c82ee81f7 0x11c207fc0190861 0x6411141018032 0x42e00c82068213) (w 0x71a086c019067d 0x64184410f8032 0x45e00c849a8227 0x6fa08ec0190381)) (q (w 0x6405441258032 0x46600c81188153 0x592068c01901a1 0x6403941278032) (w 0x4a600c81ba80e7 0x2c200bc019002d 0x6400d40b18032 0x6e0ea80508033))) (q (q (w 0x164c287851515b9 0x184c15184a704fa 0x41c50183cb0406 0x25ac4f8801b0dde) (w 0x1af43618a611342 0x243426580710d7e 0x3c441580a50b66 0x4448e894712a6)) (q (w 0x16c4000802b03aa 0x4459f401b869a 0x16c402b85b10036 0x16c402b81cf0d0e) (w 0x25f40ca88088037 0x145c1b8899280a3 0x254c0c9882b014a 0x247400d88d50012)))) (q (q (q (w 0x25542d8802b0022 0x22f200dc5b10022 0x6e00d85b10022 0x2502083c1390229) (w 0x1342794115954e 0x94c495404d8312 0x21c0528b40825b 0x136495848b009a)) (q (w 0x21e015801103b5 0x4c60358bcb14cd 0x180408e8ac305cd 0x187c32880e304e2) (w 0x28c62589b70216 0x2aba071c01b0c6e 0x12b40ae844f0732 0xddc071850b001e))) (q (q (w 0xa0440484870c1a 0x5ec13b827904fa 0x178447a82cd0982 0x2684365890d1056) (w 0x3c405284cb0d7e 0x73c00d85b3010e 0x4761df8b2a81c7 0x68411c8af7012e)) (q (w 0x38c1bc82250606 0x1784051802b06a2 0x1cac36186ef121a 0x3c405284cb0d8a) (w 0x73c00d85b3010e 0x73c1408ba081c7 0x36411c811c826f 0xec10e80bd024a))))) (q (q (q (q (w 0x2a6411281cb0342 0x1bbc071884d026e 0x18c48684cb0d86 0x3c42f085b3014a) (w 0x28c015801112a6 0x15c0e780870036 0x11ec059403b8d0e 0xec4aa4063815e)) (q (w 0x255201dc5b10022 0xe015806d0006 0x622036c02b00d9 0x1a1c01d802b005e) (w 0xbc00182f8805f 0xfca001c5b10076 0x323c01386110f4a 0x24342658a7300b6))) (q (q (w 0x15d40ca85b31596 0x145c2cf8941039e 0xc46a802512a6 0x3ac18180a51056) (w 0x48c56181cb018e 0x18dc03f82df01f2 0x4446a892b0226 0x28c166817b00da)) (q (w 0x13200dc0030036 0x247442681050326 0x6c26082d90022 0xb62013c0030056) (w 0x6c26080030056 0xc0c680268007 0x28406040038b62 0x4a403c401b813e)))) (q (q (q (w 0x46c08b40278142 0x6401380c1013e 0x3342015c6370146 0x288c442402f81b6) (w 0xc3437d403b874a 0x1d14119404d863a 0x143c28a805b93e2 0x1b64f986bd0d86)) (q (w 0x71203fc1d512d9 0xc16840878186 0x1c6c248881c813f 0x1a6c06a81ab1786) (w 0xa0409840af92be 0x248c008807a8167 0x4040a881c480f7 0x1ee001807a817b))) (q (q (w 0x1a1c03d84c1013d 0x3a402988b4813f 0xc2d3893118ee 0x245422281e08187) (w 0x8c40c688450186 0x24dc03d809f119a 0x1e2203dc0030022 0x314007866d08f2)) (q (w 0x374107800a813f 0x2e2de82bd0a66 0x27e0628289013d 0xe0a061c24516c9) (w 0x3042048c09106e6 0x31e001849701be 0x1d2a021c2350085 0x46c23280fd03d2)))))) (q (q (q (q (q (w 0x5c07380c1093e 0xc05186370032 0x6600d87c0802f 0x2644c5804900c5) (w 0x111c00d81970442 0x5843da80c5187a 0xbf461288590a56 0x125c26e810d043e)) (q (w 0x336a06ac00301ca 0x2504404818f1636 0x49c2eb81ed0322 0x23c55380e5121a) (w 0x25ac61c8cd081b3 0x4bc35f86bd1342 0x35448e80d9014a 0x2434004816f0206))) (q (q (w 0x3560478aa701ca 0x394553818b11b5 0x1844228895081b3 0xde466883ff07f6) (w 0x26844af87450e56 0x1b0c36283030a1e 0x4d40a689f30d7e 0x247406b839d01b2)) (q (w 0x15540c3801d1056 0x39448680d5109a 0xb34000808f154e 0x27640dc8c9e81ab) (w 0x134a06cc533016e 0x44404480e7154a 0xdc11c81b90232 0x16f406c84e30192)))) (q (q (q (w 0xb5c5854089811e 0x250430681d50be6 0x14f40dc85a90bca 0x31404f8289193e) (w 0x121406c81970112 0x23c00482cd0b7a 0x36e0e280748113 0x1cc07f862301ce)) (q (w 0x18a06ec003016e 0x262c02480990512 0x30f4223801b032e 0x21642958161018a) (w 0x125c10f82fd184a 0x2f7a024c0030192 0x33434d82cb020e 0x4ac0d5827907a6))) (q (q (w 0x1b141d88a9916a2 0x1c5438b86ef0f46 0x297c0ea80710e26 0x99448c89011042) (w 0x40c1a682cd0002 0x12626e804880c7 0x169c038807f0059 0x17a016c82b103e)) (q (w 0xec169811f04fa 0x26844af896b0e56 0x4bc35f86bd0d8a 0x124031802d01ae) (w 0x240b781030112 0x23c1a680d501ba 0x18040a5402d8006 0x9ec073817f018a))))) (q (q (q (q (w 0x3c037855909b2 0x21342aa8c9f046a 0xee04785bd09c6 0x17e09a803f00d9) (w 0x1c41ce884704b2 0x12441f85a71082 0x23c426880f1092 0xa040618a9880c7)) (q (w 0x754038818b0ffa 0x2474132890109ca 0xa043ad406d8aaa 0xfec5ad837908a2) (w 0x1cac181850f0a2a 0x1b140a689f30e8a 0x132c038839d0d86 0x251c486882b014a))) (q (q (w 0x1fec0ea80b280df 0xdba044ca4b120e 0x7c0ea8a6117fa 0x2b2c044839d13e6) (w 0x1394056818b0a16 0x74036806f0b4e 0xb401d80630aaa 0x1ec1a680d501ba)) (q (w 0x4008808f0012 0x3ec46a401f859a 0x23c004801f005b 0xfc02d40098022) (w 0x1af4361850f0a2a 0x7b40978c8f1282 0x20ac052839d01f2 0x31405b891d019e)))) (q (q (q (w 0x22f431b80170056 0x2a9c07288f5121a 0x5e1ba808f00f6 0x136400780cf0215) (w 0xcc04b400f8c6e 0x8e40888405006a 0x7e27180c9090a 0x27c64f80310371)) (q (w 0x3c5618077003e 0x16f427180d9032e 0x10a007c0a3011e 0x138c45e800f0aaa) (w 0x2f2007c08f0b7a 0xe74038814d0196 0x3cc48e8109121a 0x14cc05b80730016))) (q (q (w 0x1ba005c00300ba 0x23d4426891d06a2 0x290402f401f80f6 0x22c440b8a9d00e2) (w 0x26f445b8001115e 0x12400f85a709ca 0x5c047807b0016 0x2e0018375001e)) (q (w 0xfec4a083cb0d9d 0x8143a28211034a 0x14541a78347018a 0x53435f86c30a1e) (w 0xe7409a89f300de 0x1c4051812101ae 0x243445e882b123a 0x27ca00fc07b11ea))))))))) (q (q (q (q (q (q (w 0x2a7428580711482 0x26f405688af1162 0x61c00e801f09ca 0x5c007800b0aaa) (w 0x2e001808f06ea 0x2c0168aa70049 0x44047800902f6 0x2403e892a8013)) (q (w 0x142004c011011e 0x29452f87170d8a 0x40c01b891d0326 0x452005c18d109a) (w 0xd6c072800b0822 0x1a1c46a818d109a 0x1a1c004400b87e2 0x14f43ef8682801f))) (q (q (w 0x18342b486bd0be6 0x32c61e83150256 0x125c11384b90152 0x227a00bc00309ba) (w 0x1142bf81d90cc2 0x1afc35e86cb12be 0x1d406581a10256 0x15b401380bf1802)) (q (w 0x250430e85f30c02 0x113c26f80c70c1a 0x14dc27382970aca 0x202446d80170a16) (w 0x195c24b84dd032a 0x2444a380010c86 0xd6c08182cd0176 0x63442681931056)))) (q (q (q (w 0x145c1b840178006 0x20ac00b891d014a 0x5e0c68193109a 0x1a0c04a80930331) (w 0x1b4c3ef81771732 0x1afc35e853d12be 0x32c18a812b0ad2 0x89c25c8c8d072e)) (q (w 0x142c28c85110cbe 0xb34000807b0c86 0x137424b835b0206 0x13444f401d8006) (w 0x1a442a580ed039a 0x1b2c21d896b0d9a 0x4ac35f86bd0d82 0x40c03882cd0002))) (q (q (w 0x84c033400186b6 0x30042738035000e 0x406584b91516 0x6544158809003a) (w 0xb3424b84dd021a 0x1ec00b8071128e 0x6001884d121a 0xfec30a8451005d)) (q (w 0x26844b587450b86 0x74c35f86bd0d86 0x25b4099807f131e 0x24741ce810300e2) (w 0x235400b884d0002 0x24005890d001e 0x23540c6801100f6 0x65538011001e))))) (q (q (q (q (w 0x1e00880850011 0x2ac067828f02f9 0x16a4242863701a2 0x1cec175821a8017) (w 0x153419981d10f76 0x14f433c854b0b26 0x2b8416f401793e2 0x5c54083450cf6)) (q (w 0x1af436586d313e2 0x2b0c4be80150d7e 0x1e54404800b01f2 0x2354072815b032a) (w 0x29428b856d0d0e 0x138c2d4891d1282 0x190c32b83f1006e 0x20ac31b80a311ea))) (q (q (w 0x29428b87e28017 0xa200ac82b123a 0x2a407a83810a3e 0x37c00980e70142) (w 0x236c00a849709ba 0x243434388d5032a 0x28c31b80070016 0x4403d88bd109a)) (q (w 0x40bd80090cae 0x2b3a003caa70006 0x1c553816f01a6 0x600480110002) (w 0x1e000800f00d1 0x2ad42de836701d1 0x1732005c0030c62 0x35c1b8400f831a)))) (q (q (q (w 0x4e27589130a2e 0x4ac0d080cb00f1 0x1c5c37786c50402 0x297c038861d0e2a) (w 0x4c074863f03aa 0xd6c34388cb0462 0x4b4004884305b6 0x44495800b1166)) (q (w 0x3c00080071046 0x23a000c0010012 0x40088687000a 0x11c0ca88da800f) (w 0x260c6884d01ca 0x243446d83cf0079 0x2c431a894101ca 0x235400488bd032a))) (q (q (w 0x260008011000e 0x14e40cb808d0ee5 0x6c400c80830152 0x3dc486848509d2) (w 0x13cc006810b01de 0xdd42ee80030136 0x400888bd0982 0x29c05480da8017)) (q (w 0xc33f828f0702 0x20240358046801f 0x213445e8001032a 0x44004800b11aa) (w 0x4400588d5031a 0xc04380788017 0x164c12d836a8027 0x9d45cc85f30bb2)))))) (q (q (q (q (q (w 0x27c425b804f072e 0xb74117895f00ca 0x15b435f86bd1022 0x2fc4a0897d03d6) (w 0x4c1c181ef0196 0x43c054800f0182 0x3e08280a3128e 0x8bc37b80af0df1)) (q (w 0x5dc09c80950126 0xb3447a894702ea 0x1ec01289530c86 0x1bbc36986bf09e2) (w 0x6c01c86110d86 0x122427480e10026 0x16435e8965098e 0x4142a481951012))) (q (q (w 0x64c4158445123a 0x2c00480a30116 0x560088001109a 0xd540258179001d) (w 0x4c00d8015068a 0x1ec24284e901c2 0x111448e802512a6 0xf41e381931056)) (q (w 0x2594263848900d6 0x65440480590d7a 0x2400580a30116 0x4442681050a92) (w 0x82005c0030002 0x2c48683c90876 0x1944b284c70c22 0xf435f86bd12be)))) (q (q (q (w 0x654404806b00b2 0x940c989531056 0x21342a481050116 0x251c004800100f6) (w 0x2004c01111ea 0x63446a85dd000a 0x3a4002c0110012 0xc00682b88013)) (q (w 0x141ed83308017 0x3e2de8004801b 0x1a1c04e800b0081 0x4260800d001e) (w 0x11c423400b800a 0x169c02988cf031a 0x20441b400d80e2 0x22dc1e7818d0eca))) (q (q (w 0xdec038800d1152 0x142d38001001e 0x2922005c00b0012 0x15b41e784250cbe) (w 0x1ec1ce8001047e 0x1114423400d80e2 0x233c0c9818d104e 0x154003837b001a)) (q (w 0x2c31885bd156a 0x130400285a70012 0x15c000c0030002 0x12003c0e9000b) (w 0x2e0008009932a 0x3600080031275 0x2ad2007c01109fd 0x2304008895509b6))))) (q (q (q (q (w 0x4003800b1242 0x2c00789208017 0x3e41b1400b8002 0xe4c269850b0912) (w 0xaf401184e50ad2 0x1c00580710b7a 0x155454a8850801f 0x7541b783c7001e)) (q (w 0x224c4de80711182 0x24ec27285bd1222 0x1c00085a7128a 0x1446c80030016) (w 0x3e000892f0002 0x2a008c5bd0009 0x3c00680090172 0x142d389450002))) (q (q (w 0xf3c03040098002 0x224c0518631036a 0x2c00388c11222 0x44005c0030002) (w 0x3c0048005001a 0x400285a7128a 0x4553892e8013 0x142d38011016a)) (q (w 0x12003c001000e 0x2c4a2400d8b4e 0x2a9c002400b9276 0xfc4005892e801f) (w 0x3400280070462 0x3c00480030002 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1013 u28 28) u52 52),(R u116 Z1847 116),(R u120 Z2842 120)⟩,⟨⟨Z261,Z4027,Z261,Z261⟩,Z1199,(R u120 (R u112 Z2051 112) 120),Z3231⟩,⟨⟨(R u12 Z517 12),Z4103,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1496,(R u101 Z2311 101),Z3559⟩,⟨Z776,(R u80 Z1646 80),(R (R Z2565 u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3950,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z346,Z4045,Z346,Z346⟩,(R u57 Z1245 57),Z2112,Z3330⟩,⟨⟨Z557,(R Z4123 u127 127),Z557,Z557⟩,Z1525,(R u112 Z2358 112),Z3608⟩,⟨Z883,Z1728,(R u116 Z2675 116),Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z3105⟩,⟨⟨(R u65 Z443 65),(R Z4064 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1331,Z2170,Z3434⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,Z1550,Z2395,Z3652⟩,⟨Z929,Z1761,(R u120 (R u116 Z2692 116) 120),Z3841⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3997,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1145 21),(R u101 Z1995 101),(R u64 Z3173 64)⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R Z1390 u92 92),Z2252,Z3495⟩,⟨(R u80 Z700 80),Z1579,(R u112 (R u80 Z2468 80) 112),Z3696⟩,⟨Z962,Z1799,(R u120 Z2790 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1022 116),(R u37 Z1874 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z293,Z4032,Z293,Z293⟩,(R u120 Z1218 120),Z2064,(R u64 Z3271 64)⟩,⟨⟨(R u12 Z521 12),Z4108,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1506,Z2325,Z3566⟩,⟨(R u80 Z811 80),(R u37 (R u1 Z1672 1) 37),(R u116 Z2580 116),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,Z1905,(R u121 Z2944 121)⟩,⟨⟨(R Z375 u16 16),Z4050,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1256,(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨⟨(R u12 Z567 12),Z4128,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1533,(R u112 Z2366 112),Z3616⟩,⟨Z898,Z1735,(R u120 (R u116 Z2679 116) 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3975,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,(R Z1339 u122 122),(R (R Z2194 u44 44) u59 59),Z3445⟩,⟨⟨(R Z665 u69 69),Z4157,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1558,Z2401,Z3660⟩,⟨(R Z934 u81 81),Z1770,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z157,Z4011,Z157,Z157⟩,(R u85 Z1166 85),(R u101 Z1999 101),Z3192⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,(R u21 Z1449 21),(R u112 Z2260 112),Z3505⟩,⟨(R u80 Z710 80),Z1585,(R (R u112 Z2482 112) u128 128),Z3713⟩,⟨Z971,Z1811,(R u120 Z2795 120),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨⟨Z305,Z4036,Z305,Z305⟩,(R u120 Z1224 120),(R u57 Z2076 57),Z3318⟩,⟨⟨Z530,(R Z4113 u127 127),Z530,Z530⟩,Z1512,Z2339,Z3572⟩,⟨(R u112 (R u80 Z818 80) 112),(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u121 Z3029 121)⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,(R u121 Z1274 121),Z2156,Z3347⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4141,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1539,(R u112 Z2370 112),Z3632⟩,⟨Z904,Z1752,(R u120 (R u116 Z2684 116) 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z463 12),Z4073,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1364 u28 28) u59 59),Z2217,Z3458⟩,⟨⟨(R Z670 u69 69),(R Z4161 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1563,(R u112 Z2412 112),Z3666⟩,⟨Z943,Z1774,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4018,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1170 85),Z2024,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z506 u76 76),Z4093,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u21 Z1462 21),(R Z2273 u76 76),Z3515⟩,⟨Z735,(R Z1603 u127 127),(R u121 Z2516 121),Z3719⟩,⟨(R Z985 u81 81),Z1818,Z2804,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,Z1229,(R u121 Z2096 121),Z3323⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,Z1518,Z2349,Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1723,(R u116 Z2623 116),Z3782⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u21 Z1085 21),(R u37 Z1915 37),(R Z3050 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2166 u122 122),Z3395⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,Z1544,Z2375,Z3642⟩,⟨Z921,Z1757,(R u116 Z2688 116),Z3830⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3987,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u64 Z3160 64)⟩,⟨⟨(R u12 Z473 12),(R Z4078 u127 127),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1379,Z2221,Z3467⟩,⟨Z691,Z1571,Z2421,Z3688⟩,⟨Z954,Z1787,Z2770,Z3875⟩⟩,⟨⟨⟨Z183,Z4022,Z183,Z183⟩,Z1187,(R u120 (R u112 Z2045 112) 120),(R u64 Z3219 64)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u85 Z1478 85),(R u37 Z2290 37),Z3524⟩,⟨Z750,(R (R Z1627 u16 16) u28 28),Z2551,Z3733⟩,⟨Z992,(R Z1841 u52 52),(R Z2829 u56 56),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3911,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u52 52),(R u116 Z1854 116),Z2851⟩,⟨⟨Z262,Z4028,Z262,Z262⟩,Z1213,(R u120 Z2053 120),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z518 12),Z4104,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1500,(R u101 Z2317 101),Z3560⟩,⟨(R u80 Z805 80),(R (R Z1654 u92 92) u128 128),(R Z2566 u58 58),Z3750⟩⟩,⟨⟨⟨Z61,Z3951,Z61,Z61⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨(R Z347 u69 69),Z4047,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1248 57),Z2117,Z3331⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,Z1527,(R u112 Z2359 112),Z3613⟩,⟨Z894,Z1729,(R u116 Z2676 116),Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z4065,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1336 u92 92) u122 122),Z2188,Z3436⟩,⟨⟨Z651,Z4152,Z651,Z651⟩,Z1551,Z2398,Z3653⟩,⟨(R Z930 u81 81),Z1762,(R u116 Z2693 116),Z3854⟩⟩,⟨⟨⟨Z154,Z4001,Z154,Z154⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u64 Z3174 64)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,(R Z1391 u92 92),(R u112 Z2254 112),Z3496⟩,⟨Z703,Z1580,(R u112 (R u80 Z2474 80) 112),Z3707⟩,⟨Z967,Z1800,(R u120 Z2791 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1028 116),(R u37 Z1875 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R Z294 u69 69),(R Z4033 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1219,(R u57 Z2067 57),(R u64 Z3277 64)⟩,⟨⟨(R u12 Z522 12),Z4109,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1507,Z2329,Z3568⟩,⟨(R u112 (R u80 Z812 80) 112),(R u37 (R u1 Z1677 1) 37),(R u116 Z2583 116),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z378 u16 16),Z4051,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1265 121),(R (R Z2141 u44 44) u58 58),Z3338⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4130,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1536,(R u112 Z2367 112),Z3618⟩,⟨Z899,Z1749,(R u120 (R u116 Z2680 116) 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨⟨(R Z666 u69 69),Z4158,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1559,Z2402,Z3661⟩,⟨Z936,Z1771,(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4013,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1167 85),Z2009,Z3194⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R u21 Z1452 21),(R u112 Z2261 112),Z3508⟩,⟨(R u80 Z711 80),Z1587,Z2488,Z3715⟩,⟨Z979,Z1814,Z2796,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3943,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u120 Z1226 120),(R u57 Z2080 57),Z3319⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1513,Z2346,Z3574⟩,⟨(R u112 (R u80 Z819 80) 112),(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),Z2158,Z3375⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4142,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1541,(R u112 Z2371 112),Z3635⟩,⟨Z906,Z1753,(R u120 (R u116 Z2685 116) 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z470 12),Z4074,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R Z1365 u28 28) u59 59),Z2218,Z3460⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1566,(R u112 Z2413 112),Z3668⟩,⟨Z944,Z1775,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨Z173,Z4019,Z173,Z173⟩,(R u85 Z1171 85),(R (R Z2032 u48 48) u56 56),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z507 u76 76),Z4094,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u21 Z1464 21),(R u37 Z2278 37),Z3517⟩,⟨Z738,(R Z1605 u127 127),(R Z2537 u81 81),Z3721⟩,⟨(R Z988 u81 81),Z1819,Z2806,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,Z1235,(R u121 Z2100 121),Z3325⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,Z1519,(R Z2353 u48 48),Z3591⟩,⟨(R u21 (R u1 Z842 1) 21),Z1724,(R u116 Z2626 116),Z3783⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),Z1931,Z3052⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2167 u122 122),Z3399⟩,⟨⟨Z622,(R Z4147 u127 127),Z622,Z622⟩,Z1545,Z2380,Z3644⟩,⟨Z923,Z1758,(R u116 Z2689 116),Z3833⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3990,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u64 Z3162 64)⟩,⟨⟨(R u12 Z474 12),Z4079,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1384,Z2222,Z3488⟩,⟨(R Z692 u16 16),Z1572,Z2426,Z3689⟩,⟨Z956,Z1788,Z2771,Z3876⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4023,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1188,(R u120 Z2047 120),(R u64 Z3220 64)⟩,⟨⟨(R u12 Z513 12),Z4100,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u85 Z1481 85),Z2299,Z3525⟩,⟨(R u80 Z752 80),Z1634,Z2560,Z3735⟩,⟨Z1001,(R (R Z1842 u44 44) u52 52),(R Z2830 u56 56),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1015 u28 28) u52 52),Z1866,(R Z2858 u127 127)⟩,⟨⟨(R Z270 u5 5),Z4029,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1215 120),(R u120 (R u112 Z2054 112) 120),(R u64 Z3265 64)⟩,⟨⟨(R u12 Z519 12),Z4106,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1501,(R u101 Z2320 101),Z3563⟩,⟨(R u80 Z806 80),Z1659,(R (R Z2567 u52 52) u58 58),Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z365,Z4048,Z365,Z365⟩,(R u57 Z1251 57),Z2135,Z3334⟩,⟨⟨(R Z559 u76 76),Z4126,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1530,Z2361,Z3614⟩,⟨Z896,Z1732,(R u116 Z2677 116),Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3973,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z449 65),Z4066,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨⟨Z657,(R Z4153 u127 127),Z657,Z657⟩,Z1553,Z2399,Z3656⟩,⟨(R Z932 u81 81),Z1763,(R u116 Z2697 116),Z3858⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4003,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z3178⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,(R Z1392 u92 92),(R u112 Z2255 112),Z3500⟩,⟨Z704,Z1582,(R u112 (R u80 Z2476 80) 112),Z3708⟩,⟨Z968,Z1808,(R u120 Z2793 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3917 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 Z1031 116),(R u37 Z1878 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1221 120),(R u57 Z2070 57),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,Z1510,Z2335,Z3569⟩,⟨(R u112 (R u80 Z813 80) 112),(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z3027 121)⟩,⟨⟨(R Z379 u16 16),Z4052,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4131,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1537,(R u112 Z2368 112),Z3619⟩,⟨Z901,Z1750,(R u116 Z2682 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z1957,(R u57 Z3124 57)⟩,⟨⟨(R u12 Z460 12),Z4071,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1341,Z2214,Z3454⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1560,(R Z2406 u48 48),Z3663⟩,⟨Z941,Z1772,(R u37 (R u21 Z2720 21) 37),Z3863⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4015 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1168 85),Z2011,Z3204⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,(R u21 Z1456 21),Z2263,Z3509⟩,⟨Z722,Z1591,(R u57 Z2490 57),Z3716⟩,⟨Z980,Z1815,Z2797,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R u21 Z1048 21),(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨Z309,Z4038,Z309,Z309⟩,(R u120 Z1227 120),(R u57 Z2083 57),Z3321⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,Z1514,Z2347,Z3577⟩,⟨(R u112 (R u80 Z823 80) 112),(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u52 52) u59 59),Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),(R u37 Z1912 37),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1282 u81 81),Z2161,Z3380⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1542,Z2372,Z3639⟩,⟨Z908,Z1755,(R u120 (R u116 Z2686 116) 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R Z3155 u127 127)⟩,⟨⟨(R u12 Z471 12),Z4076,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R Z1366 u28 28) u59 59),Z2219,Z3463⟩,⟨⟨Z678,(R Z4166 u127 127),Z678,Z678⟩,Z1569,(R u112 Z2415 112),Z3670⟩,⟨Z945,Z1782,(R u101 (R u85 Z2746 85) 101),Z3869⟩⟩,⟨⟨⟨Z174,Z4020,Z174,Z174⟩,Z1180,(R (R Z2035 u48 48) u56 56),(R Z3209 u122 122)⟩,⟨⟨(R Z508 u76 76),Z4097,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1470,(R u37 Z2284 37),Z3519⟩,⟨(R Z747 u16 16),Z1606,Z2541,Z3722⟩,⟨Z989,Z1822,Z2823,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3948,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3327⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,Z1520,Z2354,Z3601⟩,⟨(R u21 (R u1 Z847 1) 21),Z1726,Z2646,Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3968,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1102,(R u101 Z1932 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),(R Z2168 u122 122),Z3432⟩,⟨⟨(R Z643 u5 5),Z4148,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2382,Z3645⟩,⟨Z924,Z1759,(R u120 (R u116 Z2690 116) 120),Z3835⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3993,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1142 21),Z1983,Z3166⟩,⟨⟨(R u12 Z475 12),Z4080,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1388 u92 92),(R u112 Z2250 112),Z3491⟩,⟨(R Z694 u16 16),Z1573,(R Z2434 u127 127),Z3690⟩,⟨Z957,Z1791,(R Z2776 u56 56),Z3879⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4024,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1193,(R u112 Z2048 112),(R u64 Z3221 64)⟩,⟨⟨(R u12 Z515 12),(R Z4101 u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u85 Z1488 85),(R u101 Z2307 101),Z3528⟩,⟨(R u80 Z753 80),(R u80 Z1635 80),(R (R Z2562 u52 52) u58 58),Z3742⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),(R u120 Z2838 120),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 Z1019 116),(R u37 Z1873 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R Z271 u5 5),Z4031,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u120 Z1217 120),(R u120 (R u112 Z2057 112) 120),(R u64 Z3268 64)⟩,⟨⟨(R u12 Z520 12),Z4107,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1503,(R u101 Z2322 101),Z3564⟩,⟨(R u112 (R u80 Z807 80) 112),(R u37 (R u1 Z1666 1) 37),(R u116 Z2579 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z369,(R Z4049 u127 127),Z369,Z369⟩,(R u57 Z1254 57),(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨⟨(R Z560 u76 76),Z4127,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1532,Z2365,Z3615⟩,⟨Z897,Z1734,(R u120 (R u116 Z2678 116) 120),Z3792⟩⟩,⟨⟨⟨Z113,Z3974,Z113,Z113⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4067,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,Z1557,Z2400,Z3658⟩,⟨(R Z933 u81 81),Z1765,(R u37 (R u21 Z2710 21) 37),Z3859⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4006,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R Z3183 u58 58)⟩,⟨⟨Z495,Z4087,Z495,Z495⟩,Z1393,Z2257,Z3501⟩,⟨(R u80 Z709 80),Z1584,(R u112 (R u80 Z2479 80) 112),Z3712⟩,⟨Z970,Z1809,(R u120 Z2794 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,(R u120 Z1223 120),(R u57 Z2074 57),Z3317⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,Z1511,Z2336,Z3570⟩,⟨(R u80 Z817 80),(R u101 (R u65 Z1692 65) 101),Z2594,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3960 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),(R u37 Z1908 37),(R u121 Z3028 121)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R u121 Z1271 121),Z2144,Z3341⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4132 u127 127),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1538,(R u112 Z2369 112),Z3620⟩,⟨Z903,Z1751,(R u116 Z2683 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3979,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),Z1958,Z3129⟩,⟨⟨(R u12 Z462 12),Z4072,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1363 u28 28) u59 59),Z2215,Z3456⟩,⟨⟨(R Z669 u69 69),(R Z4160 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1562,(R u112 Z2409 112),Z3665⟩,⟨Z942,Z1773,(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,(R u85 Z1169 85),Z2018,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,(R u21 Z1458 21),(R u112 Z2266 112),Z3512⟩,⟨Z724,Z1596,Z2511,Z3718⟩,⟨Z982,Z1817,Z2799,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z326 u5 5),Z4039,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1228 120),(R u121 Z2093 121),Z3322⟩,⟨⟨Z550,Z4117,Z550,Z550⟩,Z1517,Z2348,Z3578⟩,⟨(R u80 (R Z824 u76 76) 80),Z1712,(R (R Z2619 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨Z87,Z3965,Z87,Z87⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R Z2164 u122 122),Z3384⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,Z1543,Z2374,Z3641⟩,⟨Z920,Z1756,(R u116 Z2687 116),Z3825⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1969 37),Z3158⟩,⟨⟨(R u12 Z472 12),Z4077,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1367 u59 59),Z2220,Z3465⟩,⟨⟨Z681,(R Z4167 u127 127),Z681,Z681⟩,Z1570,(R u112 Z2417 112),Z3672⟩,⟨Z946,Z1785,Z2753,Z3874⟩⟩,⟨⟨⟨Z180,Z4021,Z180,Z180⟩,Z1182,(R u112 Z2042 112),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z511 u76 76),Z4098,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3521⟩,⟨(R Z749 u16 16),(R u64 Z1621 64),Z2547,Z3724⟩,⟨Z990,(R (R Z1839 u44 44) u52 52),Z2824,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3328⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1524,(R u112 Z2356 112),Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),Z1727,(R u120 (R u116 Z2674 116) 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3969,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2169 u122 122),Z3433⟩,⟨⟨(R Z644 u5 5),Z4149,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1547,Z2394,Z3651⟩,⟨Z927,Z1760,(R u120 (R u116 Z2691 116) 120),Z3840⟩⟩,⟨⟨⟨Z151,Z3995,Z151,Z151⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u64 Z3172 64)⟩,⟨⟨Z476,Z4081,Z476,Z476⟩,(R Z1389 u92 92),Z2251,Z3493⟩,⟨(R Z697 u16 16),Z1577,(R u112 (R u80 Z2465 80) 112),Z3694⟩,⟨Z959,Z1796,(R Z2777 u56 56),Z3880⟩⟩,⟨⟨⟨Z258,Z4026,Z258,Z258⟩,Z1194,Z2050,Z3227⟩,⟨⟨(R u12 Z516 12),(R Z4102 u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1490 85),(R u101 Z2310 101),Z3557⟩,⟨(R u80 Z755 80),(R u80 Z1640 80),(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨(R Z1012 u52 52),(R (R Z1844 u44 44) u52 52),(R u120 Z2839 120),Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
