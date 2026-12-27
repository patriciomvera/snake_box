import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2691592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (lf 11342749833) (lf 56630687899719) (lf 1153045214430625952)) (node (node (lf 3020005381) (lf 1490998) (lf 3020005381) (lf 3020005381)) (lf 62126769446953) (lf 8707854109071898083468) (lf 9150634525732254580904)) (node (node (lf 10256777031044682629126) (lf 123158724870216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9076653868811560468630) (lf 14698586323) (lf 9445818464107209818288)) (node (lf 6510092321) (lf 4228341815) (lf 6510321749) (lf 8255299679))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 118211393151111) (lf 128108474179749)) (node (node (lf 44532435656713) (lf 116558836432926) (lf 44532435656713) (lf 44532435656713)) (lf 106114751733905) (lf 16040714439) (lf 139104396091621)) (node (node (lf 102265185853586) (lf 126458870415456) (lf 102265185853586) (lf 102265185853586)) (lf 136352328220840) (lf 117112082825364) (lf 2056371)) (node (lf 29140078338053) (lf 35738356260913) (lf 1008927827197329612) (lf 141303956119745))) (node (node (node (lf 2617434119) (lf 3277151) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 62128917192777) (lf 7584211023)) (node (lf 414364153214615564) (lf 35738222026805) (lf 999917328870719638) (lf 8389615707)) (node (lf 25841275035655) (lf 12953460897) (lf 52232641437727) (lf 3211529))) (node (node (node (lf 40134925950983) (lf 3342703) (lf 40134925950983) (lf 40134925950983)) (lf 16040452263) (lf 5436448837) (lf 132506789404841)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 132506252353741) (lf 62129856716849)) (node (lf 122606218043535) (lf 139101174472891) (lf 16846135515) (lf 563017030879117372)) (node (lf 127005338427527) (lf 11953940565911115702276) (lf 53332690051105) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (lf 15637749897) (lf 47834057990151) (lf 15504023779)) (node (node (lf 9961593105864873598982) (lf 1753174) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 91882494582086001678942224) (lf 7449747535) (lf 68727060930661)) (node (node (lf 100615985488007) (lf 136352864600136) (lf 100615985488007) (lf 100615985488007)) (lf 12953510057) (lf 14698569875) (lf 1007699)) (node (lf 123705863954577) (lf 4228309023) (lf 68725718556749) (lf 8188182622))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1035941177416278150) (lf 1044961022799544484)) (node (node (lf 7674566190327676371080) (lf 126454441230366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 16040714383) (lf 139104396091565)) (node (node (lf 2214813717) (lf 126459138850916) (lf 2214813717) (lf 2214813717)) (lf 8254906427) (lf 52232641470535) (lf 1126035161941164210)) (node (lf 10773348923201055662084) (lf 292768064666468384) (lf 1826911) (lf 1157561459784024256))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 8560226109437932765320) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 101553310987325458780586000) (lf 13503521126143398363182)) (node (lf 34636831121435) (lf 68723570860085) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 56627600613383) (lf 1613893) (lf 123710025195735) (lf 3162391))) (node (node (node (lf 9740205138888510980100) (lf 1179664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 7315497029) (lf 136905372803301)) (node (node (lf 116558232961156) (lf 138550679928886) (lf 116558232961156) (lf 116558232961156)) (lf 34638307581975) (lf 123709085524113) (lf 62129789599792)) (node (lf 8191210140627843104910) (lf 139100905971885) (lf 14698569883) (lf 141304224768189)) (node (lf 1384489) (lf 117111478853765) (lf 53332622934048) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3326271) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 12027736550504854511622) (lf 59930162520101)) (node (node (lf 113810124972175) (lf 1966192) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 7449862223) (lf 68727060930605)) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (lf 16711688373) (lf 51132995510293) (lf 679987)) (node (lf 123156108132496) (lf 106115691405471) (lf 105181121531399715726983244) (lf 141304224751857))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 40136939708425) (lf 61029808365639)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 62127843434569) (lf 130307497500845)) (node (node (lf 2214764557) (lf 131956831289446) (lf 2214764557) (lf 2214764557)) (lf 12685107355) (lf 51682885648406) (lf 16577781975)) (node (lf 125905424130181) (lf 35738289045536) (lf 6510338135) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 647245) (lf 9076870068535266164902)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988905898004) (lf 132505178595529) (lf 131407143362735)) (node (lf 52231030448159) (lf 68723839311925) (lf 8255152219) (lf 2072701)) (node (lf 10847144907794660253702) (lf 55531042054213) (lf 123710025097375) (lf 3293463))) (node (node (node (lf 92918464454789) (lf 105562780467216) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622097) (lf 14027432133) (lf 136904835899561)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 34088551759894) (lf 1728595) (lf 132507192107217)) (node (lf 2214846481) (lf 35738356244535) (lf 53332555817045) (lf 141304224653501)) (node (lf 26391030841380) (lf 125908377182341) (lf 141302345490653) (lf 3162411)))) (node (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (lf 12483674284) (lf 127008023060679) (lf 55531914428452)) (node (node (lf 927828394321764486) (lf 98966650126366) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030833321) (lf 14966989007) (lf 68726792233005)) (node (node (lf 6107160603) (lf 131955757547606) (lf 6107160603) (lf 6107160603)) (lf 1116998272919437480) (lf 50583239688212) (lf 2023635)) (node (lf 55528357437477) (lf 105015911309471) (lf 123709890928845) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 40136872591368) (lf 60480052543558)) (node (node (lf 5570207763) (lf 116559507521576) (lf 5570207763) (lf 5570207763)) (lf 12282405043) (lf 62127843418185) (lf 1135037413527748780)) (node (node (lf 6241624097) (lf 138554572243056) (lf 6241624097) (lf 6241624097)) (lf 12550824091) (lf 122609976631495) (lf 2039929)) (node (lf 810742502202318980) (lf 17248559295) (lf 6510338079) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 1794253) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 105565330604086) (lf 46732801122323) (lf 46732801122323)) (lf 12685058197) (lf 132505178595473) (lf 131407076245678)) (node (lf 88521357615247) (lf 4094074925) (lf 8255135771) (lf 68727664902236)) (node (lf 127005875314855) (lf 46734412128261) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 756683911430455428) (lf 131951059927056) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672361) (lf 15906480325) (lf 132506789159081)) (node (node (lf 47830836371463) (lf 136352327729216) (lf 47830836371463) (lf 47830836371463)) (lf 12819292311) (lf 6107619411) (lf 132507057660081)) (node (lf 53328528793617) (lf 4362592311) (lf 6241869909) (lf 1153060609606910140)) (node (lf 11342766245) (lf 1630279) (lf 1013431976714698912) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (lf 15637749925) (lf 47833655336967) (lf 1859683)) (node (node (lf 9887797121270329483268) (lf 1572928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695639569) (lf 1695823) (lf 9150666052579047833768)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 12953510069) (lf 14295916691) (lf 9445818464106941382832)) (node (lf 53330676293649) (lf 4228341791) (lf 68725987057741) (lf 8255299647))) (node (node (node (lf 2508919334607006007301) (lf 3293511) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4094009381) (lf 127007486173319) (lf 130307497435301)) (node (node (lf 2951695233922430500872) (lf 117658348077086) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132504104607913) (lf 13893165199) (lf 132507057823949)) (node (node (lf 119857371898002) (lf 131956428636256) (lf 119857371898002) (lf 119857371898002)) (lf 4228358203) (lf 990909030104334484) (lf 1859795)) (node (lf 55528894341157) (lf 35738356260897) (lf 1135030266232520916) (lf 141303419248833))) (node (node (node (lf 4764917767) (lf 3293535) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 837769598330101906) (lf 53331750363153) (lf 7584210991)) (node (lf 414364152811913228) (lf 4362575931) (lf 1108007568553951382) (lf 8389615675)) (node (lf 56628003282983) (lf 17248559281) (lf 6376054815) (lf 3326217))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (lf 16040583343) (lf 6241787981) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 123709085556881) (lf 62129722499121)) (node (lf 7010483411371519295630) (lf 139100906021045) (lf 14832853147) (lf 68726725247036)) (node (lf 127005875298439) (lf 117111747322053) (lf 53332689952801) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 56630687883271) (lf 15436906723)) (node (node (lf 87420906365063) (lf 1835104) (lf 87420906365063) (lf 87420906365063)) (lf 91882494649641645491191824) (lf 6375989319) (lf 62129722662989)) (node (node (lf 118208171532423) (lf 138551887888456) (lf 118208171532423) (lf 118208171532423)) (lf 16711688375) (lf 981902380739747986) (lf 1007667)) (node (lf 123708011454623) (lf 4228243487) (lf 6241820749) (lf 8188182590))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (lf 7315234829) (lf 1035945575865442438) (lf 1062975421309026468)) (node (node (lf 7674638247921714299016) (lf 131951999451166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 8781650092566125265038) (lf 132507057627309)) (node (node (lf 4093911067) (lf 131956697071716) (lf 4093911067) (lf 4093911067)) (lf 8254873627) (lf 52232641470487) (lf 16712130791)) (node (lf 10773348927599370608644) (lf 35738289143856) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 1044945627757707400) (lf 9076870068535266394278)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (lf 32988906012708) (lf 101553901283135817486237712) (lf 132507192058063)) (node (lf 52229017165851) (lf 8389107771) (lf 1794139) (lf 16980598971)) (node (lf 56628540203047) (lf 46734412161093) (lf 123710025195679) (lf 3211543))) (node (node (node (lf 92918464454791) (lf 86871082516496) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622121) (lf 5167947789) (lf 132506789388489)) (node (node (lf 116560313360530) (lf 109964048269376) (lf 116560313360530) (lf 116560313360530)) (lf 34088551858214) (lf 132505178546321) (lf 62129655382064)) (node (lf 8191210140627843072142) (lf 864795044787683500) (lf 16846119067) (lf 139105067180253)) (node (lf 26940786663461) (lf 125907571875973) (lf 436900847076114464) (lf 3260711)))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 113811198713999) (lf 2031736) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783057) (lf 7449731087) (lf 62129722466349)) (node (node (lf 963870385950048390) (lf 136353669906516) (lf 963870385950048390) (lf 963870385950048390)) (lf 16711590057) (lf 50583239802948) (lf 67076786634802)) (node (lf 123158188531870) (lf 106115691372719) (lf 123709890978005) (lf 141304224751841))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (lf 11879686285) (lf 44535120453641) (lf 61029808365607)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 62128917192783) (lf 139104127393965)) (node (node (lf 4093911061) (lf 136354877866086) (lf 4093911061) (lf 4093911061)) (lf 16845873339) (lf 47834259308566) (lf 16577781943)) (node (lf 99517413499013) (lf 35738154827808) (lf 53332690001951) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 745551) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 114912858284177) (lf 131957436235982)) (node (lf 34636696870935) (lf 4362575917) (lf 6376087635) (lf 68727732019293)) (node (lf 10847144912193109417990) (lf 46734143692805) (lf 122610245099679) (lf 3326231))) (node (node (node (lf 110510650499205) (lf 116557896908816) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 14832771277) (lf 128108474212521)) (node (node (lf 47830836371475) (lf 125357211287616) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 5839167571) (lf 132507057856721)) (node (lf 4362346527) (lf 4362592315) (lf 68725987057755) (lf 141304224522429)) (node (lf 22542538801160) (lf 954875284611965060) (lf 123710025212065) (lf 3195179)))) (node (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 118210990497927) (lf 59380406452260)) (node (node (lf 927837191354310790) (lf 100066161770526) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 16040730831) (lf 13429734148748914294828)) (node (node (lf 10404369013426501148690) (lf 136353804124246) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136352328237236) (lf 121510330671253) (lf 2023603)) (node (lf 29139809902597) (lf 105015642808479) (lf 139103322218709) (lf 141304224555201))) (node (node (node (lf 1543577607) (lf 3277139) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 43985364631560) (lf 60480052543526)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 44535388905489) (lf 1957999)) (node (lf 6241624085) (lf 16845856923) (lf 118211661586583) (lf 140754200477928)) (node (lf 1026915284316102788) (lf 12953559217) (lf 6376087639) (lf 3326211))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1794255) (lf 128108608659625)) (node (node (lf 3556941829) (lf 109963377180726) (lf 3556941829) (lf 3556941829)) (lf 12148056213) (lf 123709085556937) (lf 1974385)) (node (lf 105014166282395) (lf 68723570810925) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 127004935774343) (lf 55531042021381) (lf 1004422578034032798) (lf 3195173))) (node (node (node (lf 900812293645844612) (lf 1294366) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416605713) (lf 13758931085) (lf 136904835670185)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 16577454263) (lf 5839151123) (lf 9445818464107210014928)) (node (lf 53330676293663) (lf 4362592303) (lf 8389369947) (lf 1153060609606779068)) (node (lf 11342766217) (lf 47834058006599) (lf 1153045214564941984) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (lf 11879653513) (lf 56629748359175) (lf 6913040483)) (node (node (lf 94567664820356) (lf 1638472) (lf 94567664820356) (lf 94567664820356)) (lf 62126769446929) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 12282405033) (lf 14698602707) (lf 9445818463007429755056)) (node (lf 10625756967207516225552) (lf 34638307647519) (lf 6510321741) (lf 8255168575))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (lf 3020201997) (lf 127008023044231) (lf 1062977070778040516)) (node (node (lf 2951695242168969052172) (lf 123155906297886) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132504104607889) (lf 16040845519) (lf 132507057823917)) (node (node (lf 119859250970779) (lf 136354475212896) (lf 119859250970779) (lf 119859250970779)) (lf 4094124083) (lf 120960574849172) (lf 1859763)) (node (lf 55528894275589) (lf 35738356162593) (lf 1135030266232520908) (lf 1157563659344281792))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 1044949476249747652) (lf 127008828350631)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 62127843385361) (lf 7449927759)) (node (lf 414364153214566412) (lf 68723839311931) (lf 1108003719927611542) (lf 1007707)) (node (lf 30239321546759) (lf 17248559265) (lf 6375989279) (lf 3178765))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 16040452239) (lf 7315529805) (lf 136904835915945)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680279) (lf 132505178579089) (lf 62129789829200)) (node (lf 8191075032088930599054) (lf 139101174472885) (lf 14967070931) (lf 141304224768237)) (node (lf 819750800968704134) (lf 125907840344261) (lf 53332555735073) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (lf 385069) (lf 12027664488512367419398) (lf 1876069)) (node (node (lf 113809185431687) (lf 1867876) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 7449731143) (lf 62129722662957)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 16711606441) (lf 1744981) (lf 811091)) (node (lf 123708011454609) (lf 96111964126363120197550110) (lf 8389369941) (lf 8188051518))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (lf 3984766962290204639244) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 7674638256168252850316) (lf 136350046027806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 1712209) (lf 139104127590605)) (node (node (lf 6241394715) (lf 136354743648356) (lf 6241394715) (lf 6241394715)) (lf 4501284810151336230938) (lf 52232641372183) (lf 16712130775)) (node (lf 125905692598437) (lf 35738289143840) (lf 6510338139) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 1044949476249747592) (lf 8781695141208057757862)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 32988906012692) (lf 101553901350691461298487312) (lf 132507192058031)) (node (lf 34636831121431) (lf 35738221977645) (lf 6376104027) (lf 16846119099)) (node (lf 56628540137479) (lf 55530505183301) (lf 123710025162959) (lf 3227927))) (node (node (node (lf 110510650499207) (lf 92368640737296) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 7315628109) (lf 132506789388457)) (node (node (lf 116560313360516) (lf 116561118134336) (lf 116560313360516) (lf 116560313360516)) (lf 34088551858198) (lf 132506252353681) (lf 132507192107241)) (node (lf 8191210140077751713934) (lf 1135012671898730668) (lf 9224371956933029675162) (lf 139105067180221)) (node (lf 22542605918217) (lf 125908377247941) (lf 53332622835744) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 127007486189767) (lf 59380406698052)) (node (node (lf 96217938911367) (lf 2064508) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607919) (lf 4058707078566841466894) (lf 68726792429645)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 16711688361) (lf 50583239802900) (lf 2056439)) (node (lf 1351717) (lf 106115691372703) (lf 139103322218715) (lf 141304224751809))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 44535120437257) (lf 56631493189671)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 53331750412305) (lf 1080994217999302828)) (node (node (lf 6241394709) (lf 138553901154406) (lf 6241394709) (lf 6241394709)) (lf 12819325083) (lf 51682885550102) (lf 16577650871)) (node (lf 125906229502117) (lf 12953575613) (lf 6510338127) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 181425459019852) (lf 132506789404901)) (node (node (lf 3556941843) (lf 136351522422836) (lf 3556941843) (lf 3556941843)) (lf 103915996995749) (lf 132506252353743) (lf 131957436235950)) (node (lf 3468267126628559306774) (lf 68723839311917) (lf 8255168603) (lf 68727731888189)) (node (lf 96218610196615) (lf 55530236715013) (lf 122609976598687) (lf 3277083))) (node (node (node (lf 110512261111941) (lf 117657408552976) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605737) (lf 15906513101) (lf 136905372803273)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 12282388631) (lf 6107603027) (lf 132507057856689)) (node (lf 6509830175) (lf 35738356211759) (lf 6510321755) (lf 139104127525053)) (node (lf 26391030841352) (lf 1026932878649892996) (lf 141302345474209) (lf 3244331)))) (node (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 127007083520135) (lf 130307766132933)) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 14027448463) (lf 13429788193594314162220)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 136351657132200) (lf 120960574963908) (lf 2056419)) (node (lf 55528894308389) (lf 864796144299262110) (lf 139103322218701) (lf 141303956250849))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 43985364615176) (lf 56631426072614)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 62128917192781) (lf 7584211047)) (node (lf 270233571573268492) (lf 9224227824150620029082) (lf 135804653068439) (lf 2056315)) (node (lf 1368103) (lf 12953559201) (lf 6376087583) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 3285391) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 14631420108) (lf 136905372803303)) (node (node (lf 5704425477) (lf 116560447045686) (lf 5704425477) (lf 5704425477)) (lf 103915996881045) (lf 132505178579145) (lf 62129856946257)) (node (lf 88521357582479) (lf 8389107765) (lf 14967087323) (lf 68727664771132)) (node (lf 100617059360903) (lf 11953868503918762827780) (lf 1843297) (lf 3227941))) (node (node (node (lf 3020038157) (lf 1376296) (lf 3020038157) (lf 3020038157)) (lf 62126769446957) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 47832446984199) (lf 116561655005256) (lf 47832446984199) (lf 47832446984199)) (lf 12282290327) (lf 12470404365078758055954) (lf 9445818464107210014896)) (node (lf 4362346513) (lf 4362592287) (lf 53332555767885) (lf 1139548160517701820)) (node (lf 15637749927) (lf 56630151028807) (lf 9445746397716005126304) (lf 3178801))))) (node (node (node (node (node (lf 141838207991812) (lf 3309875) (lf 141838207991812) (lf 141838207991812)) (lf 15637815465) (lf 56630687948871) (lf 194620404039779)) (node (node (lf 112161729912964) (lf 1736788) (lf 112161729912964) (lf 112161729912964)) (lf 91880723694654925561987088) (lf 6376005711) (lf 1941613)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (lf 16711606453) (lf 14430134419) (lf 1007715)) (node (lf 106113677910161) (lf 4228309039) (lf 8389402717) (lf 7449862207))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 963883583378350214) (lf 1062977070778040484)) (node (node (lf 6493974569610265067656) (lf 125354929586206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 14966972559) (lf 139104396091597)) (node (node (lf 119859250946194) (lf 138553498501216) (lf 119859250946194) (lf 119859250946194)) (lf 4228341811) (lf 1761367) (lf 1728691)) (node (lf 10773132750418941878276) (lf 35738221944865) (lf 1135030266232471756) (lf 1157563658807279808))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 936859236700815496) (lf 131407143297191)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 62128917192721) (lf 7449927727)) (node (lf 1302559) (lf 4094124085) (lf 1108007568553853078) (lf 1007675)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 6241755205) (lf 128108608430249)) (node (node (lf 98966046916740) (lf 131953610063926) (lf 98966046916740) (lf 98966046916740)) (lf 30239992635415) (lf 132506252353737) (lf 62129789829168)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 16846151899) (lf 141304224768221)) (node (lf 1035923583082487942) (lf 125908377215173) (lf 53332622934096) (lf 3211559)))) (node (node (node (node (lf 9798992004) (lf 3309887) (lf 9798992004) (lf 9798992004)) (lf 483373) (lf 12027736546106405347334) (lf 59930162520133)) (node (node (lf 96217938927759) (lf 1884262) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 5302181903) (lf 68727060930637)) (node (node (lf 118209782145159) (lf 123159530176596) (lf 118209782145159) (lf 118209782145159)) (lf 12953493673) (lf 51132995624981) (lf 811059)) (node (lf 105563922088080) (lf 106115691405495) (lf 8389369933) (lf 7382745150))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 44535120453701) (lf 1892455)) (node (node (lf 7674638256168252850312) (lf 138549069316126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 6241345557) (lf 138553766936676) (lf 6241345557) (lf 6241345557)) (lf 12819341499) (lf 51682885648454) (lf 16712130743)) (node (lf 125906229469349) (lf 292768064666468384) (lf 53332690001999) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 1044949476249731208) (lf 9076843046387410583718)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (lf 29140413874196) (lf 123709085573321) (lf 132507191861423)) (node (lf 52229017165847) (lf 4362575925) (lf 6241869907) (lf 138555311210682)) (node (lf 10846928735012546469894) (lf 42336097181701) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688745) (lf 3984911095072614285324) (lf 136904835899593)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 30239925518358) (lf 8855378520966094717072) (lf 141303419363565)) (node (lf 1318945) (lf 1564735) (lf 1810525) (lf 141304224653533)) (node (lf 26940786663433) (lf 125907840311429) (lf 53332488618016) (lf 3326247)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 113812943986823) (lf 59380406698020)) (node (node (lf 113811198828687) (lf 92369580261406) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 14027448519) (lf 68726792429613)) (node (node (lf 3959676955) (lf 123159664394326) (lf 3959676955) (lf 3959676955)) (lf 105565331554472) (lf 46734747664404) (lf 2023651)) (node (lf 29140078370853) (lf 106115691307167) (lf 139103053766869) (lf 141304224686305))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 43985364631620) (lf 61029808136231)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 11289668611578937106450) (lf 53331750395977) (lf 1135039063399170220)) (node (node (lf 4093911053) (lf 136355548954736) (lf 4093911053) (lf 4093911053)) (lf 16845889723) (lf 423386199232135190) (lf 1117028512710705334)) (node (lf 125906229436549) (lf 12953575601) (lf 53332689936415) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1695949) (lf 136904835916005)) (node (node (lf 5704425491) (lf 138550545711156) (lf 5704425491) (lf 5704425491)) (lf 12685058213) (lf 123709085573265) (lf 131957436039342)) (node (lf 88521357615255) (lf 8389140541) (lf 6376087579) (lf 68726792364093)) (node (lf 127005338443943) (lf 55531042086981) (lf 1008928926708973774) (lf 3211553))) (node (node (node (lf 110512261177481) (lf 125353990062096) (lf 110512261177481) (lf 110512261177481)) (lf 26941055115281) (lf 14832738501) (lf 136905372803241)) (node (node (lf 30238650327047) (lf 131954281152576) (lf 30238650327047) (lf 30238650327047)) (lf 12819292327) (lf 5704933395) (lf 141303419347153)) (node (lf 35736342749201) (lf 35738356211743) (lf 68725718605909) (lf 1153060609606910172)) (node (lf 26391030824968) (lf 1026937276964839556) (lf 1153045214564942032) (lf 3260715)))) (node (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 26940249612297) (lf 109961766567966) (lf 26940249612297) (lf 26940249612297)) (lf 132503030833297) (lf 14966972615) (lf 13429788191944442740780)) (node (node (lf 120409073901723) (lf 125359358771296) (lf 120409073901723) (lf 120409073901723)) (lf 136352328237224) (lf 120960574963860) (lf 2056403)) (node (lf 55528088969221) (lf 1581121) (lf 139103053717709) (lf 141303956250817))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 114912455614661) (lf 60480052314150)) (node (node (lf 5570224147) (lf 126455112319016) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 53331750395921) (lf 62129856897103)) (node (lf 414364153214615572) (lf 1548349) (lf 1108007568553951430) (lf 1024123)) (node (lf 30239724216359) (lf 106115557105825) (lf 6376054863) (lf 3178761))) (node (node (node (lf 40133315338247) (lf 3309935) (lf 40133315338247) (lf 40133315338247)) (lf 11745419407) (lf 1679437) (lf 132506789404873)) (node (node (lf 5704687637) (lf 117659958689846) (lf 5704687637) (lf 5704687637)) (lf 846776247694688404) (lf 114912724066449) (lf 62129856946225)) (node (lf 122606352326807) (lf 8389107757) (lf 14832853203) (lf 563017030879117372)) (node (lf 127005875364007) (lf 11953940561512800755716) (lf 53332690051153) (lf 3260709))) (node (node (node (lf 5167521805) (lf 1474612) (lf 5167521805) (lf 5167521805)) (lf 35737416572945) (lf 15906480269) (lf 8855486620552901755048)) (node (node (lf 10256632915856606773254) (lf 117661166649416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015642742935) (lf 14430150867) (lf 8892402629997261095088)) (node (lf 6509830161) (lf 34638576148511) (lf 68725987057749) (lf 1153060608667254972)) (node (lf 11879653541) (lf 43435608825863) (lf 1153045214564843680) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee0b983770759 0x14ba49ec4010a5d 0x1e3249fc4070b5e 0x250e1c489418e7e) (w 0x144a4a2c4f30a61 0x25263ac89478e12 0xbba4a5c7090f19 0x14d24a6c63d0e1e)) (q (w 0x16e44a1494f8802 0xe1c0df82ea92a3 0x1f643fa81a90422 0x1eac3d887ad0f66) (w 0x1c943254953800e 0x1af43c549558e36 0x21c04680aa92af 0xcc1fa408d88ba))) (q (q (w 0x1ddc28e851f0d42 0x4824acc5010e92 0x1c2c176495b8186 0x14c24afc78d12bb) (w 0x1c7c28f49618e22 0xab417649638eee 0x14524b3c0fb12cb 0x1cc4214496989e6)) (q (w 0xb7a4b5c5410a86 0x1c642a3496d8402 0x173420985418a82 0x25be1f485208a8f) (w 0xafc093497181ca 0x21743f549738582 0x235c35088ce8fd7 0x1e4c478497591a6)))) (q (q (q (w 0x1e8447d49778f2a 0x862493c977124e 0x18e21c8c391072e 0x13cc29749798c0a) (w 0x25f6433882892f7 0x224a4bfc70d0c31 0x2606442888d0cde 0x21f44c1c3091105)) (q (w 0x193a4c3c881130b 0xcac08d49898832 0x10642a2432b8ab2 0x262e18a88928ab3) (w 0x1e224c6c87d1106 0x4c167498f8e7e 0x264e2e785429323 0x14bc4cac7090f11))) (q (q (w 0x21f41878882932f 0x266e1f1851c9333 0x1e2a4cec4f30a2d 0x106c2a0499f8e7e) (w 0x268e1bc878c9343 0x1d2c19e49a58e7e 0x26a615682ce934f 0xbaa4d5c0150026)) (q (w 0x1492126c251049a 0x139c300425187c6 0x26be350877e935b 0x1de23dcc7b90fa1) (w 0x1af437447d18e42 0x1fe4422882e9363 0x3a4d9c21108aa 0x38c00749b5818a))))) (q (q (q (q (w 0x123c2498996936f 0x124e1b2877a891f 0x1fea4dcc33f0ef5 0x147a3fdc2110f7a) (w 0x1c3c30c49bb89fe 0x26fe3a58218937b 0x1e3a3e6c8630f99 0x11c422649c18d7a)) (q (w 0x1ef43e949c38896 0x2716353877e8fa7 0x22524e3c6891119 0x1c9c2a249c98afe) (w 0x2736343877e9397 0x1bea4e7c7450f19 0x1c2c3c649d18d42 0x27563a4856c93a7))) (q (q (w 0x145a4ebc59d0bed 0x1fe410849d98e22 0x276e25086d88ff3 0x11724eec4790df5) (w 0x27862ae89df88ee 0x278e2ff8601093e 0x1c0a4f2c6bb0f1d 0x252c29849e78546)) (q (w 0x79410b82c293d3 0x26da4f5c3150622 0x67416849b781ca 0x27be1bc83ac93db) (w 0x1d724f8c2ad0599 0xa416f49f38b0e 0x167c239836d089e 0x117400783e30a4a)))) (q (q (q (w 0x27d639385010a06 0x117415e85610e51 0x147c1f483e3001e 0x85c4db89f50a42) (w 0xc4c18381e50426 0x1cfc3ae49f58622 0x27e639f875a93ef 0x278629089e10a3d)) (q (w 0x27ee10b85670e9d 0x27f61ab858713ed 0xd444fb49ff912a 0x280e18388809403) (w 0x1cf43ae4a0590fe 0xd4417987290b0e 0x281427f88951102 0x28261bc83b0940f))) (q (q (w 0x14744f683ed1119 0x28361bc82ea9417 0x28324b5c9e112d5 0x220443f8a0f855a) (w 0x6f443e81d90626 0xeca508c739131a 0x18a2509c2850306 0x6744468a1587ce)) (q (w 0x27b44464a17832a 0x14940698031142a 0x1ca250cc3e30b3e 0x34c1684a1b8e9a) (w 0x284c4484a1d8a42 0x113c26f84dd10d2 0xd741654a1387c6 0xab4510ca17143f)))))) (q (q (q (q (q (w 0x7ec5094a2390fe 0xd74511898d10fa 0x220a509c87f0e72 0x28963ca8a23941a) (w 0x6f41568a13112a 0x288444a4a1390fe 0x14ba510c34f1432 0x1c2c3ae4a278b62)) (q (w 0x22542c38a211453 0x220c43e834f1432 0x284c440830b061a 0x287250cc73b10fe) (w 0x285c50c800f0a06 0xc34441887d069e 0xf8c50988810616 0x284e43f873b00ae))) (q (q (w 0x27ca50cc7110599 0x1d2444a8a1d86ba 0xd744fb4a218e7a 0x165c516c8951457) (w 0x140443f851f0ade 0x3144f58a22945f 0xaac1798881145e 0x11742808a210e52)) (q (w 0x10544fa887f1426 0x190c02b81bd0e56 0xcc4da49f58c8a 0x28942d2851d0a3e) (w 0x1ca415582f31102 0x289a509c1bd0bba 0x15c1fc8a1309e2 0x1e5444a4a138e76)))) (q (q (q (w 0x28861a7835d1106 0x16c4511c4c10bd9 0x220c517c8910302 0x1cec44287950f22) (w 0x28c44f988949463 0x109c22d8a130e7a 0x1cec51080570a4e 0x284e060800e93e7)) (q (w 0x147428f85430066 0x28c627f85610ace 0x27ac06580c512d5 0x1ca4065c2f3062e) (w 0x284422e81e91462 0x27cc444841f09fe 0x1cac4fa864500ae 0x32a4b5c87f0c86))) (q (q (w 0x28944fd40cb89fe 0x6f444081e5055a 0x281c2cf8a0a93e7 0x27cc170830b1106) (w 0x1cec51089e101a6 0x27860f484ff08ae 0x28944f9c2170e9d 0xbf444081e5055a)) (q (w 0x32c39489e10a86 0x109c50884ff03d2 0x6f44b5845708b2 0x1cec4fa864500ae) (w 0x32e43f86430e56 0x21624b5c17b10f5 0x1b244f0c45512fa 0x27ee0c08a0893eb))))) (q (q (q (q (w 0x2834503c70b1345 0x1e444ff4a0b8b62 0x21f44fd82811122 0xc441898a051106) (w 0x1cac39d80cb058a 0xd3c1d940cb8c86 0x28461be83b093f7 0x21a2510c0fb10f5)) (q (w 0x218c3d84a2580ce 0x28ce00387f51463 0x1894314823b0d6d 0xd8c1b48218946b) (w 0x1c518882a946f 0xfc451a4a3188aa 0x28ee15682ca9473 0x185a51ec8631055))) (q (q (w 0xf442894a3f8e0e 0x290e2798a269483 0x291606583f9110e 0x1892523c16f015d) (w 0x1ab43134a498d5a 0x293638782ea9497 0x17ba527c2ad05d5 0x130444185810302)) (q (w 0x1e5406588871122 0x67430c4a518f22 0x1eee3de87ba94a7 0x1e9a3dec2bd01a1) (w 0x28044414a55862a 0x177452a4a578f3e 0x15fc189887f14ae 0x185252ac887112a)))) (q (q (q (w 0x29662898a578e1a 0x86252ac0cb14a9 0xafc3944a5b846e 0x297e1ab875c94bb) (w 0x220c06588870afe 0x294444a873f0f3e 0x298e1ab83aa94c3 0x29962ee839f0f4d)) (q (w 0x299e394856b0e9d 0x5ac064853b13d6 0x17ba4f5c05702d2 0x254443d89eb02de) (w 0x77c4408a651106 0x1cac10b825f04ba 0x22542bf88890c8a 0x224426080cb110e))) (q (q (w 0x19165228a5114c2 0x7942ee830b0f4d 0x295402b8a610c8a 0x1cc227464594a2) (w 0x29160c085e893d7 0x1cf43c64a518b62 0x29860ce81f094ab 0x221420c8a431111)) (q (w 0xfe406588870c8a 0x16a42bf8a448c8b 0x1e7c3c88883112a 0x290e32280cb110e) (w 0x179a522c73f0eb1 0x19142d48a658982 0x14ba521ca431122 0x222427986450b52))))))) (q (q (q (q (q (q (w 0x221c52188850832 0x221c2c083f90196 0x1d2439440cb8196 0x290e06f85148c8b) (w 0x1cac39d4a698b02 0x32e065864314d7 0x186a536c3890f19 0x76443e4a6f833a)) (q (w 0x29ce1a8875c94e3 0x1ae438182350df5 0xd441d94a758df6 0x29e6348875a94ef) (w 0x7d253dc5870bd1 0x1b7c3ad4a7d8502 0x2a0626385ec94ff 0x1ec63d987b1000d))) (q (q (w 0x1ece16787110a29 0x2a0e12e8257078d 0x228a542c3d10871 0xbc2451c5b10b72) (w 0x141450d4a8781de 0x2a263fd88609437 0x1462545c4690eb1 0x75c10c4a8d81a6)) (q (w 0x2a461b7878a951f 0x842549c4c10875 0x130421b4a339466 0x1fd63fa8210952b) (w 0x115254bc7070c29 0x1c243ae482b9056 0x10da54dc5131533 0xa045304a9d87a2)))) (q (q (q (w 0x2a863578626953f 0x17a2551c34f13d9 0x15f42894aa58b02 0x1eb43d58006954f) (w 0x1eb62c085148f57 0xcf2554c0ef0a69 0x8fc1b54aab857e 0x1b241b98a88955b)) (q (w 0x2abe3c4878d04a6 0x147a558c2ad05dd 0x18a2559c0d30ade 0x1a243ac4ab587e2) (w 0x2ae651482cc956f 0x1ca255dc5b11175 0x1d7a55ec5030582 0x2afe343875f8e7e))) (q (q (w 0xd74560c0df0599 0x2b1606181649587 0x1b22563c1750bd1 0x13fc2a14a899512) (w 0xcec19c87289593 0x1a441ad875a8673 0x11544be883e8677 0x25f6384852e907f)) (q (w 0x289a565c339024d 0x173c2fc4acd8e1a 0x2b461e48524959f 0x1482569c029089d) (w 0xdf43c64ad589fe 0x16343ae4ad78b86 0x1c3c30b4ad986ba 0x25a256ec2cf15b7))))) (q (q (q (q (w 0x2b8606f8adf8b1a 0x2b8e299870d0c71 0x2ba572c58d0a29 0x1af43c44ae7811e) (w 0x45c08c89b295d3 0x84c10a839c95d7 0x195c304864e873b 0xcbc1b64aed8e56)) (q (w 0x2bc62e6853e95df 0x2bce28285c90a7d 0x41c57ac5070a89 0x1c1c3ac4af78e6a) (w 0x2bee25086d695f3 0x2bf636286c71365 0x192a57fc70d0c79 0x71c31f4b018c12))) (q (q (w 0x250a582c6bd1607 0x1af431c4b078b86 0x2c2e35e86e69613 0x2242586c7070c71) (w 0x136c3004b0f8d7a 0x1de2589c59d1623 0x13542ff4b158d0e 0x2c662e785fe962f)) (q (w 0x2c6e26a85cd0bfd 0x194a58ec6890eb5 0x15bc2924b1f87f2 0x2c8e04782669643) (w 0x27da592caff0a65 0xfe431e4b278b1a 0x2cae1e486189653 0x1132596c6bb0c91)))) (q (q (q (w 0x14c0f24b2f80f2 0x1de212ec25d05fe 0x12c32742ff8d42 0x2cce35e898e9663) (w 0x180259ac4c50879 0x139c3814b3788ea 0x1eec0034b398cd6 0x51403e8aea8f77)) (q (w 0x150203ec171027e 0x19c21e41718b92 0x2cee302863a95d7 0xea259ec41d0899) (w 0x9fc43c43a986fa 0xccc39448798502 0x2d06302863c967f 0x1cf43be4b438802))) (q (q (w 0xa0c4484b458d0e 0x100431f4b4790d2 0x197c2264b498d7a 0x13c0534b4b89ce) (w 0x13144344b4d8092 0x2d462cd851e969f 0x2d4e35183e50c49 0x2d561b383610431)) (q (w 0x1922596c3f91659 0xa0c47b4b578c12 0x1cfc56b487190e2 0x2d6e30e877696b3) (w 0x205a5a5c41d1695 0x28f61ef8455147a 0x1ddc5aec71d0c55 0x2d862e1894096bf)))))) (q (q (q (q (q (w 0x123a5b1c72d0e75 0x1edc003448f8b7e 0x1ebe3d780068f6f 0x842003c7b5000d) (w 0x1fcc10847b58fe2 0x8463fb82108fe3 0xada3f9c805056d 0x202415b47f7900e)) (q (w 0x20164138454856f 0x1152403c82908a9 0x20bc22a4809905a 0x11564188454904f) (w 0x13f2414c83909f9 0x212c30344fd9076 0x20be4278606905b 0x181a418c8490c0d))) (q (q (w 0x211c3034839909a 0x1f2643287c88c0f 0x20723f2c8650fc9 0x21943da481d90ca) (w 0x201643288048f6b 0x1f6a303c8650c0d 0x219c3d747db90ce 0x1fc643387f08f5f)) (q (w 0x20c2403c867100d 0x218c3ee483190ce 0x1fa643187e88fbb 0x208240bc863102d) (w 0x218c414482190c6 0x20b6431882c9053 0x1a3efc85d0fbd 0x2174108400790ba)))) (q (q (q (w 0x202642e88088423 0x208a40cc8451031 0x21144214823908a 0x1ede42287b69077) (w 0x2042413c845104d 0x204c3f148119026 0x1fbe40987ee8fc7 0x200a3e1c8130f85)) (q (w 0x204c15b48039026 0x204e22c8958856f 0x2b72046c0090119 0x1a1c3154843833a) (w 0x26f416548458ec6 0xfa40074847833a 0x147c29285031093 0xabc519484b8b36))) (q (q (w 0xb340cd884d8562 0xf9c227484f85a2 0xb2a42ec4e70cd6 0x1ccc327486395b6) (w 0x1dea433c1d910cb 0x1c7c4acc6b5047e 0x258c28f852508f2 0xe244b34adb8b36)) (q (w 0x13c41e4852092cf 0x2d961be83ac95bb 0x2d9e27386790899 0x26ca5b4c34f16c9) (w 0x185c30c822108d2 0x232420088d096d7 0x13ec20187b096db 0x23425b7c5310a6a))))) (q (q (q (q (w 0xec25b8c8d30d7a 0x25643bb4b73850a 0x2dd626a85f692b3 0x1baa5bbc3c90c29) (w 0x6741654b79898a 0x2df61e4852296f7 0x2dfe58e870b16f5 0x194c5c0c6bb0f15)) (q (w 0x185a5c1c71d0e7a 0x13d45184af995f2 0x130421e4b8589ee 0x2e2611d86b4970f) (w 0x26fa5c5c9d90599 0x26fe3bf877b046a 0x2e360e181c91465 0x7c25c7c6bb0dcd))) (q (q (w 0x2e4e0ca8b91837a 0x2e5614d82930431 0x181435e81c70c75 0x2e662d689ce972f) (w 0x2e6e25984bd08a9 0x15125cec7210ef9 0x71c59d4b9f8e3e 0x2e8e14083b29743)) (q (w 0x2e96283810501a1 0x2e9e41388550d3d 0x144a5d4c2b505d9 0x16b42f44bab8ae2) (w 0x27322b8c571175b 0x11f435a4baf8ade 0x1c441764bb18ef2 0x2ed630787129767)))) (q (q (q (w 0x2eb25dbc74b0ef5 0x2ee65cd8bad8aea 0x1e325ddc47b010d 0x2ef62a1873d0b52) (w 0x1e3a5dfc1c70c79 0x2f0e1c48bc18b72 0x266a5e2c417088d 0x18145844bc78b3e)) (q (w 0x2d165a287889793 0x1c2c1754bcb8dca 0x2f3e0e282ee979b 0xe325e8c6870dc9) (w 0x12f42f74bd38e8e 0xe0c3c64bd58b02 0x2f6635e86e497af 0x18524d0c10b1341))) (q (q (w 0x1cfc58e4bdb8d12 0x2f7e1b783c697bb 0xd2c5f0c7430eb9 0x2f963488a4497c7) (w 0x1e2a5f3c6891489 0x1e3a5f4c2470492 0x1c025f5c2470492 0xae418f4bed8d76)) (q (w 0x214434e4bef85be 0x2fce1108bf1900a 0x91c1228bcd17d1 0x1ff63da87fc979b) (w 0x7c30d428b8516 0x2fde402883297eb 0xe041754bf98996 0x1cc420c853e97f7)))))))) (q (q (q (q (q (q (q (w 0x2ffe110869c97fb 0x206a5fdc2b317f5 0x300600f83dd0f76 0x18f2601c39b1645) (w 0x9141784c058e1e 0x91c1754c07848e 0x1a541eb8a589813 0x303632f86fe9817)) (q (w 0xb7a607c0430c79 0x181430b4c1186ca 0x305624886389827 0x1852607c041181d) (w 0x67c5fa4c178c0a 0x3066257882a97eb 0x306e233846d0c35 0x1dea60ec6a90721))) (q (q (w 0x308616f8c1f8e42 0x1fec42b4c2386ca 0x1e325ffcbff184b 0x30a61b98c278e8e) (w 0x1852615c70f0c29 0x10643244c2d88da 0x30c63028c0e985f 0x1dda619c4ff0a45)) (q (w 0x12243c44c358d0e 0x30e62da85ed186f 0x1c4a61dc3730759 0x1d6a308c7530c22) (w 0xd40074753952e 0x30fe3ab861a987b 0x6ea620c6050e25 0x740f94c438d52)))) (q (q (q (w 0x311e1e48c32988b 0x1e322acc4ff0ab1 0x3bc2a04c4986de 0x313608683009897) (w 0xeca627c5a90a81 0x65430d4c5186ae 0x11842328a5898a7 0x313e1fc8c4e98ab)) (q (w 0x216c3644c5781de 0x316e3a3878a98b3 0x317629084770b49 0x12aa548c6bb1521) (w 0x24426c86cb083e 0x6f41804c5f8baa 0x11944a44c6181de 0x215434d4c6388c2))) (q (q (w 0x319e1148c65904e 0x30761e38c1d0e09 0x1fe261dc3451875 0x192a634c26b04ea) (w 0x1512635c6cd03be 0x31b639a841b021e 0x144a637cc291365 0x281c1764c7189ea)) (q (w 0x31ce3028618940f 0x31d61528187078d 0xa9427581871839 0x123431e4c1d8f32) (w 0x31de0e386051742 0x1e225fec4ff17f9 0xfe42a04c798d76 0x98410c4c7b81de))))) (q (q (q (q (w 0x1c743a5864f0c92 0x31f63bf877b0d52 0xfd263fc4190899 0x320628f852108ee) (w 0x1692641c00b01c6 0x1d2c3bc4c8588b6 0x32262448bf8990f 0x28dc645c6a90ef1)) (q (w 0x277c2904c8d8432 0x2ca42a449df8a3e 0x16d42d688269653 0x16d42d6882a991f) (w 0x2eae27a8baa9923 0x324e14e82950431 0x32562a487230c9d 0x185264bc41308b9))) (q (q (w 0x13fc4b84c9988c2 0x32763a087589937 0x792503c379140d 0x327e327864904c2) (w 0x3286226802b0889 0x2f02651c3f70889 0x38c2904bc186fa 0x329e0e381f0994b)) (q (w 0x1d3a543ca870a81 0x7ac3734ca98ac2 0x1502655c6171676 0x3a656c41b021e) (w 0x23c0564caf8a0e 0x32ce28d82de9963 0x32ae30286bd1955 0x305265ac49b0dad)))) (q (q (q (w 0x11e41fa4c1587fa 0x32e6022840c996f 0xdd465dc1cb05d5 0x32fe0e682ee997b) (w 0x330624484850c71 0x330e05780250159 0x1d6a2dbc5b70bd9 0xcdc3a74cc586a2)) (q (w 0x169c22c85a2998f 0x169e1f381ba8b47 0x332600387cf01fd 0x21a665c0fd03a1) (w 0x9605680af004a 0x17fa043c1811549 0x333e2e88ccd899e 0x2bda668c49f0855))) (q (q (w 0x1e5c3bb4cd38832 0xa143438b7899ab 0x33662cd852499af 0x225a66dc6a10eed) (w 0x1245984cdd96c2 0x337e38485309663 0x79a670c6870c29 0x338e02b82610c8e)) (q (w 0x33962a1849f0851 0x339e39685070a8a 0x33a635f83fd0c71 0x2512675c3d10a31) (w 0xfa42d34ced81f6 0x1eac40a83de8b4f 0x33c6357877c99df 0x123436187471365)))))) (q (q (q (q (q (w 0x33ce297878f0f1a 0x24f267ac5010a45 0x6d43134cf795fe 0x32c3254cf98d4a) (w 0x16cc2f640cb8c92 0x182431345b382f6 0x195c304862499f7 0x40c084800e99fb)) (q (w 0x340627f854499ff 0x2bb22d3c5a70a49 0x18240654d0383c6 0x1e22682c72b0cae) (w 0x123c24a4d078d82 0x125636083fb091f 0x14725edc60517b5 0xf9c28e4d0989fe))) (q (q (w 0x34362cd877e9a17 0x1de2687c4e70e09 0xf142fc4d11946e 0xf162e684cf0bee) (w 0x1452689c4e70bfd 0x1ca268ac54d0aa6 0xde41764d178c12 0x346e1a88b7e9a33)) (q (w 0x347628e80330a3d 0x163468fc35713ed 0x29fe53f878a9a43 0x5aa691c5b1010d) (w 0x37c4ce4d2584ca 0x34a627385f69a4f 0xd3c695c18113dd 0x1e5c27685fc9a5b)))) (q (q (q (w 0x34c620a86489a5f 0x34ce2e684cf0bf1 0x10da69ac731185d 0x1cc42a24d37895a) (w 0x34ee11d81b89a73 0x148a69ec0df0a2d 0xf9c2904d3f8c46 0x350e20c844a9a83)) (q (w 0x1a9c651cca11945 0x18b26a2cd0f09ce 0x135c2ff4d4787ce 0x150c24f85449a93) (w 0x353639685429a97 0x14826a7c66314d5 0x147a6a8c51f08ee 0x9fc1d84c5d98ba))) (q (q (w 0x355615687129aa7 0x355e395865d0e75 0x150a6acc65714d5 0x1ad26adc53f00aa) (w 0x10842a04d5d88f2 0x13fc6ad4d5f8216 0x129436b4d618e5a 0x358e327864903c2)) (q (w 0x150424c850508b9 0x1cb422689c30a8a 0x1522024c04900a6 0x1e7439d49c38216) (w 0x1a843134d658e5a 0x35a6331873a9acf 0x17da6b5c2d70c4d 0x1cea6b6c4ad0b52))))) (q (q (q (q (w 0x258c66c87190c3a 0x1a8435383f49adf 0x282e0e38a0a9ae3 0x2f1a6b9c34f0599) (w 0x10842a44d7589fe 0x1d2c2b581269aef 0x35ee1ae82cc9af3 0xb7a6bec4ad0bcd)) (q (w 0x5f41d842038406 0x36063cd85fa9aff 0x360e38a871f1ab5 0x27c259bcb370efd) (w 0x173c4d04d85869e 0x35ee1568d7a9b0f 0x267a6c4c5a91285 0x36361c48d8b8d7a))) (q (q (w 0x14926c7c2a30e09 0x1a846434d9187ce 0x364e12086b6990f 0x18a26cac5031a81) (w 0x17442fc4d978c12 0x27562e489d49b33 0xddc6cdc1730761 0x36763cd849286ef)) (q (w 0x3a6cfc3790755 0x1c7c3bb4da19ab6 0x11c423a851d1b47 0x29e61aa8a789b4b) (w 0x1ada6d3c2ad1a31 0x1cfc56c4da9847e 0x36ae14086e895b3 0x193a6d6c36f02cd)))) (q (q (q (w 0x10643968c9f0092 0x1f3408040498cc6 0x36c630480489b5f 0x19ac6d9c3e70889) (w 0x1bf26dac41309a2 0x6044fd4db78d9e 0x36ee0f486809b73 0xeb26dec4150899)) (q (w 0x12642234dbf8302 0x370e1f38d089b83 0x18926e2c5050a85 0x96c36c4dc78e46) (w 0x18a469d86249b93 0x113a6e5c7231a77 0x1a1c3754dcd89ce 0x1e5c4d74dcf8efa))) (q (q (w 0x374e39a83009ba3 0x375630a856f1869 0x17626ebc59b0a39 0x16a42fc4dd988b2) (w 0x2da60b98b689bb7 0x74a6eec56f0ef9 0x1cc2234ddf8fd2 0x328423c83f69bc3)) (q (w 0x10946574de3888a 0x379639885410a86 0x14ca6f3c25b0dad 0x12c2154de989e6) (w 0x37ae222844f0942 0x37b6019851b07ed 0x37be236854d08a9 0x29722acc7310ab1))))))) (q (q (q (q (q (q (w 0xe1c4d94a5d8e66 0xd40dc4df18702 0x37d631282371be7 0x93c0e74df78c4e) (w 0x219a6fcc6390c7a 0x119c21b4dfb8c12 0x37f634784b90eb2 0x37fe06c80e10f75)) (q (w 0x1ef2700c57f1535 0x2b12701c50301c6 0x14144ea4ac58182 0x33c410c49d58b2a) (w 0x38161cd8399146e 0x117219ac335024d 0x862703c4cf09b6 0x1dec3bb823f065e))) (q (q (w 0x31416982c29c13 0x213642682cc85a7 0x1d72705c73f1439 0x846644e0d86b6) (w 0xb3416882ad0562 0x1ac43154e0f8a22 0x37ee32d8dfa9c23 0x1c8c709c5991335)) (q (w 0xb2c11387629c2b 0x114299476386b6 0x103a70bc0fd05de 0xd3c1d64e19890a) (w 0xd5c0b983ac9c37 0x387e1e886189c3b 0x148a710c17316c9 0x77c5804b2b9656)))) (q (q (q (w 0x388e34386169603 0x14c2712c581158d 0xd5c3ad4995932a 0x38a60da8aa09c4f) (w 0x2e6a715c4ff1a81 0xcfc3be4e2d8fa6 0x18246174e2f8d0e 0x38c62348436985f)) (q (w 0x2ba2719c47907e5 0x16c45744e358b52 0x16c43c44e378e7e 0x12842134e398e7e) (w 0xf9c2914e3b8c96 0x38ee71d88669c7b 0x38fe0ed841d0c9d 0x1152720c4750c49))) (q (q (w 0xcfc4e64e439022 0x11fc12086b49c8b 0x39262d885e69c8f 0x2b42725c71f0a45) (w 0x4e42f34e4d81a6 0xa3e1478ae69c9f 0x289a573c4990c01 0x394661c84850e12)) (q (w 0x17b2580c7331601 0xcfc5d74e53895a 0x395601a83f2975f 0x395e35384e10e09) (w 0x2d4259bc59d166d 0x4cc2f44e5989fe 0x11fc6c94e5b8276 0x37b623b8dec9b27))))) (q (q (q (q (w 0x32a6a6c4ff1a99 0x11cc6d240cb8e56 0x264e39689929b4b 0x204a72ec72b1a2d) (w 0x162460548138b2e 0x339e0068ce69817 0x32125c1c7151705 0x16fc24a4c8588ae)) (q (w 0x35163cb8d44892b 0x3ae075800b01d9 0x3b632687170ca1 0x3152326c5031905) (w 0x1624631465188c6 0x1256258849498ab 0x26a257ac0c115e9 0x18145294c63833a))) (q (q (w 0x308438f8d3e94a7 0x2212641c77b0efe 0x2ebc5374a25944a 0x28ca5d7c8471482) (w 0x91c19180b5181e 0xbbc0f882cf0596 0x34fe0e382ad149e 0x34fc0f8821f0595)) (q (w 0xab44c881c7055a 0x264630281c703e6 0xb943dd882f0e25 0x2504201840101ea) (w 0xb3a69fc52f0a62 0xa7c3824e5f834a 0x13cc5204e618d52 0x399623c877e9cc7)))) (q (q (q (w 0x3952733c4e90c01 0x293431d4e6988ee 0x39ae1248247149b 0x354401a862107e9) (w 0x39be20086389cdb 0x13c45be4e718c0a 0x39d629784371ce7 0x39de35483690efd)) (q (w 0x14ca73cc70d0a29 0x1a2c30a4e7b8802 0x147a73ec70d079a 0x15dc2894e7f936e) (w 0x3a063dd8cef08aa 0x3a0e07a82b505dd 0x3a162c48a8b0a25 0xfec4bd84870875))) (q (q (w 0x3a2610e81aa9d0f 0x3a2e2c384c30bdd 0x27a2746c1751445 0x3a3e07d85c30712) (w 0x21aa51fca3f1639 0x17ea435c17502fe 0x93c3744ae795ce 0x1c246834e91848a)) (q (w 0x1ba41108ba69d27 0x154c27e4e958dca 0xbac020810089fb 0x12c2a0455385da) (w 0x1a344d94e97808e 0x3a6630c861708d2 0x3a6e398841915e5 0x3a761c480fb05e1)))))) (q (q (q (q (q (w 0x1e226f0c3e91bc1 0x59274fc7450b76 0x25743c54ea18312 0x3a96412840e9d47) (w 0x3a9e2dd85bf1365 0x3aa64ac86af0eed 0x17a2755c7230a45 0x1cea756c5ed08c6)) (q (w 0x3ac63968eaf8f22 0x3ace3db87ed03a1 0xeb2617c659185d 0x26ca75ac37d02f6) (w 0x14c275bcbf904f6 0x196c3254eb981f2 0x21a275dc60903b2 0x8bc37f4ebd80ee))) (q (q (w 0x1eac3df4ebf8476 0x6a43db87e08f7f 0x1fd43f481ce9d83 0x3b162df878e9d87) (w 0x1bea763c4c10dd1 0x31a2764c6a709ba 0x3b2e1d683b306e2 0x18ea53dc18114f5)) (q (w 0x293a766c2ef0e1e 0x150a767c1cb070e 0x3b462838735020e 0x3992769c6a10e09) (w 0x1d242d04e6588ee 0xb3a76ac7790efe 0x318c4404ed7833a 0x224c441830b131a)))) (q (q (q (w 0x3b6e39087769db3 0x2d3e4488b4f1109 0x49a76eca8f01d9 0x3b0276fc0cf0ad2) (w 0x3b0616582cd003a 0x8d611f8235078d 0x1b043c484870dc9 0x145c164861a9dc3)) (q (w 0xfec2974ee387a2 0x85c1b54ee58b7e 0x68c1654ee78426 0x3bae12486c89dd3) (w 0x1634776c0df1571 0x2b061a78ac09ddf 0x111a778c3cb1461 0xfa42928ef3804e))) (q (q (w 0x2c7e0de8b1e9deb 0x192a77bc19d0f65 0x1ccc75d4ef9837a 0x3bf602584269df7) (w 0x103a77fc19d03ed 0x270a780c82b1042 0x18cc17549c3884a 0x3c0e2798a428c67)) (q (w 0x3b1a782c1c7149d 0x3f45184f078d7a 0x17ba785c0f51e13 0x1a444d94f0d8b02) (w 0x3c460e381f49e1f 0x5aa789c54d1365 0x3240934f1580a6 0x1eec7524f1782d2))))) (q (q (q (q (w 0xc041fc8aa89d4b 0x3c6639986531553 0x1b9a78dc03307e5 0x37cc3124f1d8d12) (w 0x34c4f84f1f8c4e 0x3c8e07a85309e43 0x2842792c56f0bdd 0x30c0074f2782e6)) (q (w 0x162c4154f298066 0xbaa795c7b10af2 0x13fc6eb4f2d93a6 0x3cc627f8d1c9e5f) (w 0x7fc16f4f338b36 0x3cde29682f09e6b 0x185a0d3c01d034d 0x26ca79cc2230452))) (q (q (w 0x252c49e4f3b84a6 0x3cfe0e38a609e7b 0x30160e38c051419 0x294a7a0c7bb1049) (w 0x66c0fb4f4387a2 0x33de2008cf69e8b 0x2c923dfc7bf00d1 0x1fd2592c40b01fa)) (q (w 0x15dc3ac4f478fba 0x3cdc7964f498e82 0x3cde0e38379180a 0xeca7a5c0570851) (w 0x6746094f4d8592 0x283a7a8c6891e9f 0xde46c54f53838e 0x3d5e3db87ec9eab)))) (q (q (q (w 0x2dfa7acc19505a1 0x10045e44f5b86ba 0x24f43868e6e9ebb 0x3d862608e489ebf) (w 0x3d8e346868b1365 0x145a028c0510851 0xc40dc4f6587a2 0x3da615782ca9ecf)) (q (w 0x3dae2da86c50f11 0x3db61e8857718e1 0x100427c85bb0a5d 0x3dc631b81f29edf) (w 0x3dce0cc827503ed 0x18625fbcbf70999 0x2d027bac19f07b6 0x316a7bbc1c90816))) (q (q (w 0x3a4c2974f7986e6 0x16343ac4f7b890a 0x121c36086e89efb 0x3e0612581f49eff) (w 0x1fd47c1c1c50f61 0x3e1e14083aa9f0b 0x3e263a0854d0eb1 0x3e2e3a183490eb5)) (q (w 0x1b0c3fa4f8d9366 0x3e4610f89b29f1f 0x1b927c9c27d0755 0xcb27cac6e90442) (w 0x10da7cbc747055e 0x15f42f74f99879a 0x3e763f887e69f37 0x1a3c3ac84630dc9))))))))) (q (q (q (q (q (q (q (q (w 0x3e767ce81d09f3f 0x3e861bd83730ff1 0x281a7d1cb0d12ad 0x14ba503c5c301f6) (w 0x3a127d2c70d0f0e 0x1ccc1804fa789e6 0xb440cb884e9f53 0x3eb609a83ac9f57)) (q (w 0x18fa7d7c48d08a9 0x1c1c31d4fb1837a 0x3ed635e8ae91f67 0x17b27dbc4891365) (w 0x71c67b4bb99772 0x3eee09a89f09f73 0x1ec27dec1750bd9 0x7345924fbf81fa))) (q (q (w 0x92c129863a9f83 0x293c0f582ca9f87 0x1c3e74fc58756 0xf4c28c4fc78aa6) (w 0x3f2e11486ea9f93 0x354a4bfc3d112fd 0x1c445344fcd8306 0x3843d84fcf9582)) (q (w 0xec409c83aa9fa3 0xfc02281f49fa7 0x15e44034fd5881e 0x13cc2978fd5103e) (w 0x13243c38d7e9faf 0x3f5c68a88051066 0xa0437386eb0912 0x13cc28a851708ce)))) (q (q (q (w 0xecc1a98fa09aff 0x19443468ea69faf 0xdec3c386e90dce 0x67c0fb4fd986e6) (w 0x4cc1d54fdb8026 0x122c2994fdd8762 0x3f861408fdc9fbf 0x144a7f1c0fd0f75)) (q (w 0x263a616c3d7185a 0x16fc2978fe5891a 0x3f5e7eb83b09fcf 0x14ba7f2c48b1fc9) (w 0x3bac62d4fe99c32 0x1fd47f5cfa10b7e 0x3fbe3a0875c9fdb 0xa047f54ff18aee))) (q (q (w 0x1a5c3ad4feb98d2 0x3fd61eb85129fe7 0x23ea193c3270fed 0x74a7fbc8e90606) (w 0x3fe60f981f7048a 0x29127fdc04503e5 0x83c3fb4ffd8c26 0x1cf43c44fff8356)) (q (w 0x1e5c76950018efa 0x1d0c3ad4ed38cd6 0x40162348a44a007 0x6ac0fa820d03a5) (w 0x1e2a803cff91d12 0x40260f987470c6e 0x401a805c3790f15 0x1ebc3db87e70fc2))))) (q (q (q (q (w 0x11541e58ea4a01b 0x3cdc17881c5201f 0x14cc24585bb06f2 0x3a240fa501189e6) (w 0x10c4677501383e6 0x31a47eb5015802e 0x1e3a80ccc29202f 0x18dc7fc501b8c6e)) (q (w 0x263c24689b2a03b 0x3fae13a8feaa03f 0x16fc39f8fa708a9 0x1fbc80e50218b76) (w 0x40760f984551d2a 0x408e1a681a305a1 0x1e343c785511f5d 0xc027d7c7b71f42))) (q (q (w 0xf1c38a89bf1506 0x407a812c79b0ef6 0x407e4c7894104a6 0x1a41d58f731f41) (w 0x31a480c817d0272 0x30a422a88270f86 0x1e5c6bf88909ee7 0x15bc800877b0d0e)) (q (w 0x13cc28b83d10a2a 0x35fe3c4873d1116 0x22040ef82b91f51 0xdbc6bf8379146e) (w 0x12342038ec5111e 0x119c07788951ee6 0x251429780430a2a 0x13cc28b83d107b6)))) (q (q (q (w 0x3b161aa8ff29aff 0x30a46bf873f203e 0x119c297887f1106 0x35fe27985150a2e) (w 0x208405e8c41081d 0x123422a882b0f76 0x3106021898f0e7e 0x13cc28a85791afd)) (q (w 0x3dce676887a9aff 0x11127d4c1eb1675 0x1fe27f9c65f09ce 0x66436390278566) (w 0x18146098ba10e26 0x11743538890a053 0x3864241848d0dca 0x1edc40f90291d4a))) (q (q (w 0x1a1c44080f50f5e 0x1dfc39e87490606 0x22543cd83651b3a 0x40ae021887f1116) (w 0xf6c279852f128a 0x15dc620502d87a2 0x14bc4a28d7f205a 0xf6c28a84670ade)) (q (w 0x3106279851707a2 0x3a7c20786310e25 0x1a2229c4530aa2 0x101c80c900702fa) (w 0x1f8c3e18453147a 0x206c40c87e5103a 0x33bc1ef80bd102a 0x114e297804308ce)))))) (q (q (q (q (q (w 0x1c4c80987e3105d 0x332432980bd037a 0x154474f8ad70d76 0x1f643f490068c63) (w 0x1ccc31888051056 0x10c4200888f0c12 0x119c440845307f6 0x2234297804307f2)) (q (w 0x1544743882a88a7 0x268c3d8901519de 0x10c233845301ea 0x114e4a284f30a5e) (w 0x18c6350866b0e09 0x21a444884e91da5 0x7dc134827f0502 0xf4c00b8021110a))) (q (q (w 0x2234445889508a6 0x7c431b81d288a7 0x1d6c22a82270fde 0x83413a8355091a) (w 0x407c4c789a50e7e 0x119c61484530aee 0x2514279852f0086 0x114e27985150a2e)) (q (w 0x2a0c440818b1ee5 0x223c35d86530606 0x224410c8ae90f12 0x1d2c3bf89af0d5e) (w 0x1e6c38a871d0e7a 0x14bc1fc83651b3a 0x34fc80347e589e6 0x1cfc51e84310802)))) (q (q (q (w 0x34fe22a87ef0fc6 0x5c0108f711e01 0x263c2468d3f07a6 0x15bc3f288950aee) (w 0x13cc297804308ce 0x220c446887f128a 0x145428b888b08a6 0x1fbc803445389e6)) (q (w 0x34fe303882f0fb2 0x400a4f2c9e501d9 0xfec5184d7f868a 0xa0c2644e8787a6) (w 0x33ca769c1f7203a 0x31042294cf384f2 0x31063dd8fae88a7 0x3dc620381c31365))) (q (q (w 0x114a6efcddf0fe9 0x114e27985150b02 0x314a7b9c1e30c9d 0x30863bf8c210d0e) (w 0x3112629c0dd1e55 0x2d946644c458026 0x2d419f80dd026a 0x1a347ed8c409e57)) (q (w 0x224460d861b0502 0x30845f78797032a 0x34c39c888b1e56 0x10c05a85110ade) (w 0x33241be8fdc9f5f 0x13cc7d7852e9fb7 0x3ebe4418453128a 0x3dd430c81991881))))) (q (q (q (q (w 0x3ebc4d18707185a 0x14bc02180b50a22 0x220c229894509e6 0x1aec580888e985b) (w 0x187c3c48ae90432 0x1dfc39e874b1122 0x3f6a7d7c77b135e 0x224414081f70026)) (q (w 0x6540da8faf0f2e 0x22344408f2b17de 0x15bc06987391116 0x13cc2978043016a) (w 0x30b44418453128a 0x4c00e81f6985b 0x1e3c2468c529e57 0x14bc02180b506f2))) (q (q (w 0x22527d7c94509e6 0x220c7d78c2d0b1a 0xdf480d4c2d88a6 0x1ee43f480ff1ff2) (w 0x9ac13a8c690fea 0x4c00e8f2b03e6 0x22323dcc043016a 0x222c3f2879b1842)) (q (w 0x1f9c7fc4faf86ca 0x15bc0698fae9fb7 0x30b42c688950a22 0x3fa616c2c508a6) (w 0x31a409981731b3e 0x2d44418c292032 0x400e0b990189f5f 0x3a9422a87452051)))) (q (q (q (w 0x7cc52083d70c26 0x1f843dd85132026 0x273c80750198f6e 0x406e174900f838e) (w 0x1edc3d787cb1f5d 0x30b4289801f016a 0x2514279852f0086 0x1fd27d7c2c508a6)) (q (w 0x25045f1835f04a6 0x2202593cb27131e 0x2904815501d8606 0x14bc4a287e5111a) (w 0x13cc6168513003e 0x1d447d782c508a6 0x9b43fa47e59116 0x10c403482b304db))) (q (q (w 0x1ec4289901905d6 0x86c80787af0f82 0x9a41e3836f0722 0x36b23e0c7bb0a26) (w 0xaec15e82eb024e 0x7c40ca82df0556 0x120c2e887c12036 0x1f942ce859508ba)) (q (w 0x222c43d879b0316 0x144c00f87bb01de 0x13cc2978043185a 0x33b41b28945016a) (w 0x114c0698faf203a 0x2c9c44a47c1858a 0x3a1c17489ce8fcb 0x1f841e883cb2026))))))) (q (q (q (q (q (q (w 0x13cc29780430f6e 0x1f043f24b27928a 0x14bc00f80430f62 0x13cc4a280b50a26) (w 0x1f0661682c508a6 0x1f960cb834d05a1 0xb440fb83a113a5 0xe8600b8021059e)) (q (w 0xe8462082b11581 0x30b628b84670fca 0x1f9423383a11881 0x1edc80143a18a2e) (w 0x2d402187b91992 0xb8418c47b99852 0x1ce422988c70f72 0x2514279852f0f82))) (q (q (w 0x65c10f82d08633 0x2f5e3a38bd68f73 0x31063dc8beb0fe9 0x1e34246874508a9) (w 0x3ce480a4ced8f1e 0xb3c16881f70e1e 0x33b41c587f5032e 0x7da620cbd71882)) (q (w 0x119c6204dad8442 0x1eec3d885150a2e 0x2514279852f0086 0x13cc29780431992) (w 0x47c2854c41928a 0x8643a5833d14ba 0x194c17b82f303be 0x23ac21786e50d76)))) (q (q (q (w 0x18ac32c86870d5e 0xfe439986090c52 0x3a7c51e4faf8792 0x400e20084070d7a) (w 0x23dc8018faf11e9 0x236444e88f31ba2 0x67419f8ac10a4e 0x3cc16782cd032a)) (q (w 0x143462080b30562 0x119c2b789450a5e 0x3ebe27985150a2e 0x254c7438381139d) (w 0x26a40ce819719de 0x14bc02182ad01ea 0x145428b8467128a 0x30b447849cf89e6))) (q (q (w 0x14bc02189cf1f5e 0x30b62798515128a 0x1fa47d7cae91ff1 0x9146e887f511ee) (w 0x1c2c157833f043e 0x7dc0f988f111e6 0xe844d482cf05a2 0xc0cd83db002e)) (q (w 0x145428b856f185a 0x2514279852f0086 0x403218cc31901be 0x11121d0c01f07a2) (w 0x2c9a616c4e70cd6 0x2c9e279852f0862 0x1a723e0c7c110fd 0x67442182d10452))))) (q (q (q (q (w 0x62c60f9024a007 0xb3443d833f072a 0x1e6c07782b101e6 0x22443f38fae983f) (w 0x87c1228dd10fe2 0x223438582af067e 0xb3c16881f703e6 0x31040cd83db002e)) (q (w 0x14bc0218881183e 0x14542b78517128a 0x66c4e74c1f89e6 0x37c60f89cf9352) (w 0x7dc05287be983f 0x2ebe1e88bae814b 0x254a7d7c381184d 0xf1a806c2ad032e))) (q (q (w 0x307c18c500f854a 0x1abc31543198f82 0x40360ce900c983f 0x407a18cc3191115) (w 0xb3444a85770692 0x145c233852f0562 0x3dc280ac4f30a2a 0x1fd43f48ff90af2)) (q (w 0x7dc15782450f72 0x66c00b82cf03e6 0x119c4a2852f0086 0x1ee627985150a2e) (w 0xac416781972029 0x156a3dcc7b91882 0x54c246882b0aee 0x1cfc4a0898f1d0a)))) (q (q (q (w 0x3643d88cc9112a 0x14bc02187b901c2 0x1623dcc94509e6 0x37c4e74c418116) (w 0xc6618c87c10f72 0x2a9406e81751991 0x407443f47b9816a 0x14bc02187b88f83)) (q (w 0x132a3dcc94509e6 0x11846778e19172e 0x179c0bf8b27090a 0x2a9441288370a26) (w 0x14bc02187bb0b02 0x1ee44a280b509e6 0x9e442f8eea8997 0x12343a387fb104e))) (q (q (w 0x15f43c7878d19da 0x2eac5f582e9038e 0x7479581f30a26 0x1ee42658013003e) (w 0x13cc297894508a6 0xc8c3c644538632 0x29a422944cb8e8e 0x117218cc31909e6)) (q (w 0x209c41c445389c2 0x1ee641c87128afb 0x20de13c826f0fe9 0x18b2136c27704d9) (w 0x7ca4e7c6a10cd6 0x1fd413682450f7e 0xd247b44b278f62 0x23cc61688ea9ed3)))))) (q (q (q (q (q (w 0xe82616c8f111ee 0x1d821d0c4010862 0x33ba80ac7430696 0x406628a851708ce) (w 0x1c4a80dc7750c55 0x502194c2eb0652 0x273c47b501f830a 0xabc634502591d6)) (q (w 0x40ae02781e6a053 0x26bc19f8f5916bd 0x100c7434f598d42 0x12b45754e878796) (w 0x3fee01f8ffaa05b 0x14cc020803b03e5 0x40a41d54ffb9ff6 0x209c7d0834f1582))) (q (q (w 0x145c3f2c7e508ce 0x16ec27980df0a2a 0x3fd2814c3190b7e 0x22327fac4551836) (w 0x1e64478502f9eb2 0x224481790318f2e 0x145c2b783c9112a 0x13cc2d880df0a2a)) (q (w 0x400c3d88852a05f 0xb3c60d83db0562 0x214e0ce85150a2e 0x37fc2dd85bf1fe9) (w 0x40bc0ce8ffb10a6 0x214e18c84f32052 0x145428b8d150fc9 0x1baa3f2c2811efe)))) (q (q (q (w 0x3fd651e846108d2 0xc6427980df0fc9 0x18421d47e590a6 0x21ec0c585fa90a7) (w 0x170c2d885a91116 0xd6416850039106 0x1e6c4455029832e 0x14542b790031106)) (q (w 0xc642d887e509e6 0x1eea3f2c89501be 0x71c75250038562 0x1e1c31f502f85de) (w 0x40ba819c1c71e0a 0x4094479502f8a5a 0x1f9657087e4a04b 0x10e281ac0ff0a65))) (q (q (w 0x401a81bc40300c2 0x40e62998e7b0862 0x40ee1ef87bb017a 0x209c3f690091ff1) (w 0x201c3e585c3206a 0x8400b87f7064e 0x1fb440a903b0006 0x209c40284550fc2)) (q (w 0x145428b84671a2a 0x1fac7fc432789e6 0x33243e78021002e 0x14cc31c80bd01fe) (w 0xc9c24584910b82 0xc9e27985170e1e 0x214a2e0c7e11ffd 0x209c1ef848b090e))))) (q (q (q (q (w 0x47fd85c11032 0x34542338327000a 0xc9e27985150a2e 0xc622e0c5b10631) (w 0x296a193c7e5064e 0x1ddc5af8ee70e96 0x1fae46789750efe 0x374435082d716bd)) (q (w 0x222c1e4856f1122 0xf242b787eb111a 0x5f47eb47eb873e 0x214e3cb88908fef) (w 0x316a3fbc27f0fed 0x9d463486371f42 0x3fe40fb81f30a66 0xc010801701fe))) (q (q (w 0x214c4454a5b8fda 0x1fae3f287eb10a7 0x1ee63c086bd0f71 0x10d45d3822703ed) (w 0xa043dc8dab0dce 0x1fac44a4fd7904e 0x1f2c52d8a3d1fae 0x170c2df8827100e)) (q (w 0x119c18c8d15064e 0x1fae27985150a2e 0x404c1ef88190fc1 0x14cc01d80410876) (w 0x296e000848b090e 0x18480980410a65 0x209c51e87e10806 0x220a7ebc00114b6)))) (q (q (q (w 0xd946e84fff8606 0x238c47088e711b2 0x3ffe43f8fff2013 0x83c19180830279) (w 0x2ec383878b071a 0x14cc31c81850386 0x10bc26290072026 0x3ffc3dc8e95086a)) (q (w 0x1fb43f087bb147a 0x1f143eb8827101e 0x115440385c3100a 0x14542b784671fae) (w 0x20e27985171a2a 0x30b443f83032011 0x3fc29983f91da6 0xc01083d3002e))) (q (q (w 0x20d43e583c90106 0x119c7eb88070b86 0x145c68a85150ade 0x3fdc46b400389e6) (w 0x119c7eb87eb0006 0xc9c28b8d150a2a 0x16fc27983190fca 0xe18c85b10632)) (q (w 0x4ec041c1350765 0x1f843f69038864f 0xe8429947c5816a 0xe8600f84f31992) (w 0xf2c7eb88270f8a 0x3fd43e2c4f3003e 0xc9c28947eb9e56 0x28f2193c2810fd6)))))))) (q (q (q (q (q (q (q (w 0x18923f5c01f0f8a 0x336c33588d78e3a 0x223444888850d42 0x1c746884c2d8792) (w 0x139c37d86250d9e 0x221422e86a10cd6 0x30b42ca888d1122 0x1fac22f87c50792)) (q (w 0x222c2e185bb0b7e 0x35c62947c590a6 0xecc13f8868985b 0x37440b78189067e) (w 0x21ec44688910bf6 0x222c27985130ade 0x40dc6164d118b52 0x1f144298d109da7))) (q (q (w 0x13cc193887f0b86 0xc9e2df85bb0b86 0x21fc3e2d01d1105 0xc6444a832710a7) (w 0xc642d880030fca 0xc9e3c287128007 0x17f2688c6550c49 0x3d45d44ff589c2)) (q (w 0x5c7f581f69753 0x115442f87bb0042 0x3fae2df8fd7104e 0xc9e15a83271751) (w 0x1ddc47986a111ed 0xb9c2994ff78926 0xf4c00b81f3081e 0xc9c38987bb0042)))) (q (q (q (w 0x3ffe2df84f31072 0x1eec010801703e5 0x40c444850079d06 0x61409e4ff79fee) (w 0x6c0fb821f04ee 0x1eec7538021002e 0xc9c3a3832b1fd6 0x6fc0e388391ffe)) (q (w 0x1f5c40f87d5200e 0x209c403880908aa 0x119c2e18fd70b7e 0x13cc28a85171a2a) (w 0x7c7438ea48037 0x3fae009843c84ef 0x7147ffc03f2025 0x7147ff8532a013))) (q (q (w 0x1f6e3ed87af01fa 0x103a7ffc6af0371 0x7143dd50358796 0xde45d4901105e2) (w 0x9ac13a8feca023 0x3f843d887b71fba 0x1f6c42c901101fa 0xde45d484f3003e)) (q (w 0x4ec7d648599e6e 0xde442c85131f5b 0x1f94001801b09e6 0x182468848598632) (w 0x23444ba88d31a23 0x8741454975919e 0xacc3ee8c0704da 0x385c7fd90091faa))))) (q (q (q (q (w 0x1f6c40f82771d0e 0x209a7f6c01f09e6 0xc9c41c8823206a 0x16ec2798fed000a) (w 0x20da7f6c52d0b7e 0x40247ea82b30fba 0x3a1c81ac81f1c2e 0x7c27987db04ee)) (q (w 0x3fb42df85bb01ae 0x2d462942778036 0x1f9400d853301fa 0xc28983190b7e) (w 0x314e27981e90ea2 0x1d1c7f6c2b30e25 0x207c41187f91062 0x3cac2078c0704f2))) (q (q (w 0x40d475250398002 0x3a8a81ad0390fb6 0x1cf4364871305c6 0x208c7fb883110be) (w 0x103c0f98c07103e 0x4009801d1e56 0x301c10e87f485c7 0x40247ea82b30fba)) (q (w 0x3a9440f8e171ff6 0x3b4c81a82e30fb6 0x13cc289856f0b7e 0x6c42c8c530a5a) (w 0xc643f287510006 0x1f9400d80d703d2 0x7a418c87510006 0xb8e0f487e510fe)))) (q (q (q (w 0x1bac3dc82b3106d 0x2fec13648318dca 0x1efe3d887bf03de 0x2c9c136821f203d) (w 0xb9c38987470656 0x1ec474487bf2026 0x1eac3ec80070faa 0x294099822c90bf)) (q (w 0x6fc0f680890ff2 0x1c4c3a3878505d6 0x304481240a58f6e 0xaac17381f1032a) (w 0x504051818483db 0x254c0df82230112 0x1d1c19581f703ea 0x217c0f68713014a))) (q (q (w 0xf2c234846b1062 0xf24069845508c2 0x1edc3d887bb0a22 0x7c05a80070faa) (w 0x118423488308113 0x20bc044897508aa 0x1ec43db87c70fae 0x2d407e87db0f76)) (q (w 0xf2400f82770a66 0x170c00d84f305c6 0x1d4442c87e50006 0x7a418c85bf0b76) (w 0xbac3c38b028113 0xd9416f82ab205e 0x20c40f88195204a 0x11841e584690f7e)))))) (q (q (q (q (q (w 0x34c42c84f308aa 0x401c1e485bf0b76 0x1f6480987b70f62 0x71c7418b250f56) (w 0x1f9400d801f0112 0x7a43a880030632 0x28e0f487e510fe 0x28c052cc2d0a25)) (q (w 0x16fc04481c7164a 0x1f9418c84f30036 0x2260f487510006 0x222051c2b30651) (w 0x2260f483190b62 0x6aa0a0c1e90b81 0xc943f941ed844e 0x1f643ef86070e26))) (q (q (w 0x15547c48ff103da 0x1400f80030fd6 0xc643f28a5b1ff6 0x34fa116c4f303d2) (w 0x2dc29987130862 0x1f9427983a1016a 0x1c4a13bc01f03d2 0xf7c05b88150c0e)) (q (w 0x1fac2aa82771d02 0xc3f2831909e6 0x2de116801f03d2 0x3f7c13bc0b51991) (w 0x7c18c822d016e 0x404a05bc4f303d2 0x3f5429980410076 0x2da116cffb1d12)))) (q (q (q (w 0x14440f48003200a 0x2de0f483190b86 0xc05b858d0a25 0x408205bc1e909e6) (w 0x20b419342e38f76 0x3f5c22a882b0f76 0x1f9427985bb0b7e 0x7c05b81e90632)) (q (w 0x11a45228894816f 0x2de2888089016e 0x3746168ed30459 0x115441587e31042) (w 0x13cc289854d0fca 0x144c2c581e90632 0xc642df84f3016e 0x1d0c7f640b783d2))) (q (q (w 0x222c0c5887a845b 0x1cfc7d387ea864f 0x144c2e185bb0b7e 0x1f9418c84f30b1a) (w 0x3114171432983d2 0xca40e38e83164a 0x225405b81e90632 0x2de56f80898112)) (q (w 0x16c405b801b0005 0x7a43f283190112 0x6e14086ea8007 0x2ed2044c3750ff1) (w 0x1cfc8108a45056e 0xc64279851317c6 0x35c00181e90fca 0x92c4cf40b792d2))))) (q (q (q (q (w 0x163405b42b7849e 0xb8e2dd8f00816f 0x2c9c3fa81bf03e1 0x183c34b822d0653) (w 0x1ec4194432b8f62 0x1c1c1af87608653 0xcac80a86170652 0x35c06e8ffd1ff6)) (q (w 0x16345728a410a26 0x2de00180b709e6 0xca60f487e510a5 0x14cc0e3848b05c5) (w 0x13cc00280f51d06 0x6641c38ea685c7 0x7147fd82b305e2 0x20ac3d880fd1c2e))) (q (q (w 0xf5c17185bb0b7e 0xca4520851307b6 0xc0f4831909e6 0xca6616851685c7) (w 0x222a195c0b71129 0x16a41958d810282 0x170c19382e30ade 0x220c0f481410632)) (q (w 0xa5c3668c0285c7 0x6c51b889103be 0x654309888f17de 0x13244348ffb1eee) (w 0x21ec06b87f70f62 0xe7c39c887f1102 0x209c41585c307b6 0xf5c2df88051066)))) (q (q (q (w 0x34c44a85bb0a26 0x13cc1718a410a2a 0x1f9405b81410006 0x3f4a05bc1e90632) (w 0x34bc44882811fb2 0x209c3fb88690312 0x16a4445887b0b16 0x15342b781410006)) (q (w 0xc642df85c3016e 0x2de19582e303d2 0x40420a0c2111081 0xc1ed83d71e12) (w 0x2ea418c85bf0b76 0x2dc0f482e306f2 0x144c7d685168007 0x2dc1bc80030633))) (q (q (w 0x21f4001c4f305c6 0xb8e3338444816f 0x2112195c2ad1c2d 0xec21d43a18792) (w 0x11ae23486e48863 0xb2a2aacc0f1bf1 0xc1405b45c18e16 0x1d0e32d8d968c0f)) (q (w 0x1fe23b0c63503a1 0x1d723dfc341069a 0x100c29947c78b82 0x1f7e06f887e8fb7) (w 0x343a3f2c0fd0fb5 0x1a2430d47eb8cf2 0x1d0e0d787428fe7 0x1fde14882990431))))))) (q (q (q (q (q (q (w 0x1f6a418c6790416 0x1d84389483381f2 0xe6c1cc82188ec3 0x1c1412d8a369083) (w 0x1a9c26e8ec90ef2 0x75404a8058908b 0x216611b877e83ab 0x1dea42fc1950c2d)) (q (w 0x1d042ad4975946e 0x2b96256843c94b7 0x2c9627386790e05 0x13cc1fd8e870651) (w 0xd3477443298af2 0x2ed61c78218964f 0x301e1ba82730761 0x742608c28513f5))) (q (q (w 0x314e7418ba90496 0x21fa69fc0dd0f75 0x365e0018d819332 0x2c923f9c5110fe5) (w 0x37ae15186791bd6 0xbbc3c283870ec1 0x2a3c325476185da 0x2ed61c98bb49bf3)) (q (w 0xf6420783290a25 0x1fb440387af1046 0x93c02281d10fce 0x14cc75182f10c6e) (w 0x4c21c432989e6 0x3bc2740c3d30a2e 0x12e47f54e8987a6 0xf6420786c90a2e)))) (q (q (q (w 0x201c3d7882310c2 0x7443f387ed0fde 0x1d142468637049e 0x268c07a878f1e5a) (w 0x14bc021800306f2 0x22021ecc94509e6 0xc19446078c0e 0xde45d485bf0b76)) (q (w 0x2ea469f90208653 0x181c19480fd06f2 0x223a430cadf1b2e 0x182456fc89117b2) (w 0x6bc3398629139e 0xf5c2308469111a 0x3a243dd888508aa 0x13cc05283c9003e))) (q (q (w 0x2ea42df85bb016e 0x218444a80fd06f2 0x2963038d970652 0x18244488b09111d) (w 0x19cc31489cf0c06 0x1eec1ed888d035e 0x119c7448455110a 0x2944b485170792)) (q (w 0x14b407e8861112a 0x181c1bc8ba90652 0x16ec05b8d9709e6 0x1b0c3c540a58b7e) (w 0x14cc01d84388653 0x1c1c4ab48618806 0x10c66449cf9cde 0x2941ec86069613))))) (q (q (q (q (w 0x2bec75d40a59b2e 0x21fa1ecc7331bf6 0x181e69380a5814a 0xeaa693c2270595) (w 0x17f269fc78b1dd6 0x13326cbc79709aa 0x5f43c3843b0dce 0x14cc09e83ab0076)) (q (w 0x46c113821d044a 0xabc0d48e891d0e 0xd3c56082d10562 0x16c4052800309e6) (w 0x201c41a85110b86 0x11543f188090faa 0xf4c2df85bb08ce 0x2fa41d5411b87a2))) (q (q (w 0x408c7d08ea7044b 0x1f8e36186e68fab 0xabc01087d507bd 0xd3c56082d10e16) (w 0x209c28880a50236 0x16fc2338805102a 0x181c00189870b76 0x2bec1cd8d248237)) (q (w 0x25a21efc8670c96 0x294162811b0fbe 0x1f5616287de8237 0x10c5b4834f1c1d) (w 0x19b435088d69a4b 0x349429748d799b6 0x29408d894509e6 0x222a08dc6071306)))) (q (q (q (w 0x1fa441546078b02 0x46c4404983839e 0x1b6208dc0a51e06 0x46c05b4d2589a2) (w 0x20bc7718ee8816f 0xe043f88def0e26 0x1f9c3f7824b0f0a 0x10043b082ef05da)) (q (w 0x16fc15684f30a5a 0x1fbe23184368237 0x3d43dd8e8908aa 0xc08d85331d02) (w 0x29405b84f30656 0x103a08dc5bf0b76 0x1e1441187130c6a 0x1d8417782ed0fda))) (q (q (w 0x28c2207c5bf0a5a 0x145c16784670042 0x103c29980f501be 0xc2dd85bf0236) (w 0x294279832b055a 0xe1c6764003816e 0x88c3dd87b10fea 0x383c16784cb0042)) (q (w 0x3d469e851108ce 0xab4001897b128a 0x2944b384f30656 0x2942798a43016e) (w 0x2961c087f48007 0x192a05bcc93078d 0x443db411b95f6 0x6b60d68aa0881f)))))) (q (q (q (q (q (w 0x365a31ac6cd0c95 0x1b3c38047618ba2 0x251623284368f0b 0x336a4bdc0031125) (w 0x19b43134ced8f2e 0x11dc1f94d3d8d42 0x14de1fc85369c1f 0x189a54bca97156d)) (q (w 0x186a740c6291c66 0x1aec3254e878d1a 0x2fa43f14ebb8f16 0x189c0198e329d93) (w 0x102c2994e338c52 0x3b8e3478f0e9da7 0x1e2a6eacdd50a25 0x3a447594eeb849e))) (q (q (w 0xc18988929de3 0x82410380ae9e13 0x8261f98a34840f 0x14ba784cf0910fd) (w 0x18b2787c4070b7e 0x11727d3c6a307ca 0x18627e9c5950b3a 0x3f563898517058e)) (q (w 0x1f8a112c37b0449 0x10242974fd784e6 0x3f5c4268ea71366 0x223a204c2cd055e) (w 0x2e3c3254fd99792 0x113c24b842a9fbf 0x1aec0764feb8896 0x3fde2018a309fdb)))) (q (q (q (w 0x18a27fec2ad1585 0x15dc4d950058e2e 0x309434d50098b12 0x3c0e2bf8f02984b) (w 0x179a808c57f12d1 0xe6c1804fe99fd2 0x40562708600a027 0x28c280fc4dd0e09)) (q (w 0x28ca810c40b080e 0xfe47f65025839a 0x16ec3a28ae89fdb 0x40d66918924a05f) (w 0x145a81cc4c70dd1 0x406616790190042 0x6a281dc091015d 0x16c4492503d9e8e))) (q (q (w 0x194a492c8f90f36 0xdc4044503f884e 0x33b438e8d3c8113 0x41061be89c086e3) (w 0x862146c28d137d 0xc0439282bf0c6a 0x222a821c7331082 0x395c1fb50458f26)) (q (w 0x111410082051a7a 0x34f62738b671942 0x2204823c2ad1581 0x41264bd8f09061a) (w 0x1baa825c30d1101 0x1cf46ea504d874e 0x375630283d11faa 0x26427eac19b2019))))) (q (q (q (q (w 0x3f47694991833a 0x4036819852e9da7 0x2212819c26903ed 0x35a6447872b1ad2) (w 0x413e3bf868714dd 0x3d9444686570e75 0x223c3958d690faa 0xab480c4d6989e6)) (q (w 0x3b4c3ea8e8318c6 0x403280cc1c709e6 0x35a480c90518802 0x35a639c84f3131a) (w 0x2cd280cc30b1101 0x19a44944b3580ce 0x35a480c50538cba 0x236c33788e29ad3))) (q (q (w 0x35a66b4888291b7 0x408282ac31110fd 0x4152810ca271d3e 0x220a6b4c8831ad2) (w 0x26fa6b4cd690f2a 0xa4c14d874b1762 0x210a14dc3c7172a 0x1cea5d8c2d11c8a)) (q (w 0x1dc14750578cde 0x41663658702851f 0x399282dc0df1ec9 0xd46f983f306ce) (w 0x1a8432a86250c4e 0x35a44bd4df38c12 0x417625985e69ad3 0x3ffe3128fff0c51)))) (q (q (q (w 0x417e1f581b70c51 0x1c12029c0530c9d 0x324c1f2845d09a2 0x321c38e86250e92) (w 0x2232830c6a105fe 0x2d5436686fd0d42 0x1fc03e50638546 0x46c327407d828a)) (q (w 0x516335906080ff 0x18c2830c05b088d 0xe4405b463189ce 0xa3614683c6a0cb) (w 0x2d52833c56f1eb1 0x324a834c6fd0d9a 0xf94524506b990e 0x416626890589493))) (q (q (w 0x224a836c6a70e09 0x1b3410c506f94d6 0x41ce2b78514a0e3 0x1dfc83ac6a90431) (w 0x1dec38e874b18d6 0x197432f8908a0ef 0x8c437e506fa0de 0x1e5c81a50798d52)) (q (w 0x41be6b4906f0f22 0x35a2698c6cb1a61 0x95c37e507b9a46 0x41fe3978eaea0fb) (w 0x420683f86751109 0x2204841cf53111d 0x421e1708a04a10b 0x1b3c37d5089862e)))))))))) (q (q (q (q (q (w 0x41f6130907ca117 0x41bc84090851ad1 0x224c6b4839f2112 0x42061178704a0df) (w 0x1c5438b8df705fd 0x37de33487910d42 0x189a842c6690e76 0x189a840cf1f2102)) (q (w 0x3fb2117cf1f045e 0x1cbc18b508d837a 0x35a41cf873b211f 0x230c45b86750f22) (w 0xdcc57e48c3a0de 0x10e2837c78d0f12 0x37544475091944a 0x1e44279907f0cba))) (q (q (w 0x1d2c63582189bab 0x3754446507f8e3a 0x416e279905a9bab 0x414482950939186) (w 0x4144494505389e6 0x424c471905314d6 0x1e4446184f31baa 0x399472a4dd590fe)) (q (w 0xbfc38e86250c4e 0x414633486a10f22 0x3752829c6690e75 0x375643e8791210a) (w 0x40d66ea90351ad1 0x13cc4d7856f1485 0x290e3cb905b125a 0x41ca67dc65519f5)))) (q (q (q (w 0xf245c5509389e6 0x1d2c1b5823716be 0x35a41cf909319b6 0x1e5c82d892d0d42) (w 0x235406f8a43067e 0x230e4618dd5206a 0x37c4468aa31ad1 0x37562e885f69487)) (q (w 0x290c43e5035899e 0x2a412c82a89487 0x1edc3df505b8162 0x41ee83d888aa127) (w 0x348c45e50958f26 0x1af4682888ea12f 0x1c7478f50998d76 0x423c82b509b8eee))) (q (q (w 0x290c4428d69073e 0x423e7ea82ca9487 0x290a84ec04304ed 0x74a521c87f212a) (w 0x11d44ac4f579eae 0x427e197836aa12b 0x26e284ad0950eed 0x77c80949b98e7a)) (q (w 0x42861f98ffea027 0x216455050a38012 0x356444648598d5e 0x42962798f651543) (w 0x1ddc853c6870dcd 0x8de11b862aa153 0x1d2c10c86af0efe 0x1dfa854d0a90e3a))))) (q (q (q (q (w 0xf248548ee7214e 0x1af44b4856f0a2e 0xe7c4488281111e 0x429444684f31ad2) (w 0x21f406f84f31eca 0x42960308a9292d3 0x1e4c6b48d231245 0x4264763492392d2)) (q (w 0x3d946b48281111a 0x42663c9888b09e6 0x4262854c4b9086d 0x248e4b4892301be) (w 0x425a84cc2730f7d 0x35a44b487931246 0x25a620182769247 0x230c521892310fd))) (q (q (w 0x248e0cb82ca9187 0x290e74f8f791ee1 0x142a809c7332025 0xcf4067c0cf0ad2) (w 0x7d22b4c2bf14ba 0x99481f4a5d80c2 0x2eea04ac097012a 0x1cc46174097805e)) (q (w 0x30be3358fa69777 0x344a72bc7971cad 0x1e5c3184d138f3a 0x31ae3998c6a8c63) (w 0x2ffa698c65f1a61 0x1cc464a4bff8442 0x25612f8094992b 0x39aa6a2c6311a89)))) (q (q (q (w 0x146294e6b8396 0x314e2438f7a800b 0x34f633c87971a79 0x3d927bdc7931a9d) (w 0xc1c4614fa789e6 0x1a846b582fea07f 0x425e7bd907a9ad7 0x42ae2e585950bed)) (q (w 0x42ac22e90732069 0xbc427980fb10f6 0x1cec2738715108a 0x35a41bc8d231116) (w 0x1e4433a888f038e 0x348e4618a03212e 0x2234856cb971121 0x16c44e050af911e))) (q (w 0x41ce839877aa163 0x1c54839833f0755 0x13cc44882810e76 0x42bc3378d6906f2) (w 0x230c50190971a46 0x20e7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,10847144930335655264275),(3,220453289377796),(13,508966136890007593),(18,62871669684270893737582734),(36,75264155684704446714396840),(40,1035941177416278159),(41,74357498236005667501695111),(62,227804543495808927872617447441),(63,74357793388417197140197542),(65,418870503500283925),(67,53332622876737),(68,1819489987813892140),(70,539804728798110070748749037703),(74,609136323133382041685091147919),(75,13221855373),(81,441397847418920998),(82,1783460090746355756),(91,77380144655278989490208928),(101,9187550532977523703905),(103,117661972979867),(117,14228553877),(118,1071984270166769830),(141,609139043437913678974176051366),(160,192968183365676),(162,77380587593330981982445756),(184,1013430327111630998),(211,10773132750418941878293),(214,9335097462319832473769),(234,59848285192545700758487175),(246,10773389486384832880644),(257,8597029514596345782420),(259,8597119579990615269518),(260,5111761501465225093730987721425028),(264,220455974060076),(274,67074571862063),(278,563003834994483255),(279,71335183677961894102442152),(282,9445800424966601416864),(283,8707894651363545030829),(294,30239925592079),(296,990909029768831124),(302,105014636109975),(310,1783457341564592145),(315,1992383480595245744132),(325,33852284393686771224117264),(326,633901772789642017670159474848),(327,62871558999301202585575569),(333,5192923328738667792424151628906641),(347,8388993063),(361,102266796662933),(369,8523332621290513662121),(383,9445872513900143747260),(396,382851052867166270),(403,106113677393950),(404,67077793103919),(405,391858251249393671),(410,119859586490514),(412,1108009767241474203),(413,563017031214342189),(440,76473450452716847795347620),(443,35737819283487),(456,106115691282591),(462,105565935476894),(464,69219341839917901509337148),(468,292766964349403167),(482,8302025743298712903873),(492,8855477612800871088297),(495,2743318369043808421330821929487246284421324950),(516,1260139120655069778173943957451773525641822212),(519,222660030251014),(536,360328107061862407),(553,1085491219885859022),(554,224306412503116),(565,508967236401733701),(583,4058707082415199346758),(585,9445872513898734166197),(586,62128246087753),(613,6308732987),(638,14757823148216879308818),(667,896268008732377110),(672,122060220711062),(675,1013428127551529110),(681,84023517582450822507380754),(682,88859848212345678522023959),(684,1040449725718405270),(692,5071174397523272421231499501068471),(696,53332421550112),(702,3763586205431351590988),(721,138553499295956),(723,66498779297098099254927508),(729,436896997979987999),(731,436893149621911583),(736,67623992074276),(771,15033147477),(776,37782953708079925550268453),(792,9335137994716411928752),(793,4095641109555126394930),(794,74357830281905344559308966),(802,9335160511064878760114),(806,1026937826452086931),(808,55531042119757),(929,1040457421158785193),(937,563009333827764284),(943,68726725247036),(944,76473450434699699634307231),(945,563000534513369133),(962,77380144848943670346776751),(981,213856219611140),(982,53332018872340),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,122105677245192745599516722),(989,224851335888900),(990,7748447747163028619411),(991,1819489987679658030),(992,12952453172),(993,3350793),(994,12147228726),(995,563000534983155748),(996,3186967),(998,3252503),(1000,1153060608666992819),(1001,3350807),(1002,5704687637),(1005,391858252457099271),(1006,3252517),(1007,12080291861),(1009,62129655119919),(1010,391858252457369607),(1012,3252519),(1013,77380144848953015792959657),(1015,418877101442646084),(1016,216057927548972),(1017,37783101282032515427893269),(1018,217707194990636),(1019,132503634845865),(1020,222105241501740),(1021,224854020571180),(1022,167679415926828),(1025,3350833),(1026,213861052039244),(1027,216060075294796),(1028,220458121805900),(1032,3350847),(1033,9445872508950864896200),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1041,3318087),(1043,222657145061452),(1044,14647120165776485146642),(1045,217709342736460),(1046,218259904036963),(1047,224307217989731),(1048,72845197060661489580671112),(1049,391858252457172999),(1051,1783487578738401321),(1052,222108194734179),(1053,3318111),(1055,192970331111500),(1056,105015642783903),(1057,486444288650321940),(1058,633901773896662857965731651765),(1059,454900949786730537),(1060,959377234770149510),(1061,9335065928324669931654),(1062,18135842856281024290144260),(1063,18135842856281025699545094),(1065,4295409716),(1068,77380587552798587014054061),(1070,8892362091552025682056),(1071,90716957876322),(1072,391858252457476103),(1073,486444289120182308),(1074,8560329705973257527462),(1075,8560329705973257527465),(1077,86871083065377),(1080,8855301925678172479529),(1084,1080943079768596521),(1105,117658348167263),(1121,76473745379914302614069333),(1131,77380587593330983257538729),(1133,9187527987482803634230),(1169,270245118056177705),(1170,77682819079699906169593920),(1171,1157562001754161216),(1181,35738154885151),(1182,463922444504809545),(1183,463924093772251215),(1184,8389378110),(1185,68725785419807),(1186,490934695480574020),(1187,67626139820100),(1188,563009333223923780),(1189,6308913214),(1190,463909248217432086),(1191,463922444504735766),(1192,68725986746399),(1193,2028384578034299038793861311807492),(1194,1071984270166614182),(1195,67077793439806),(1196,77380587633869427754893516),(1197,102265185853589),(1198,67624126308374),(1199,51681207705622),(1200,51682885394454),(1201,9445872506202152935572),(1202,34088551882774),(1203,47832447229983),(1204,215423632351545004155738431492),(1205,86867928686625),(1206,6936791021115222950025),(1207,959382182840926341),(1208,959382182841196677),(1209,119859049816219),(1210,9445872513898734067886),(1211,1157564209166024768),(1212,60480052568134),(1213,16643711061),(1214,67626274054214),(1215,454910297179234340),(1216,128101158518856),(1217,222852783928999253625931096070),(1218,12281446440),(1219,4295409704),(1220,74357498236005668642955430),(1221,12953395320),(1222,8053588008),(1223,8389509214),(1224,463926290647785513),(1225,9187491976835109216406),(1226,60479448473622),(1227,60479448473670),(1228,12147228712),(1229,990909030104408265),(1230,47834460618772),(1231,8389509182),(1232,999917328266420359),(1233,67076518060087),(1234,68725785501751),(1235,9334908288592877338778),(1236,30240126828564),(1237,30240126607365),(1238,9445818456959310438560),(1239,9445872508951536042172),(1240,62129319837744),(1241,3320765255823988736044),(1242,98416291004548),(1243,117110136283270),(1244,1153060607592718397),(1245,120960709206164),(1246,55529901023268),(1247,9445872497403912134830),(1248,62129319952446),(1249,74357461301979076927676551),(1250,9445872508950931939516),(1251,125352715100269),(1252,138544975421525),(1253,1108003719122149526),(1254,1153060607593250925),(1255,4169459613248057319486),(1256,77380587593335931865440464),(1257,6308741171),(1258,1139534415481462938),(1259,9445872500154973159629),(1260,46733808001044),(1261,131407076188334),(1262,77380144857964063808397509),(1263,981901830849675412),(1264,201766424133708),(1265,9445746390018014355616),(1266,8560329690577946525758),(1267,77380144857964063808299177),(1268,51682885484566),(1269,8560226109437798129797),(1270,454896551270359060),(1271,35738154885152),(1272,32989040254996),(1273,138555311210671),(1274,33854018585810625662386222),(1275,8389361724),(1276,8389492796),(1277,35737685065760),(1278,8389402689),(1279,16912228417),(1280,68725651284021),(1281,16711589942),(1282,16710549556),(1283,47833118335007),(1284,35737819283488),(1285,3800466176181140906025),(1286,35737819299878),(1287,35737819324454),(1288,35737349390367),(1289,83023128215684),(1290,8560320698775009566884),(1291,70126036425347033955901477),(1292,45633759518740),(1293,9076816018191838306482),(1294,68727664812085),(1295,68723033915428),(1296,86867257516055),(1297,508960090515644448),(1298,109960826789897),(1299,53332153090118),(1300,68725651243059),(1301,8389361717),(1302,16912187445),(1303,1080917242721935425),(1304,3320765255821304053764),(1305,2140029502323630850052),(1306,76171182117838041390874820),(1307,139100905971886),(1308,623994323909329235074650570885),(1309,32989040255012),(1310,30226466255621554296102916),(1311,4612194984565687156772),(1312,454914145604223049),(1313,2231320098346717336479525887090727),(1314,8389492828),(1315,7674638247921714266145),(1316,9335097462319832735945),(1317,9335097462319832735908),(1318,495452588020785190),(1319,34088551882790),(1320,53332488675393),(1321,463926291520200745),(1322,16845094974),(1323,59380406575172),(1324,486444291267928132),(1325,4612109407376003186714),(1326,328789163828887559),(1327,68727664771137),(1328,454892702644117542),(1329,68723839320112),(1330,508960090515800137),(1331,76171403451734880096239771),(1332,53332018872373),(1333,140754200363239),(1334,67076517978143),(1335,486444289657053225),(1336,127005875298344),(1337,563017029805154357),(1338,633901471333153050184327495884),(1339,562985691106377760),(1340,563017031214440493),(1341,68725987065921),(1342,508942494772543496),(1343,4612235519708495314993),(1344,508960090515308561),(1345,9445602263833211363488),(1346,454910296508121096),(1347,8191322751502737924134),(1348,33854018585804027250196524),(1349,563017029805252677),(1350,81919790981188),(1351,1040433780048076967),(1352,16040583290),(1353,508960089106333704),(1354,508960089106333764),(1355,4612194984565687418948),(1356,68725651431484),(1357,563000536661000252),(1358,454910296977907782),(1359,4169419059958408093734),(1360,140754200354916),(1361,454899300049428500),(1362,53332622876704),(1363,436895898602676292),(1364,609126650398519927660924878935),(1365,9224227824150620070042),(1366,1067458677488173236),(1367,36876370028337545041420332),(1368,30240126844950),(1369,117112081981461),(1370,8560320698775009263749),(1371,563017031214735452),(1372,563000534983155732),(1373,963862685744357416),(1374,9224480046622218576019),(1375,130300517253180),(1376,46733606690866),(1377,68725181423666),(1378,8191075032088595030158),(1379,53332622934047),(1380,1108007568553975958),(1381,9076816017641746686098),(1382,54432335847494),(1383,8302025743298779676831),(1384,120960574455877),(1385,8560226109437798293637),(1386,118211795779732),(1387,67076048298015),(1388,8389304373),(1389,77380587588826834210037908),(1390,117107921150021),(1391,131956831256656),(1392,68725315903541),(1393,495452589698629654),(1394,114903864606728),(1395,1153045214430617760),(1396,67077793439838),(1397,360328106927792145),(1398,1121523316177813670),(1399,1135012672032972972),(1400,9076811512392852299974),(1401,1108009218089869510),(1402,1108003719121903763),(1403,118210789040275),(1404,563009333827960868),(1405,131957435981998),(1406,4095641104608263618604),(1407,56630419439654),(1408,8781695141208258961583),(1409,495452588557656105),(1410,508963387439767593),(1411,68725315657759),(1412,2619680869340852404228),(1413,62129655570480),(1414,67627347927110),(1415,16107036775),(1416,9445746396615486808224),(1417,9445872500153832251552),(1418,1153060609606516845),(1419,9445818456959444705440),(1420,9445746393866908729503),(1421,9445818456958974943392),(1422,563017031214735420),(1423,9076870067985173766183),(1424,117111142907997),(1425,71938096822548198350643345),(1426,77380144857960215047700649),(1427,454899300049502253),(1428,609133602644441497256705409062),(1429,66498779337617297264885796),(1430,9076843046387409870919),(1431,574467049787519330996378976388),(1432,9076843046387410083975),(1433,68727060881502),(1434,508946894631018513),(1435,9445872500153832145056),(1436,77380144857962415681773744),(1437,60480052568102),(1438,8560329696077853819015),(1439,9076816013242291151026),(1440,56631627399206),(1441,463926292795432998),(1442,9335043396576530505822),(1443,131951059410985),(1444,508963388580765734),(1445,8892371098750474584199),(1446,6494006103054195196039),(1447,131954818285649),(1448,1139534415078768788),(1449,8892375604550803497161),(1450,139101174472878),(1451,9076870068535266418886),(1452,68725315739679),(1453,77380587633865579531305157),(1454,1130533264211607716),(1455,77380587570812985120686244),(1456,68725315715103),(1457,140754200363223),(1458,35738154696735),(1459,8892344063958369771656),(1460,4362510367),(1461,250093509938992619872183500836),(1462,8486403092793753395252),(1463,14647138180724011745284),(1464,1080990366486618164),(1465,508942496181780497),(1466,9445818456959444811983),(1467,108309143920738),(1468,508966136420106257),(1469,454896551270432809),(1470,990909030103941189),(1471,4612194980714644938793),(1472,16040017982),(1473,1130530513351917630),(1474,3136320334185749331972),(1475,508960089106317320),(1476,1080994217999302821),(1477,382843355748802580),(1478,31131979875570177766735876),(1479,131399223705648),(1480,91812442480676),(1481,91820294275113),(1482,106115355779217),(1483,508963389520142377),(1484,6510305342),(1485,1837530776884428881),(1486,1139540462862303411),(1487,1130538760830238870),(1488,495452590638030889),(1489,508942496047636512),(1490,7932901679850289528979),(1491,37480722248671019093557292),(1492,47832917008403),(1493,53332421550148),(1494,6510305312),(1495,633901768398830479986183807017),(1496,633901772789227611178028793876),(1497,45633893752854),(1498,106115691372716),(1499,1153060607593251003),(1500,1837530776884461600),(1501,1071983720276877513),(1502,9261373528722122129470),(1503,463924642386993193),(1504,60479649619999),(1505,60479649538079),(1506,7674777890300112208007),(1507,1139527817807634633),(1508,62129320009798),(1509,76472675504756587238244432),(1510,3691388975),(1511,247725470047715335),(1512,130299712094288),(1513,96114140846670166331080734),(1514,508960089911697440),(1515,6308716575),(1516,62129655570512),(1517,563012082741321796),(1518,68727060865084),(1519,9445602263833278414911),(1520,68725651243067),(1521,8389361723),(1522,68727060791341),(1523,68727060865116),(1524,8187682863),(1525,6308634671),(1526,9445818463005818880111),(1527,74960485212607560323203220),(1528,37480832969667857997201452),(1529,37480832969667857997201457),(1530,486444287844851717),(1531,33853465129440271045066768),(1532,33853243727977340482420752),(1533,3959873574),(1534,1040453574143418569),(1535,37480832969660160073408558),(1536,25390246441303524251942918),(1537,71937838568131166416920721),(1538,463909248888660009),(1539,508942495712141344),(1540,247725470584791078),(1541,68726255427661),(1542,72846562344937013135351984),(1543,56631425687559),(1544,508942495577800721),(1545,59380540940324),(1546,463924644064911433),(1547,59380540940356),(1548,14610258205025279508553),(1549,55531578957860),(1550,626470506219228780348556173457),(1551,9335083949869669654692),(1552,633901772789619494721535385668),(1553,77380587498735597255950484),(1554,33853944789819433645621292),(1555,6308741179),(1556,6308765755),(1557,59380406452275),(1558,418881499824300038),(1559,1085493418036633764),(1560,56631627014151),(1561,990910129817288852),(1562,1153060609606778989),(1563,67076518191183),(1564,67076719501344),(1565,68723839295520),(1566,108312969494662),(1567,4612140933121606918180),(1568,59847953106111429574983815),(1569,76473450488747290592059524),(1570,22542538678277),(1571,990910129816895557),(1572,12818792542),(1573,122060220710935),(1574,74356870862035935812698271),(1575,118207567093831),(1576,68723839205408),(1577,62128246104143),(1578,68725181653069),(1579,118203875909655),(1580,14610325770565971460142),(1581,7382483003),(1582,9298167939327208341652),(1583,8892371093253319286929),(1584,9076653868811559428119),(1585,454893802491289620),(1586,33853944789827131569438764),(1587,33853944789827131569438781),(1588,1819489987478298665),(1589,8892375605650314944687),(1590,968389382095954055),(1591,28413077526199610064093228),(1592,50583642480708),(1593,56631627382820),(1594,77380144655278989489987729),(1595,463926292258414633),(1596,16040018014),(1597,122060219670551),(1598,5192923330552536312854939442921660),(1599,8560329699926614810760),(1600,8412674679794329354372),(1601,633901773121805020831254225044),(1602,138553499295951),(1603,9445872508951535780027),(1604,33854018531762482197364752),(1605,9445872513900143411373),(1606,77380587633869974691815598),(1607,222657614962764),(1608,217709812637772),(1609,132504104681649),(1610,70126220933327874010955926),(1611,981902929958609095),(1612,486444291670548557),(1613,968391031363379333),(1614,68726725247067),(1615,609136625549358428175966994566),(1616,1044949476249747589),(1617,70126110207823587592184006),(1618,959382182505652371),(1619,463901001410486308),(1620,138555311235258),(1621,508966138433806377),(1622,999917328266616967),(1623,118211661054084),(1624,62870636662092569238446220),(1625,66801010733996155004666020),(1626,131957436063918),(1627,1067478469435760772),(1628,12027664488512367419431),(1629,463904850171019311),(1630,463906499438460975),(1631,463901001544548359),(1632,56631426162767),(1633,7674638256168252850309),(1634,563017030878896181),(1635,138555311210687),(1636,1992383480595044417540),(1637,727939573918184966781059522583),(1638,9445746397715132653728),(1639,9445746389468392456351),(1640,1035950524204638342),(1641,1040449724912951443),(1642,9335178533710866424028),(1643,1067415238993256465),(1644,1139534415078654100),(1645,9445872513900143747292),(1646,6198817646232849596456),(1647,67626274054166),(1648,130298906689604),(1649,131404995559591),(1650,609136020496080754009288392838),(1651,9187514494832574906515),(1652,508963389319012425),(1653,454914145604149268),(1654,9335178533710396661980),(1655,30225949719762040749342724),(1656,9335178527112722612397),(1657,2292145045144065453532657370931241),(1658,990912328840544404),(1659,463922444504735782),(1660,8892375604550803300525),(1661,1085497268072390820),(1662,1121526065091354820),(1663,100615985488004),(1664,1108003720128938134),(1665,9187519006128649724039),(1666,1121527164602982497),(1667,67077793366095),(1668,120960709206212),(1669,1031445275242807497),(1670,9445872506202488479932),(1671,77380144848956865694474416),(1672,1085497268072390852),(1673,9187564039927510933664),(1674,52232909922324),(1675,9224480049372071608498),(1676,35737819299862),(1677,4612194980714980483113),(1678,120960574963845),(1679,8389361729),(1680,8389304385),(1681,42041886283437127403153877320497176596),(1682,8892407130296810021038),(1683,490925348289396781),(1684,9445818456959444811977),(1685,53330676514871),(1686,53330676473909),(1687,76473450434700800018350225),(1688,9076883578784056991945),(1689,8302025743298712903840),(1690,8781695141208057897161),(1691,114903864623172),(1692,1040449725517054102),(1693,70126147164355531113824388),(1694,626470505997975948301331644585),(1695,906208985126926689974234890300),(1696,1031441426750709908),(1697,8560329699926145007752),(1698,626470506219336877185846263984),(1699,8707908163812835532964),(1700,9445746397715132317841),(1701,1108003719927685270),(1702,1121518367436087446),(1703,140754200355017),(1704,117112082899092),(1705,292768063391268881),(1706,549493036112338997),(1707,140754200436967),(1708,140754200355045),(1709,1108007568553951367),(1710,1080994217999245484),(1711,999917328669073543),(1712,1121518367436087431),(1713,609139043437913678975786860679),(1714,1121528813937500375),(1715,9335137996365948010660),(1716,139094060081216),(1717,633901773896662857967342469301),(1718,1153045214429700177),(1719,5192923331458787924176897119510676),(1720,9335137999112780685444),(1721,35737685082132),(1722,1139528917520589001),(1723,74357129229057803783684231),(1724,139105066508434),(1725,68723168157716),(1726,114905475432540),(1727,68726725025851),(1728,4295393320),(1729,138003609215111),(1730,35737819324436),(1731,1013428127148531847),(1732,122603935555615),(1733,68727060881470),(1734,563012082740944927),(1735,77380144848956864553558185),(1736,1031445275242733716),(1737,138554573168781),(1738,1031441426146295955),(1739,76473450434700800018735264),(1740,8302025739450421870751),(1741,35738289045535),(1742,9335178524913699397813),(1743,35738154885168),(1744,9076798001593969688708),(1745,1153060608667254995),(1746,1153060607123661005),(1747,35737819324438),(1748,1135039063399170237),(1749,508967236401635369),(1750,490917101146767368),(1751,14647102120587555913734),(1752,75264155698215245596508328),(1753,8560320691627848442054),(1754,8892362086054467592393),(1755,77380144848956864486310063),(1756,53330676457520),(1757,9150634525732254580777),(1758,8560329696078257004680),(1759,53330676531260),(1760,8228180212511533465736),(1761,1031445275377049801),(1762,1108007568822427798),(1763,1062977070777917636),(1764,131407076245681),(1765,70126147096801536703266948),(1766,8892375602350102446216),(1767,76473782453557429774450736),(1768,9335137994716412084412),(1769,7932955736241568268438),(1770,9445746396615688183967),(1771,1139534415078768836),(1772,1008928925903593630),(1773,1013430876397371487),(1774,1139548160517439581),(1775,30829748465705265861550086),(1776,7859249834636969386117),(1777,71637415128354257066598598),(1778,1040453574142902404),(1779,131957436039345),(1780,47834460635158),(1781,42540184495352216030265569345459986601),(1782,125359158239381),(1783,1837528577726980174),(1784,3320765255824324354092),(1785,42540427911503954656738780763856994472),(1786,584377824689863841435209760933),(1787,76473745681695617137934504),(1788,609138438975003871658716266665),(1789,1040457421293019305),(1790,4612235519709502054470),(1791,1842018980395655174),(1792,563003285440069692),(1793,959366236768223379),(1794,626473226191728016115015000223),(1795,123709689569481),(1796,9445872513898734149806),(1797,8389402677),(1798,563017029805056045),(1799,995412079304810628),(1800,8449626711987856973988),(1801,1013427028241260745),(1802,1022440824767094985),(1803,391858251249369095),(1804,12027736547755672788998),(1805,35738289086496),(1806,68723839320095),(1807,454917444139032612),(1808,4362567711),(1809,130298906689572),(1810,53332622876703),(1811,68727664902209),(1812,9335097462319832539309),(1813,1031442526463664276),(1814,1256566424953634897),(1815,1139548159443050557),(1816,490936345016475718),(1817,70126147164364328548991125),(1818,122603734704231),(1819,563012082741289047),(1820,68726859505751),(1821,40878466961410820634091620507504132230),(1822,8449599694789079015572),(1823,74357498236005667703169159),(1824,8560320698774741164228),(1825,175378145067084),(1826,1153060607592603709),(1827,131957302001805),(1828,53332488675408),(1829,1130524467044843668),(1830,120960573808661),(1831,436900846270652449),(1832,436896998047211552),(1833,114905475432480),(1834,954875284611965093),(1835,9335137996365679403184),(1836,1139534415213011092),(1837,53332622680085),(1838,9224493560170953719986),(1839,454892702778163205),(1840,77380587593332631719485585),(1841,454914145738465353),(1842,1153060606586691772),(1843,9445746396615218036881),(1844,995412079304810661),(1845,56628540219439),(1846,70427788251393435828002964),(1847,495452590436966473),(1848,495452590638293065),(1849,990909025942659141),(1850,544757998046121431976292982854),(1851,9445872508950931742893),(1852,54432000286740),(1853,463918595878494230),(1854,508962288800735305),(1855,990909030104211590),(1856,70126147164364328548991108),(1857,47832447107091),(1858,563017029335531597),(1859,508962287793840164),(1860,27203967239142594794635270),(1861,563003284634468369),(1862,508960090515644447),(1863,5838921759),(1864,62127776063527),(1865,62128715882575),(1866,307043285955912527111399260236),(1867,122060220211335),(1868,279804977871408416812245041188),(1869,1040455223679312073),(1870,47832447107103),(1871,7382720599),(1872,68010268423848631332905102),(1873,60477300727830),(1874,30830486416546749686530052),(1875,3505273228957730586668),(1876,77380587633869427217891501),(1877,1022438075987951764),(1878,53332622811168),(1879,1139547611433148648),(1880,1139547611097530583),(1881,30829305680793252013326340),(1882,53330676514847),(1883,18611017558423014092934938014148599854),(1884,423386199231815687),(1885,74357498236005665353973822),(1886,110512261111824),(1887,8892402627796626940069),(1888,247606143699950350403966746630),(1889,17531416839961858464342022),(1890,563017030409134125),(1891,508967237542551600),(1892,67077793480751),(1893,14905261978522136944672),(1894,495452587550883862),(1895,56628540252207),(1896,122060220588179),(1897,463918595878346759),(1898,77380587570810235804811452),(1899,454892702778335252),(1900,540487484917063700),(1901,1153060608667254963),(1902,71939646596761015184359593),(1903,14161494171),(1904,67077793480783),(1905,37783101318059662709833774),(1906,47834259382345),(1907,105565801316527),(1908,454896551270432813),(1909,67074370428967),(1910,563000536660934709),(1911,68725181481013),(1912,279805279438555332391464910852),(1913,7674750867053080649861),(1914,8117526773515532419205),(1915,3726656680787848798228),(1916,9076870068535266394151),(1917,1071983720276615337),(1918,963883583378350217),(1919,454892702644117512),(1920,30830929165428868883472390),(1921,563003285574426677),(1922,463904850171043881),(1923,508963389251854384),(1924,92914571714612),(1925,27204041026120537960800260),(1926,53332018855968),(1927,56630687973455),(1928,463901001410486280),(1929,28715419661567709145317420),(1930,67102393503549038198374535),(1931,549711270910478344857154936974),(1932,4827785482278566801817606686490711),(1933,954875284611965077),(1934,563012083211083824),(1935,71335183677961894102401192),(1936,81917643251765),(1937,423386199232012307),(1938,121502545084448),(1939,4362469407),(1940,108312298430598),(1941,26391030702085),(1942,51681207705638),(1943,1139534415213011140),(1944,120960709206149),(1945,1139534415213011077),(1946,6936791021115759992980),(1947,463918594737496105),(1948,55531914371117),(1949,33551012259561783922475052),(1950,463922444504735806),(1951,3800484172986658979881),(1952,179771359150084),(1953,3800484189480675614761),(1954,238717171281231877),(1955,161082346160172),(1956,68726725238869),(1957,1035941177416278183),(1958,2398315446753254703125),(1959,486445391383273513),(1960,4612194981816908029993),(1961,463906499438485545),(1962,563012082741026871),(1963,30829600855720029130375172),(1964,633901773564567414845756317716),(1965,563012082606710825),(1966,508963389520404553),(1967,495452590168531017),(1968,508960090381541449),(1969,34156176249234388490338350),(1970,454910297112125460),(1971,810742502202318997),(1972,68723436593188),(1973,67077122302031),(1974,563005484866117705),(1975,56630956449865),(1976,2089311044680134223620899460161575),(1977,74357498236005667501957255),(1978,454917444138770437),(1979,463926292795170823),(1980,7382507579),(1981,1139547610426384585),(1982,68727664902229),(1983,62128782958640),(1984,283753167957860360),(1985,14646962515047495122948),(1986,143617668984422448746939432964),(1987,508942496182009897),(1988,68726725271643),(1989,68726724976693),(1990,309517654139239919536151314476),(1991,1783487582295244844),(1992,27203708975711765798461486),(1993,508942496182009901),(1994,62129789599789),(1995,279256166205661210),(1996,454907547997511750),(1997,436895898468458528),(1998,30829748429675369062522886),(1999,563017031214809165),(2000,222105711403052),(2001,508967237945180222),(2002,499953990302744639),(2003,454911396825079828),(2004,4058747622506346389541),(2005,2213848004916915896326),(2006,51131653275669),(2007,6308716599),(2008,91816603738182),(2009,67627347927078),(2010,62129319952422),(2011,33551012273072582468943916),(2012,3800452665382795665449),(2013,418867754385711137),(2014,53332622835743),(2015,14647106637931078631428),(2016,56630687752199),(2017,56631426015279),(2018,19647332235249081842548777),(2019,212944427136656478618158940164),(2020,414377899861377029),(2021,508950742452011053),(2022,436884902143926289),(2023,53332018733109),(2024,14647097629632178044934),(2025,139103322218702),(2026,17531453764973553806098438),(2027,62129655259183),(2028,126451421323334),(2029,118478493701241618152095750),(2030,35738289045525),(2031,609136625549358410579149946928),(2032,508942496181854229),(2033,15089828495700107870212),(2034,8389255239),(2035,68725315878991),(2036,6612318099878378303702498200322054),(2037,70126184003803232857030790),(2038,1044962118283944007),(2039,68725651497020),(2040,68725584339004),(2041,8892371098750475092164),(2042,77380144799411771899748512),(2043,222855504085979456873701720068),(2044,88859811120683203371794438),(2045,391858250309730311),(2046,68725181440053),(2047,626467786025566774630070681732),(2048,9335115471767988977758),(2049,1842001388075270148),(2050,1112516666678870180),(2051,123615875099843272185790470),(2052,37782363340203724858834988),(2053,67077591801911),(2054,31133049957879182753439785),(2055,77380144655278989489995921),(2056,563003285574426644),(2057,8523220018653901873302),(2058,9445818456959310471328),(2059,1819489987478233120),(2060,16711688246),(2061,76473007717346079250292900),(2062,12953493558),(2063,77380144848956864352297136),(2064,272377942061698945731367419908),(2065,454899300049461268),(2066,255033179546521786635035754500),(2067,1819484489450373164),(2068,29140078370836),(2069,1035923583082487951),(2070,941292458858586129),(2071,62129319927895),(2072,1157564208629153856),(2073,97309530816520),(2074,9445746396615621025951),(2075,391853304319385607),(2076,508967237542346769),(2077,62871780364728738858016904),(2078,30225285519868054475153412),(2079,76473745393425101496180821),(2080,508963389050462239),(2081,596757225156310956348273844374),(2082,141304224751712),(2083,46733606707253),(2084,92914571714625),(2085,16711491638),(2086,4169450593402942365729),(2087,633901772789619450735701172265),(2088,76473745654667421163258044),(2089,1153058410315260133),(2090,16711688244),(2091,1153058410315161801),(2092,77380144830941916221218992),(2093,4868293345967529398097962876371080),(2094,508960090515800143),(2095,8560320698774204096645),(2096,936859236700815369),(2097,5192923329041046992418833773699172),(2098,633898145016036473604085645471),(2099,633901773564567401644704571412),(2100,5192923329041194570895914067009712),(2101,77380587593330981445533873),(2102,77380587593332631719747760),(2103,36876037950913222093053996),(2104,1085498917339480236),(2105,42540427931301926090740585155493437460),(2106,1139543212782207150),(2107,5192923330552536312854939442839735),(2108,77380587593335931865112749),(2109,139103254011989),(2110,9445818463007429484711),(2111,626473529050466816413817823404),(2112,5192893616968946859784893688610984),(2113,1035863652114538537),(2114,77380587629366377950118056),(2115,16711606324),(2116,1121501872412491828),(2117,77380144848956864553672879),(2118,1044962114592628775),(2119,148570336168010611489771765766),(2120,7379346187967034589225),(2121,19647295310230786880356356),(2122,77380587633869427754893521),(2123,9335174024611330973781),(2124,14905478154053432549425),(2125,5192923327529889708908190853595304),(2126,2619680869340852428804),(2127,864796144500637868),(2128,42041541452770861791971978035911262340),(2129,42041541452770861791971978035911262343),(2130,4169401049959085973511),(2131,130299712094256),(2132,508949093990056004),(2133,9445872500154771832991),(2134,1080920542196195369),(2136,508963389251969086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691592,get4 s2691592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c44890b11115 0x425c69190730f26 0x230c6b48a0306f2 0x33ea691c87d110a) (w 0x41ce350905105ae 0x28c625c80651461 0x65400d843503ed 0xf2431286290d0e)) (q (w 0x4e428c50978502 0x2d22857c3ab0762 0x41cc4464b49838e 0x41ce216850d1f4e) (w 0x18f27d3cfa71119 0x189c0e384010c06 0x1a8482882d7111e 0x14348398fa70cd2))) (q (q (w 0x42ba839ca03085a 0x18244488281212e 0x35a450183790cae 0x223a7d3cfa720e6) (w 0x41cc7d388911692 0x230c691887d1406 0x1dfc3a590749693 0x41246b44d238ef6)) (q (w 0x170c8204b499692 0x1b3c3ba86fa9f4f 0x139c855845d206a 0x76439983dea083) (w 0x1c54390830087bf 0x2d265a4897aa093 0x1134076849d0dad 0x10740ed805903aa)))) (q (q (q (w 0x1b0435e8ea483ab 0x41d611486e6a0e7 0x399437d86cd146d 0x18940db83f309c2) (w 0x1e5c32a860919f6 0x28c421c50978d42 0x2cb43c74a31886e 0x40fe81f8880965b)) (q (w 0x2242857c7931aad 0xde48578fe19fc2 0x388a857c87d1ad2 0x1c5416f8779032a) (w 0x410451b50b18e36 0x1cec38a88452162 0x21ec85687930cea 0x30b473188851d3a))) (q (q (w 0x18140e38ed31e1e 0x21f4857888d111e 0x2d2406984f3207e 0x3f82422c8c320f6) (w 0x415c38a87171ad6 0x18343c988851302 0x1c5c39d4c2d86f2 0x414433482d70c4e)) (q (w 0x10b47f087930d42 0x280c43e8379185a 0x35a483d8b490a1a 0x2322422c8451186) (w 0xfe483048c381be 0x35a6361878e985b 0xa3a422c8451125 0x1e446ab428f89d6))))) (q (q (q (q (w 0x3c2406f8b489ad7 0x42343c74845908a 0x2d262d88a271e5a 0x3b4e21f847107e5) (w 0x3c262ca85cb0bf5 0x21126ccc4cf1b31 0xde45a44f0f8006 0x40fe38a86349fc3)) (q (w 0x37d63048df519f5 0xdf42e18b2d0a5d 0x410620e800e965b 0x1aec180836f0f1d) (w 0x3bc32780ed0e4a 0x1ccc513853107f2 0x2c2429850618b62 0x2c262d88fe1144e))) (q (q (w 0x2ede51b8bb70431 0x369a83dc71d0ef5 0x3abc449508d81de 0x2ec60ce8bb0a15b) (w 0x1ccc449865d1d5d 0x1fe2757c39f062e 0x21326b4cfa11ad2 0x42be81182d1034a)) (q (w 0x209c70c854f0a5d 0x1e4c39d454f9046 0x42c601e81d29c33 0x1fc43f38a9f03ee) (w 0xd041a683b106f6 0x42ce140819d13da 0x222a85ac62f0302 0x42d639990b51c32)))) (q (q (q (w 0x1e3c3618ddf153d 0xb441a0834d0746 0x16c40fb819d00c2 0x18bc8598281033a) (w 0x377e3a48958953f 0x222c3c9859b1761 0x42d43318885153e 0x21f44468891110e)) (q (w 0x3abc787889310fe 0xc42d34a9f9102 0x18947ff823b0ede 0x3abe1f38a150e76) (w 0x28547ff803119b1 0x42ce304865907ce 0x19543508df51ba1 0x165c2cf845ca16b))) (q (q (w 0x130435d86e8a16f 0x222c4488d050502 0x3abc70c88851ad6 0x21f4443872b0cae) (w 0x3c3c54f86091126 0x31060368c40953f 0x220a757c17f10d1 0x42ee44090b98616)) (q (w 0x1b343814a9f953e 0x2ad40188524a17b 0xa4c4df50bf87e2 0x2a7c4494293878e) (w 0x1ccc32f9076937f 0x13e43dd8b9a953f 0x17b42598ea5144e 0x19642224ea58b62)))))) (q (q (q (q (q (w 0x17b2860c29b07ce 0x13e45cd50c39ca2 0x31027f4c5e71fd2 0xc02620c1e3083a) (w 0x41cc4ca50c58556 0x2232863c5b10a6a 0x123479d50c9833a 0x14d44ca84f91296)) (q (w 0x16c46148ead0a62 0x432e39c83209e77 0xb345da81df2189 0x1ccc19f836716aa) (w 0x43360ef8218a18b 0xdbc44683010d5e 0x1d2c343878d1086 0x1dec3bf87210e7a))) (q (q (w 0x4002867c73310fa 0x3a92800c6870dba 0x4438882b11ff6 0x196450b8fff059e) (w 0x210c446860907ce 0x224451188852002 0x17b42b790cf0f32 0x43142d888870bd2)) (q (w 0x3c3c317887d2196 0xe5480750d190fe 0x5d40bf887b10d2 0xe54860500f82de) (w 0x5d420a886910f6 0x117444284ad098e 0x165c2cf8f610bce 0x5bc2d890cf0ade)))) (q (q (q (w 0x221c862900f1122 0x1824864500f9e1e 0x3c02d8abd03e6 0x6f41e18cc3015e) (w 0x31040b189730602 0x21a443d8091072a 0x221425684c702ea 0x167c7b085e708ba)) (q (w 0x1ccc2b787670b2e 0x5bc2d88f0f110e 0x393a3b3c7991122 0x67442182d12002) (w 0x31067fd8cc892e7 0xb3c00887110562 0xf9c32c8a171ffe 0x3c3c443887d10fe))) (q (q (w 0x94c3fd4a178c12 0x3a5422a82af13a6 0x4e42ba8585059a 0x22142608f61092a) (w 0x40a44b9888d142e 0x1e64448876702ea 0x3bc86290d1201e 0x16c443e887f0ea2)) (q (w 0x1d9e44089bf2196 0x1fd432c8b6f1109 0x132c35d82530c92 0x223430489951296) (w 0xb340cb819b033a 0x14d44b083f9059e 0x1ccc2d887670a62 0x1d9e43f887d1102))))) (q (q (q (q (w 0x3e841d690990761 0x285e0cd8ff892e7 0x393e2e8809102d5 0x3ffe30486591429) (w 0x403e35683ed0c55 0x337a4dfd0cb137d 0x17f266fcad70b86 0x127c24b85c3064e)) (q (w 0x77c36886531e32 0x1ab45da821908ba 0x1d24421888d0d5e 0x1dec34387210e96) (w 0x21f443f8d0d20f6 0x222c2cd879b0e66 0x221284ccf0f110e 0x3eac44690b30fb6))) (q (q (w 0x3bc1218711033a 0x43145aa82cd05a2 0x222c4df9099067e 0x21fc43e8881110e) (w 0x82a3b3cf0f0ece 0x57c69447db9bce 0x1ccc71d415f935a 0x12e437249bf83b2)) (q (w 0x219c68e90409c77 0x3eae39287270582 0x2ad2820c27d1f41 0x2aa284cc6090362) (w 0xdbc35d80ed12aa 0x4184384894b0f12 0x1f6a554c7330b62 0xb3c43381950942)))) (q (q (q (w 0x764155872512aa 0x418638e8e088fb7 0x2cc44df8075001d 0x1ccc39282c10fb6) (w 0xc0454890788fb7 0x2e0a548c7332086 0xdbc70490610236 0x41e615882cca0c3)) (q (w 0x42ce1a183530ff1 0x41061d690410765 0x1a2c1e684b908dd 0x13e43a2855aa183) (w 0x1a2c71d50c58b76 0x1fe271dce9f08aa 0x26f2865c34706b2 0x6960d28e5f07aa))) (q (q (w 0x1eec42686c31c75 0xb3416882b10346 0x13e473e882a937b 0x433e24a853116de) (w 0x1c7c66a50d18b62 0x1efa869c6a7178e 0x25ce4b99041041a 0x1f6c86ac1092025)) (q (w 0x182432d83d9137e 0x1f6e3888d7287b3 0x26f286bc4030a66 0x43660d28495069e) (w 0x21ec1ec888d21ae 0x10b4440852719be 0x1bc0ea50d79122 0x14da0eac6670212))))))) (q (q (q (q (q (q (w 0x1dc2fc844d0b52 0x1f6c0be886909d2 0x221c333816f0b36 0x14de86b88851e1e) (w 0x1f6e697817d10d1 0xcfc16689610b52 0x14dc3cb866120ee 0x166c440873302de)) (q (w 0x209a29bcf0f110e 0x14d429985bb1cfa 0xf6444690d90806 0x12544b98cdf10f6) (w 0x435e4488527085a 0xa140ca8ebd0415 0xd3c1d982d104d2 0x2214333889103b2))) (q (q (w 0x21fc29b888121ae 0x42bc4464ebd8ece 0x65429983710806 0xb34168837b0e22) (w 0x3c3c443859b075a 0xc040af887a86e3 0x3eac1d6836f06fa 0x41dc19f8371110a)) (q (w 0x1ccc75e87970cc2 0x221c2cd888103b2 0x1d9c43f85371e1e 0x16ec204415f9106) (w 0x218429783cd0c26 0xb444de87110086 0x408c0d28495059a 0xf64446834f06e3)))) (q (q (q (w 0xf66448842d0a4e 0x1efc44681a50f6d 0x1aec36182cd1df6 0x5340a7878f13a6) (w 0xf6443d80f901e6 0x172c2b644099122 0x38546eb845d1e52 0x212c325871d0e46)) (q (w 0x404c6cc81d50dae 0x199c0b98fab10f6 0x1ccc0b78409110a 0x3c3c443859b03b2) (w 0xf6444041d581de 0x1aec77d888c87b3 0x170c3db878f034a 0x21ec07c80f306fa))) (q (q (w 0x754448897307b2 0xdbc70d43d99102 0x22143338fab0602 0x76439981d507b2) (w 0x166c43f87671102 0x7560778f0f110e 0x1c2c56b8a9110f5 0x41dc19f82cd0556)) (q (w 0x1ccc0ea87970cc2 0x21fc3b3888103b2 0x3bc78788870b36 0xf6615f830083ab) (w 0x57e44181d502bd 0x22144468e5f21a1 0x199c32d89611122 0x76455485b10cc2))))) (q (q (q (q (w 0xcfc1d38dce83ab 0x102615782cc874f 0x75644581d51101 0x15bc1d18a55074d) (w 0x3d842608a2306e2 0x196c4488885111a 0x2aa42d886610cce 0x57c44581d503b2)) (q (w 0x21fc44087671106 0x57e3b388810612 0xeca08dc11b15d9 0x7561a682d1043a) (w 0x21fc0af8d851105 0x223472f8eb286e3 0x1e2c3578041049e 0xe4452782ed1752))) (q (q (w 0x1cf40f4828d06de 0xcfc3bd877f063a 0x259c4f8887b064e 0xa3643f82ad05c2) (w 0x3c241d1cb1308b9 0xe9e43d8327199e 0xa3229bc79b0bba 0x18bc2ee879b0b36)) (q (w 0xdc40af8f0f110e 0x1aec0d68df8851b 0x14743c48cb70c3a 0x1c7c39e874b1a3a) (w 0x1dec3bf907b0e2a 0x1b2c33089e68ecf 0x179c22e8891095a 0x15bc2cb859f1ec2)))) (q (q (q (w 0x3c3c443842d0ece 0x11723b3c88b0b62 0x192c20a8a8f0d66 0x1d243c486bb0c92) (w 0x41ec38a873d0e96 0x1efe333877b0efe 0x21a415080772075 0x11740b7817f095a)) (q (w 0x165c2cf85e90bce 0x1d9c44287bf0ade 0x222c2d88f0f110e 0x259c43d831d0f7f) (w 0x27c419f837105c2 0x26f60af887f051a 0x16c47b081391445 0x16c44a58b4893cf))) (q (q (w 0xbbc022853494ab 0x1fa40024a9181fa 0xe1c3fc87f50f6e 0x318c43e866714aa) (w 0x3ffc4468e5f1522 0x16c426589e7110a 0x88c4de87991122 0x222c4d4819513e2)) (q (w 0x221c3178371051a 0x57c43f82ad1e1e 0x18046d2845c800b 0x21ec1938f0915ce) (w 0x283a146c59b0bba 0x2a824decda71996 0xc5443e82ad1dae 0xdc43ca887f02be)))))) (q (q (q (q (q (w 0x216484d4005800a 0x1c7439e8eba82bf 0x1541ef43718e2a 0x196c3048dfb137e) (w 0x192c250845c87bf 0x148c54783ed0c9e 0x1c5438f874b0e92 0x3c624f3c65b0c12)) (q (w 0x1c74390873d18f2 0x2d2614283b29543 0x2a8639e8c491541 0x3bec1fc86bb132d) (w 0x62469749979bf6 0x218e0ce88629893 0x2aa263cc3ed08b9 0x37e63308dcf83b2))) (q (q (w 0x2b462568ad10879 0xf241fc8eab10cd 0x3fda433c43d0876 0x37ee21e843b079a) (w 0x316270ace730871 0x14d44ca8b6f091a 0x39ce3d78fda98b3 0x252a75dc1df1541)) (q (w 0x31644ca853104a6 0x1e4c6ac8ada98b3 0x3bee7a681f69d7b 0x35a275ecd6b1d79) (w 0x35a682083530686 0xec2018e150a5d 0x115441587bb16de 0x17442e5845d08be)))) (q (q (q (w 0xac0544e158b52 0xf7c1904f09805e 0x1c7c2918f0907ea 0x115c1cf842d0b36) (w 0x3d36048888b09ae 0x26fa7d5cf0907e9 0xe47d58eab040e 0x223486084550f76)) (q (w 0x10b4448852707be 0x1a1c198877c840f 0x5a43738103024e 0xeac1b787871c9e) (w 0x3d34103887d0502 0x115c22d84d70122 0x385409881330a4e 0x35409a8129218a))) (q (q (w 0x224443f849501b6 0x21a400280d30b36 0x221c445816f02fa 0x14045a849bf9e1e) (w 0x3c3c4438f4d88ba 0x1e1c7b186e69f57 0x3f6e1bd8373074a 0x9f41398f970ff1)) (q (w 0x3e5e09481331fba 0xf84165871110c1 0x3e847ed86e7044e 0x205c7cb83a50f0e) (w 0x1154413882b0f76 0x4cc4df8fab08be 0x35409a8129218a 0x224443f849501b6))))) (q (q (q (q (w 0x3c3c445800501a6 0xb2c0cb87f4874b 0x393c077896116de 0xa041d5836f06f6) (w 0x135c048820710fa 0x166c70a8f4d1122 0xf82103cf0f110e 0x14bc21c8711164e)) (q (w 0x205c5b784030076 0x20ac3dd8f971f42 0x81c22f8455104e 0x5f443483a51852) (w 0x4314098813302de 0x36c06a81350252 0x222c448887f092a 0x81e00280d31e1e))) (q (q (w 0x7dc2348227174d 0x289459a8b791bf6 0x22442168869168e 0x1aec2359036874b) (w 0x23c13387af100e 0x2d541dd87d703be 0xe9404e8293030a 0xc242fe887d095a)) (q (w 0x81c44183950f36 0x38540b781470ea2 0x35409a8129218a 0x224443f849501b6) (w 0x3c3c443888b0b36 0x3aca103c00501a6 0x283c07e828104e6 0x1922235cda71b3e)))) (q (q (q (w 0x1c5438e865303fa 0xd8432d8edc83fb 0x7f43bd89591d52 0x126c24b83a510fa) (w 0x221c2cd875109ae 0x7f6256879b1e1e 0xf243eb846f100d 0x1ddc29181850d0e)) (q (w 0x13bc3a48501013a 0x10b40a381fd08ba 0x220c3cd85fd095a 0x222c2cd8e1502de) (w 0x148a0c2cf0f110e 0x1f5e23884751b46 0x220c3cd85fd030a 0x18bc103888108d6))) (q (q (w 0x3854098813302de 0x35409a8129218a 0x224443f849501b6 0x3c3c443888b0b36) (w 0x39d2098c00501a6 0x22320c2c7870dc2 0x3a7c71d8e1507be 0x21a43fd8189030a)) (q (w 0x9cc201837310fa 0xeb4140828504fa 0x3541a789fb0f6e 0x10b4069852701b6) (w 0x4c44488973092a 0x21fc78788870b36 0x14c20c2c88b000a 0x26f2103c5bb09f2)))))))) (q (q (q (q (q (q (q (w 0xa0413987f50fd2 0xeb41d88341069a 0x18bc0c2888106f2 0x4c6098889110fe) (w 0x1d2435d8bd10eed 0x2d5422e81df1806 0xa4c26b84e30776 0x38542fe84ad074a)) (q (w 0x3c3c443859b0ea2 0x1e6c0c58891092a 0x616184887d072a 0x13e429789690a61) (w 0x36c06a81850b76 0x6160a380d305c2 0x11d43a481fd08b9 0x221c2cd8d0d0ef6))) (q (q (w 0x29a1d2c79b1e1e 0x4740898047012e 0x14042b6816b0a46 0x13bc22e808f0e92) (w 0xd9c216852703fa 0xe941dd83b516aa 0x1e6c0c58e150bfa 0x1f5c78788870b36)) (q (w 0x221c2cd8e150bfa 0x44e3cd818b1e1e 0x432c0fecee90fe9 0x1edc3d883811072) (w 0xcac3c687130d86 0x16ec27c87451d3e 0x224424a862f0226 0x35406d8881055a)))) (q (q (q (w 0x34c0988883030a 0x44e445887f000a 0x624098cc1110d1 0xf8c22e8d9902de) (w 0x147c66c88830a02 0x224408988850a6e 0x166c43f800501a6 0x51c78788871116)) (q (w 0x6160b787da8227 0x1edc02fc05f10cd 0x9ec43e87f90cc2 0x17f443484ad04fe) (w 0xcae3cb859b1a5e 0x19843db84bb00bd 0x9ec43e87f91366 0xcac0c4886904fe))) (q (q (w 0xeb41d9837b06e6 0x221c2cd8e15030a 0x4274297405f9e1e 0x9ee2dd84f918b2) (w 0x3b9473a8709186d 0x166c02f85bf07f6 0xd3c13d8f0f110e 0x18bc17080db01aa)) (q (w 0x21fc0a3800501a6 0x7ac0e8405f8db6 0xd3c7ee82cb179a 0xde415687af0fce) (w 0x3d406d827b941e 0x17c4408da701fa 0x17e43f80050c5e 0x221c02f828d1105))))) (q (q (q (q (w 0x17e3cb81471e1e 0x2d2c38c87231661 0x2214425865f0a3e 0x34c089805f0657) (w 0x221c445859b000a 0x2da443f405f9e1e 0x1ba43498f8e8227 0x20ac41b84b90dd6)) (q (w 0x1ec407c8b6e874b 0x265c550895887bf 0xe9422f887d03b2 0x76644884951056) (w 0x261c41b819703e1 0x1ebc3fa87e703a6 0x13e474f88330d86 0x36c06a83df03b2))) (q (q (w 0x220408988830f36 0x14317896717ae 0x3c3c443859b10fe 0x220a0ecc8910b86) (w 0x364456d879b0226 0x1406981d9110a 0x76678788870b36 0x335429186a9012d)) (q (w 0x129c2ed87490a02 0xa942fe80b1015e 0x16c51284ed031a 0x39ca235c7970b36) (w 0x6742358c5901f2 0xc2443e90b5111a 0x34c317852705c2 0x170c78788870b36)))) (q (q (q (w 0x76408988830db6 0x1406a80db10f6 0x3162089c42d10fe 0x18bc089888101f6) (w 0x21ec0ec86db0b86 0xcac43f800501b6 0x166c02f887b03b2 0x221c00280d31116)) (q (w 0x4d47b0405f9e1e 0x373a089c5b11446 0x9dc86341d98cce 0x38f486481f28657) (w 0x14d42788045007e 0x3ffc446446b8a62 0xb2a25dc195033a 0x12ec7fd87111cb6))) (q (q (w 0x16c40ec887d0656 0x36c17088851122 0x17c448811301aa 0x3c3c002887f110e) (w 0x13ec791432b828e 0x207c09a8fe88faf 0x36c3d787bb1d4a 0x22041568a910fae)) (q (w 0x44c2d8862f0656 0x1443f805f1122 0x15bc07c846a8657 0x3540ba85e91d4a) (w 0x18bc0ec887d01b6 0x3c3c443800501a6 0x221444885b110fe 0x1402f88910226)))))) (q (q (q (q (q (w 0x220207cc32b10f6 0xcac43d80f912ce 0x2b7451340f990fe 0x31646648043206e) (w 0x18bc0a380db01aa 0x16c4787888701a6 0x2eb460c41d985c2 0xf7c195cead0bda)) (q (w 0x21ec06d80d502ea 0xb2a0ecc5b103b2 0x11ae1a78b090e22 0x165c2cf905908b9) (w 0x2d540f88a9f04d2 0x21f425d865f0f32 0x35423547db90fe 0x12ec32f814701b6))) (q (q (w 0x221c6fc887d110a 0x2e64644446b9e1e 0x16cc7568fcd0f1e 0x11ac43d896b06fa) (w 0x6f40ef87db1106 0x764442865f1552 0x221c0028df910fa 0x1b6c2d8887f1e1e)) (q (w 0xe1c1c081fc83b3 0x1d9c52a833f20c6 0x1e6415685dd0cc2 0x1a84537888c83fb) (w 0x14944b183c90d0e 0x12bc862882a88d7 0x17a42f38129096e 0x7f443e846b0ade)))) (q (q (q (w 0x9ec3d888830f32 0x221c069862f01b6 0x16c454887d71e1e 0x110c41841fd855a) (w 0x1b340ca870301da 0xd845aa82cb151e 0xa8c3df833f06ce 0x220c18e87990cbe)) (q (w 0x221432f8a5506f2 0xab44b3887b03fa 0x177407c81d91102 0x17e43f800500be) (w 0x289a07cc2811b71 0x252c3c781bd1fda 0x7661bc85b1141a 0x3af444581131121))) (q (q (w 0x1478780d3110e 0x3e443e411380be 0x220c75e888b061a 0x7620fecd4f0f2a) (w 0x220c0fe8881055a 0x22143318d4f0f2a 0x222c43f88910226 0x3c3c443805f1d7a)) (q (w 0x293a002c00501a6 0x12089c387037e 0x26ca002c05f1ad6 0xa14436405f8b0a) (w 0xafc55641d98502 0x4124180877b0eee 0x166254805883fb 0x2e0c342842318f1))))) (q (q (q (q (w 0x194a13dc74906e2 0xe9202cc42300b2 0x11ae29884f916de 0x1ee22d9c0fd179d) (w 0x316c176878d0a56 0x3f543db83810e8e 0x2ec23b3c2ad0b66 0xcfc42347b981a6)) (q (w 0x2b9c40984528f7f 0x8623edc9ad0c02 0x1a1c4314831a026 0x20ce66d8777123e) (w 0x211c430c0d316f9 0x393416848679762 0x1aa48324969908e 0x265e3bd877f0e96))) (q (q (w 0x26f606a80db0f6d 0x432a4dfc3f51bad 0x1d2c41849bd937a 0x1dfc3bd86af0e42) (w 0x29561568b7a9063 0xf9c3358dc71a81 0x36c72f4a9f8d42 0xb441588c009543)) (q (w 0x165c280851c955b 0x6600c81a895bb 0x2c2634383c9182d 0x2cd635086551be9) (w 0x3e62430c86114dd 0x1c345954bcf896e 0x32cc3154b2b89e2 0x148c0058cb69807)))) (q (q (q (w 0x1c02169c2d30586 0x21da608c6a90462 0x1ab422e4877898e 0x30de65b851c9833) (w 0x1cea62cc7771a3a 0x1c7417f4c898cea 0xa2c03187b09967 0x44c11083810fea)) (q (w 0x293c0f98e830b66 0xab40e38f3f1e9e 0x1cac8564063833a 0x2234031888f0cba) (w 0x21f41cf86db0e72 0x28ca031d0852032 0x1c6462c4d2f8346 0x1d2463c4c598e2a))) (q (q (w 0x32da46bccdb11ae 0xc444414d998012 0x247c7a789209b73 0x20ca466c8cd117a) (w 0x29ba419c8670e3e 0x1a1c291891f8792 0x1dec3bf8dc78e3e 0x2ec40698833067e)) (q (w 0x1c3c7118cd49067 0x166c4338b7b0e3e 0x371c3bd4dcf833a 0x34c6e7833f1a1a) (w 0x1f6a6e3c59b1762 0x14723edc59b077a 0x34c7ac4dcf8e3e 0x12943804df58a46))))))) (q (q (q (q (q (q (w 0x37ee26a8d971bf3 0x38563158f670a45 0x135438086cf16a9 0x1e12726c3611926) (w 0x1e161b08b551926 0x1d8272dc1c71685 0x39ce747887b064e 0x124c3a4901d08ba)) (q (w 0x166c1b28d0d0d4e 0xd945be8c209ceb 0x2daa5bec4930e3e 0xf5430c4c2183d6) (w 0x2d546914ea5833e 0x1fdc6db82189a47 0x1a8438e874b035a 0x75c0764db78cda))) (q (q (w 0x109c39487370cc2 0x2c00486030586 0x148c1e483f50c2a 0x1a1c19f82cd01a6) (w 0x1d242808cd50ef6 0x3ace10b859b08b2 0x117435384e10e01 0x3ace1518b251d66)) (q (w 0x34062884b05a5 0x140466a87290586 0x2212169c59b0e92 0x19e476ec88f1ce2) (w 0x1cdc169845d1cae 0x3acc35d86cd0c16 0x85c1518527055a 0x2234170859b1a46)))) (q (q (q (w 0xb4e184888110fe 0x204c4b186a708b9 0x166c68e89be8e6f 0x3ace7478986937f) (w 0x1dec19886a906d5 0x1d24280856d19aa 0x36dc46b4ee58b36 0x3ba678b816a9b6f)) (q (w 0x1b440f084230ca5 0x3c8e26785f69e2f 0x192a7a6c0c101cd 0x17da7b3c3c71bce) (w 0x2d0c4424f8f89b6 0x26fa7ccc1c71f2f 0x1dec3538fab8e3e 0x1f6e2cd87db1a1a))) (q (q (w 0x42547f4c3bd0c01 0x3fa47324fed8ef6 0x1c7c4df851d1b4a 0x1f6e2cd87db1fda) (w 0x32dc7f4c71f1bad 0xb640728d0d0ef6 0x3fde36c87009fdb 0x2aa6eac4d51ba9)) (q (w 0x17dc0c7802b094e 0x375437a8cb7012e 0x258c66c84d515ce 0x3fb2253c59b0e6e) (w 0x39dc25347378b36 0x42546d28faa894f 0x1c5470c49638b36 0x166c3348cdb1b4b))))) (q (q (q (q (w 0x166c6b78b50a077 0x1d245ad8adc9adf 0x1dec30e8fe896b7 0x375a7f4c59b1a1a) (w 0x166c63c8c191b46 0x1dec7f48da49833 0x3ce45f84da38b36 0x294c5bd8c13079a)) (q (w 0x2eda6d2c605033a 0x2bfc8064fe99cee 0x37ca57fc1c70802 0xe043fc4df3a12e) (w 0x252a831c7b7201b 0x33dc4a7893d05d2 0x41de1628004a0cb 0x1c4427c86c51b49))) (q (q (w 0x2214842c93d1ce2 0x21f436d87510b62 0x4276002888ea12f 0x425e84b90ad858a) (w 0x3692857c005117d 0xf542dd84552006 0x294c7bb908508d2 0x142418921119a)) (q (w 0x22f44808833216e 0xb1436d8751212e 0x2c9c7614833911a 0x1446848cd8e22) (w 0x84c14b802491a3 0x1c7c0728c369203 0xd942498b7d0efe 0x1c043548024964f)))) (q (q (q (w 0x21a436582a50122 0x5bc4478c3788ba 0x179c2f484ad0986 0x16c4593856f0b3e) (w 0x21ec46888831026 0x20cc43e8e8f1f32 0x222c4198853110a 0x2c9e8598eca91a3)) (q (w 0x369625b85850bdd 0xdd4765c26b0761 0x209c80b4375964e 0x3ab42578b27975a) (w 0x6042d88c290bda 0x2b32458c8b11f33 0x87430d8617085e 0x26cc85983b317fe))) (q (q (w 0x209c73b8bb70486 0x17b42f484af0ade 0x30a40c08bad1b4a 0x1b6c29387511576) (w 0x20cc46888b11f32 0x17b47288b26885f 0x604458cead1067 0x22dc566c5b11852)) (q (w 0x223444588d1085e 0x30042b7904e885f 0x23467878ead0bd2 0x2d44688c010f7d) (w 0x34c59585311ff6 0x3ab42f4856f1762 0x21ea3dfc19d1e1e 0x34c72548d1958e)))))) (q (q (q (q (q (w 0x3a7a595cbb10eee 0x21a45fc82a517da 0x330425686db02fe 0x11a4595856f0bce) (w 0x294c60983c90d0e 0xb14002888f0c0a 0x10b42d887bf033a 0x304c44747bf9106)) (q (w 0x11746f88f170332 0x1a9c61c878d001e 0x38c0728bad0d0e 0x41ec38a873d0e92) (w 0x124c5be8bb70efe 0x15bc43f83651cee 0x2df62d88ead0bd2 0x31d40e3836f1e59))) (q (q (w 0x5fc61b8869111e 0x167c2f384ad02de 0xd944cb856f0b2e 0x2df40b7887b10fe) (w 0x1efc4418e8f0b62 0x1efc3e04b7d90fa 0x10bc4418b7d10fa 0xe2407d89e8885f)) (q (w 0x222c217888c8f7f 0x16c461488b0885f 0x2df60c0887d13d3 0x1d2422e442f885e) (w 0x1e1c7d48b6a97db 0x18141d983ad06e6 0x10be217888a96d7 0x3b2a600c65f20b1)))) (q (q (q (w 0xe048474c3786f6 0x30e615685b30fae 0x21aa1ddc3bb0e01 0x12642f6816f1dd2) (w 0xeec256849d09b2 0x33dc630894e8777 0xeec46c88f511d6 0x2cd41f38c791872)) (q (w 0x1a8476d82c51bea 0x1d243a5871f0e2a 0x1e2435d89af067e 0x336c39e878d06de) (w 0x2db469b43bb8b62 0x19ac1e487011192 0x2cd484d8e151926 0x26bc350836506ce))) (q (q (w 0x336c3a5871f0e3a 0x1e2435d83bb1106 0xeee2d88cdb0e7a 0xb2c2d98c271fa9) (w 0x232615687d71872 0x167c2cb878508b9 0x1aec8358700966b 0x2cd417f873d0f12)) (q (w 0x12b444185b10d42 0x16c41dd856f0bce 0xd9c1b28f1e8777 0x1a8466d89af0e3a) (w 0x10bc1dd887c966b 0x2d7c16e85228777 0x9a4729870085bb 0x1e2435d81810766))))) (q (q (q (q (w 0xcfc66d873d0d42 0x29425b6c5b1135e 0x10bc1dd8b6d0ade 0xa5c10c43bb9116) (w 0x10be5ca8cb0852f 0x5fc0ba886d112e 0x5bc45a836116aa 0x21bc217889894a3)) (q (w 0xd845aa817f02ea 0x61c056442f918e 0x3acc44b8b6d811e 0xd845aa886d172a) (w 0x16c446088b51502 0xcfc431888c984f 0x7dc85881f09873 0x1fec0cc82791826))) (q (q (w 0x2262630c7bf17ae 0x11543f68c6116da 0x90c5ca8bad104e 0x2a041b08b5510de) (w 0x30e446988cf118e 0x1a1c2f68e51184e 0x1ad423f847508be 0x10ba44cc5b1047e)) (q (w 0x22640b78a511872 0x8fc35a847508fe 0x784213442f8d0e 0x2f1c342864b0c92) (w 0x2ba45aa88bf03c3 0x149c46088b508ba 0x219c36e892a9133 0x16c42f6833f1872)))) (q (q (q (w 0xcfc433888c919f 0x2dc40f08b5490cf 0x226443388c708ba 0x1d242d887890d76) (w 0x1c5438e871f0e7a 0x1ce4293842f0eee 0x10be1b2888283c3 0x19220f0c3bb03c2)) (q (w 0x9424b84d30d0a 0x42ba44ccb950126 0x29462d888c115d2 0x233c5b6c00516e1) (w 0x1c7c2d8878914a2 0x233e22b89590e7a 0x2d540bf889910dd 0x219c4638b7106ce))) (q (q (w 0x1aec52888cf02de 0x1c5439c85b10f12 0x1d2c39e871f0e3a 0x784217845712b2) (w 0x24c01241e18776 0x12b44368093972a 0x17a42f3816f02fe 0xd841b38b551576)) (q (w 0x15bc29388b5216e 0x36c62048678b3e 0x1c4415682b112c2 0x6745bd817505a2) (w 0x3322436c8f3118e 0x258400f8ffb029a 0xb4438889d30562 0x2324423819d16f6))))))))) (q (q (q (q (q (q (q (q (w 0xd840498b54829b 0x131c437809386ce 0x21da437c4ad11a6 0x21bc0a6892b0126) (w 0x5bc256886d08ba 0xcfc2d885e90bce 0x165c2cf8867085e 0x24e1dd81e10ade)) (q (w 0x1eea0a6c8611761 0x1c3422a8ffb01aa 0x29bc30b8bf508c2 0x16ac2d7819d1086) (w 0x210c09985e90bde 0x1449441e190c6 0x1cf42d8892b15d2 0x5345b645ab8ef6))) (q (q (w 0x1c7c3bf86870b56 0x1dec39e85b10f12 0x16c43df901c829b 0x224454088688b57) (w 0x61c14948618b62 0x16ae2d5887b10c2 0x96422b85d702d1 0xa4c10c86b510d6)) (q (w 0x49c0b78235078e 0xdbc28f80e30b56 0x1d2c3a4814d0f1a 0x1dfc3bd871f0e7a) (w 0x24c2d8887d0a4e 0x2c3c447414d8776 0x24422e4259800a 0x1cf43bc8241015a)))) (q (q (q (w 0xdbc1db83910f1a 0x12b44688eaf0536 0x167c2f485e702de 0x16c40a6856f0b2e) (w 0x24e44183bb0126 0x1b840a6ce9f104d 0x2302120c3b32082 0x3ab47288241164e)) (q (w 0x6042d88c290bda 0x9061dd8093067e 0x153c27c8043144d 0x86c79d8fa11366) (w 0x22cc78c81df0432 0x268c1b786bb117e 0x1d2c3c6878915d2 0x41ec7eb87210e7a))) (q (q (w 0x15bc8008e510ef6 0x17a42f68ead1446 0x230455d81811852 0x2eb441342938a4e) (w 0xa4a14dcead1ad2 0x6042d88c291162 0x24e1dd80930482 0x258442780430a5d)) (q (w 0xb3481482490e22 0x179409a86e50dd6 0xa4e11882a88483 0x3543888eb90f61) (w 0x65c81482cb01b6 0x2eb4121882b1366 0x16c4756833f16aa 0x16c42f68e5117ae))))) (q (q (q (q (w 0x27045e98ae88553 0x2044002888f0a9f 0x3ab44648bad08aa 0x90c2d885ed1ca2) (w 0x22445aa833f06ca 0xd9443e887f0552 0x2e9c3858d068553 0x9042ba9029059a)) (q (w 0x9062d88585026a 0xb34165819b04ed 0x26543858707181e 0x964002888f0f12) (w 0xd9419f85b102ea 0x175e19f85b11192 0x21fa2f2c73d1869 0xaa41b2887d0bae))) (q (q (w 0xb1419042a98776 0xaa615488828643 0x2ba42ebc7091279 0x21861dd8890909f) (w 0xdbc44785ab0009 0x1dec39e8ae90f1a 0xeec43085e90ade 0x1dea2d5c2a90b62)) (q (w 0x9a45ef48619b9e 0x1a1c39e86eb0f1a 0x3d842b7877f0ef6 0x223a431c5b10982) (w 0x219e3bd873d15d2 0x71c5cd88110a9d 0x3ed44e08e9f0496 0x179c563888f04b2)))) (q (q (q (w 0x16c400288670ade 0x204678b845c84b3 0x38c072886b801e 0x1c7c3a48bb70a3e) (w 0x219c35786ad0e2a 0x16c43bf877b20f6 0xeec448887d04b2 0x3ed2433c0930552)) (q (w 0x16c819486d838e 0x6540da8449004a 0x2447ff8659082a 0x223c442845d07ce) (w 0x21be0b785b110da 0x179c46884ad203a 0x15bc2cb859f1d5e 0x21f4431825910ce))) (q (q (w 0x16c404983bb1122 0x220c2d5816f0552 0x9660e38ecc8127 0x24c1dd89e91181) (w 0x2032154c0930302 0x12cc14d45ab8422 0xaa40c085b10bda 0x179458540938126)) (q (w 0x24c445429b95d2 0xaa635e82588127 0x2222f2c2e1063d 0x2261d983ad04fa) (w 0xf7e5b780f307bd 0x177404987991105 0x4e409a82d090c7 0x2dec556884690cf)))))) (q (q (q (q (q (w 0x156c7164877833a 0x1c44158896101fe 0x4ac76b8c630e16 0x7dc01e88770266) (w 0x12f426086e314c2 0x67443385e703c2 0xf545c3403d82ea 0xc8c7b841e180ca)) (q (w 0x3ed44e0868d10ee 0x2eb46558bc91eee 0xf44478ead1446 0x3c3c16280051122) (w 0x1b8e3eb8fe2807b 0x1eec37189611521 0xe0474c48998fae 0x3c04513870d1296))) (q (q (w 0x2e5c44c8001033e 0x1b8c86848b188aa 0x7842c2857508aa 0x22c2371cf61092a) (w 0x2f2a45ac6c30d82 0x22c425985e70ade 0x22c645a878f070e 0x22d625e85850bcd)) (q (w 0x1b8445fc19f03e1 0xba42f3804320e6 0x3a7c2ba8a270a62 0x1b8c45884f91732) (w 0xd9418188810fae 0x224401e88b510fe 0xf62d8888d1106 0x1b8e35f840712f1)))) (q (q (q (w 0xf643e88630079 0x2402419cc291065 0x2df401e48b1811e 0x6042d88832807b) (w 0xd4c13a83b29067 0x2704125854e918f 0xba44ca454f9f6a 0x1e2412986c89193)) (q (w 0x3cac114813c8d93 0x1fe413c80811616 0x1d1c07981532042 0x153c4ca81c30e12) (w 0x21b47da89c115d2 0x202440688270d7a 0x17a42ba85ed0966 0x14c40218f008103))) (q (q (w 0x1941f0413d8a5e 0x233e2608a93086e 0x38f47ff82db0009 0x4f42788885111e) (w 0x15d426084b30102 0x17a42f688910ade 0xf443e88630b62 0x2042d88eac8103)) (q (w 0x3fe413c8df08103 0x1945c3802103ee 0x213c27d894b0f76 0x4f641387ed08aa) (w 0x401c0fb82e919e5 0x22640328b870042 0x125409e853108aa 0x90609c8240827b))))) (q (q (q (q (w 0x18ac31686090d05 0x7dc1e48687032a 0xa0c0338aeb0dd6 0x1e6444844b3885a) (w 0x4072431c5dd0126 0x20544678403027a 0x9042ba887f100a 0x16c47b08495116a)) (q (w 0x3c3c3a8886310fa 0x220c040803d0c1a 0x3a7c721854e827b 0x1c2435e886d127e) (w 0x1172120c5b115d2 0x3abc437840389a6 0x1dbc67a4805910a 0xb1416d8853100a))) (q (q (w 0x196400286251492 0x90444786091ffe 0x21ec1f385b1116a 0x5d4448887d110a) (w 0x1774049813d0f32 0xf6441803d0102 0x100438685550a69 0x20cc43e4081927a)) (q (w 0x6042d8803d1d5a 0x4e47dd403d807a 0x2e9c5e687e2827b 0x26a44f881a12196) (w 0x209c44c80db1542 0x430c1568bad1772 0x37c43c641a19d5a 0x186430d87070d1a)))) (q (q (q (w 0x22641ea8b87002a 0x12547b0857508aa 0xe2c3c74241916a 0x1fa47b5882a8aab) (w 0x24f4040870909f2 0xeb41238eb68103 0x91e5d6834f13f6 0x209c0448c072165)) (q (w 0x20163cc8d8e8113 0x235a419c27d0ff5 0x1bf4256849b1e4a 0x19b43cc82a3100a) (w 0x3d47df48058d42 0x10dc00b83e090c7 0x3544f8486f8876 0x233e2698dbc916b))) (q (q (w 0x22644028aa11119 0x2eb40d084551122 0x3ab4861803d0ea2 0x7a46c082ad0b62) (w 0x30720d0c883007a 0x19e4757828f16aa 0x23244e0428f82de 0xa3c4488fb50d7a)) (q (w 0x144479065110a 0x1efc43d803d058a 0xf40f48d810b62 0x22420d0c8830342) (w 0x1984442888d0482 0x223c7f086670cb6 0x252c3c7852f0c6e 0xf42d883791e5a))))))) (q (q (q (q (q (q (w 0x7a44c341a18342 0x17b2120c1a1007a 0x30a48618ead048e 0x25cc35e814c848f) (w 0x3ab48618081048e 0x7a41628005111e 0x20612081a1007a 0x2040a6c30510fd)) (q (w 0x16c40d08881007a 0x285201ec2410302 0xa4485e40818ce6 0x30c07341a19fd2) (w 0x3ffc0d780048483 0x22346e3887e848f 0x220a147d03110fa 0x371c44647bf9cea))) (q (q (w 0xeea402c79710fa 0xeee01e9031051e 0x238244cc80510fd 0xf449088bd1e6e) (w 0x23261cf831e917b 0xf404988bd2061 0x1e5c01e87be8127 0xeee04983bb0f7f)) (q (w 0xeea45ec9ef1101 0x21f21ddc7391192 0x21fc442888f15fe 0x1a8466a871f1a16) (w 0x2326049859b0776 0x23467268c791c29 0x343446488d906ce 0x1c7c3a4871d0f2e)))) (q (q (q (w 0x166c1dd86a119aa 0x1e5c686842f0126 0x232604983bb0d42 0x17f2469c16f0759) (w 0x16a46fd88d788a6 0x5bc6cf89a304d2 0x343419f8379075a 0x33543a4873d0f2e)) (q (w 0xeec440859b0d42 0x175a049c8c90126 0x33221ddcad70b86 0x175e49e894f09f6) (w 0x303c165819b1991 0x253c388870d09f6 0x9fc7a248c9927a 0x20d440b84cd07c2))) (q (q (w 0x10ec23088071056 0x13362df85bb0872 0x234246cc03d1115 0xd9c38e871f0e92) (w 0x220c3508dd119da 0x1e5c2cd803d051e 0xa3e46c87bf11b2 0x289244cc89911b1)) (q (w 0x31e46cb88d18312 0x37d420085a9099a 0x2214447887b1192 0x1b6c01e8f0f10fe) (w 0x374419f860d0f2e 0x1cf456b87490e3e 0x3852266c59b19da 0x133443e4237846e))))) (q (q (q (q (w 0x236404982e11132 0x6145b544cd851e 0x308244cc5a90b76 0x22640c283b10686) (w 0x175c2d485bb0f0e 0x2d0c12186c51d4a 0xeec3028f771dba 0x2214447888d1fd2)) (q (w 0x1e5c147859b05c2 0x21f446c8093099a 0x1b3c12b8700830b 0x33fc7f488412092) (w 0x10e22ebce77112e 0x21ec200876111a2 0x13542eb8885111e 0x2b5c1e483f118f2))) (q (q (w 0x1c7c39e874905ba 0x6143508dd119da 0x166c049828f099a 0x434a049c8d90f2e) (w 0x26e456b41858b36 0x42ac22e42dd96ca 0xb7443d8dd5099b 0x61416ec7970b36)) (q (w 0x139c4d6816f051e 0x23642cd87970126 0x12b45e8815e8127 0x2232147c5fd0c06) (w 0x22142ebc8911eba 0xa3a44cc093213a 0x16a42e18e6f064e 0xf4448884f0d7a)))) (q (q (q (w 0x16aa147c8850b36 0x153c0e1874704f2 0x153e7da8ae90536 0x226484e828f1105) (w 0x236439c80930d06 0x16ae3cd8882851f 0xf1a147c8d9051e 0x9a45a3836f031a)) (q (w 0x21f435e8b0b0f16 0x3434343873d1122 0xa3c2cd8d9d06ca 0xa3e447809311b2) (w 0x220a44cc1890bf9 0xa3e46c85ab051e 0x175a464c6871615 0x290c31d45d78126))) (q (q (w 0x32ac346868b1792 0x240c468c6050d7a 0x24c2eb88b7120e 0x119440345d7851e) (w 0x9f43f38b0b0dd2 0xdec1bc8ec3039e 0x1c1c020895706e6 0x39bc571863f1d3e)) (q (w 0x100446084950d7a 0x2d405d81429183 0x8a411580ff0b22 0x20245d387d3107a) (w 0x36ac23281c908aa 0x2c2c571863f1d3e 0x224414084950d7a 0x100446083bb1e6e)))))) (q (q (q (q (q (w 0x183401e8f0f0ea2 0xecc05081f681ff 0x20d411482270992 0x11946298807174e) (w 0xa0474f8b0b1b56 0x22dc48380a18d7a 0x1d442eb860d01fe 0x3fe1478093007a)) (q (w 0x223a0a1c34f108d 0xb40dc40ff81fe 0xa3e1e48b5e8457 0x166c14685c30535) (w 0x2d1c0c68e668993 0x22442cd88830992 0x234443e44c98b56 0x21f42648891111a))) (q (q (w 0x132604980ff11b2 0x1af414d8d6d0dd1 0x113c02584448537 0x54c231813e8b23) (w 0x14c42a787471ee2 0x3ed457489c10a5e 0x18042d4816f10da 0x3a7c37284ad0bee)) (q (w 0x1a1c14d82790d7a 0xf9c4308777067e 0x34c68584f10e3e 0x16ac448859b1b22) (w 0x1d440508890827f 0x4fc306842d007a 0x4fe08483008143 0x21f446c80a10991)))) (q (q (q (w 0x24e44780ff0126 0x92c76181a31d31 0x3a7c4e08bd70816 0x170c4b38bc91676) (w 0xb4a050c6050d7a 0x1ce418488811ce6 0x40c4187859b007a 0x23640498883007a)) (q (w 0x7a437180a081ff 0x28629b8891111a 0x2840a9c30f10fd 0x224444186bd1dba) (w 0x24c46c80ff111a 0x39c43c3894e8143 0x3a44345898281ff 0x14ac389429b8dca))) (q (q (w 0x18147388f3d0f02 0x118e0b78e1a85a7 0xb4a264cbb31cf5 0xb4e5a184c905ce) (w 0xde43c7852d1d45 0x18e2173c6bd1792 0x13322a7c7070a5a 0x13360c284e7206a)) (q (w 0x281c169887b110a 0x22342cd879706f2 0xb4c173889085a7 0xb4e05088d9111a) (w 0x33541fc8b090889 0x1cf4297867909ce 0xeec56b894b110a 0xb9e2cd837d0b86))))) (q (q (q (q (w 0x30c449e88cd10fd 0xdcc07f8787060a 0x1b1c5a1888103d2 0xeee3cb8ee481ff) (w 0x118c3cb876111ad 0x166c1cf82c50776 0x3fe07f8e708777 0x118e3cb859b0999)) (q (w 0x3fc79e85a90775 0xc1443f8463110a 0x223444082e710f6 0xb4c46c80a10126) (w 0x3a640d1887e81ff 0xdcc1bd83051d86 0x2c2a173c88103d2 0x21a414283af1c5e))) (q (q (w 0x16a42fc816f0312 0xb9c4ab89c10e7a 0x102c43d829b095a 0x1b8c59d8fa71d3e) (w 0x18142cd81e91792 0x3fc44688910d7a 0x2364050809305a6 0x166c6db8cec8143)) (q (w 0x2b8c174863e81ff 0xb4e81880fe8537 0xe24441879b0519 0x24c0f4898711b2) (w 0x27042e1828c85cf 0xb9c44188910f36 0x24c01e88d905a6 0x1e5c07f428d8142)))) (q (q (q (w 0x255c2a789c081ff 0xb4e35e83791b4e 0x9f440386931615 0x1040e78ec30fce) (w 0x100424a8ae30c7e 0xdec1b986bd1d3e 0x140c85f80e6839f 0x19cc6858d910e46)) (q (w 0x73c4ab42e78b36 0xb9c4428e6f0e0e 0x3fc44886bd05a6 0x24c0f4828d11b2) (w 0x273a0e7c2c50142 0x202146c6bd06f2 0x2242040cd0b0e46 0xc14440428d851a))) (q (q (w 0x204442828d05a7 0x21fc0d7830f1106 0x73c46c859b01fe 0x113a040c0a10126) (w 0x20444740938402 0x12a425281688103 0x49c0de836f0ca6 0xaf415d82ef05da)) (q (w 0x28638d82ab0e4a 0x2020e7c38f1555 0xd0c1d64201800a 0x332c176428d86e6) (w 0x199c71f42e7941a 0xb7a187c7230e32 0x28da1ddc77d1712 0x2362205c84b1022)))))))) (q (q (q (q (q (w 0x1792231c2010f7e 0x118c266c39f0e72 0x3aac3438b768a9f 0x41fc6358cd50c06) (w 0x17f22ebc7330b36 0x99c43d816102ba 0x5861b7837d0602 0x5f443d88b110d1)) (q (w 0x5841d6816f02e6 0x1e5c35386f30dea 0x21ec624909082c3 0x2b5c2d483f90792) (w 0x1cf475d86530a46 0x1ccc2cd871d0e3e 0x179644281df0d9a 0x33543bd833f02c1))) (q (q (w 0x21f444685d70bca 0x1b3415c87331cee 0x1e5c7f4808103be 0x220410088d90b36) (w 0x20420b0c4630a9e 0x1dfc83d87490d4e 0x3c7f482d90ef6 0x153c44087330f2e)) (q (w 0x2040b080e301ca 0x58646c82010b36 0x1c7c35a8e650a45 0x308c6ce877f0476) (w 0x220c2cd879b06ca 0x118e0b088d90402 0x2a0c78b83971ecd 0x13c2e88164872f)))) (q (q (q (w 0x1acc830845d04ba 0xc9c1cb8bb7046a 0x41ec3bf800f10f6 0x1d2438a879b06ca) (w 0x36746bc8e8f1b3a 0x23642cd8081007a 0x39407187390d0a 0x58423188830402)) (q (w 0x3f6a01ec2010f8a 0x3c008846b0b76 0xdcc07781090206 0x28dc1d583b32026) (w 0x8d614082b9067e 0x401c032819f0045 0x26cc22a87b1037e 0x4dc86290c1074a))) (q (q (w 0xd4c1a181390256 0xde46cf8ba90762 0x3f5c4d940238502 0x1df486290c10d0e) (w 0xd0c09c812b026e 0xeac1d883710436 0x8d4180836f1082 0x1ccc15c81e30212)) (q (w 0x3c9c43d80231102 0x3c14084950072 0x21f444688851122 0x97607287390d0a) (w 0xa041bc8fdd0045 0x11e43be4023892a 0x8c44082350776 0xf24596903710f6))))) (q (q (q (q (w 0x1c7c39384f10e46 0x2045a88cd90e32 0x21f439c86850b36 0x22144488495111a) (w 0x23641008161007a 0x8c069825c8047 0x193446c859b0102 0x8e0b0803d0402)) (q (w 0x1cf480e85c314d9 0xf64418d9d0a6e 0x2a42238233012d 0x102c1dd4161815e) (w 0x8042cd803c846b 0xb7401ec8d90046 0x26b40b7818509ce 0x8c46c87970b36))) (q (q (w 0x14041f18234830b 0x1c6438f87270e46 0x8d62cd8b5119b2 0x13a4045806d02c1) (w 0x5860b7817d10d2 0xae409fc1e3027d 0xdbc1bc88810e66 0x3c9c43d81610762)) (q (w 0x38c072800f083a 0x21f44488281046a 0x8c1008081030a 0x802011c03d11b2) (w 0xf601181e91332 0x6820b0c2171fd1 0x616333879709ce 0x3bf411ac2d70415)))) (q (q (w 0x1fdc36684d501da 0x19843bd8fe90342 0x166c73b8161151e 0x18d45db41a18f2e) (w 0x19840d087150e3a 0x166c73b8161151e 0x236404085270f2e 0x234a0b0c0230402)) (w 0x25c29141a1867e 0x2b4400780ad0a06 0x1c6035805b00e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,139103724535895),(3,220453289377796),(12,10773348923201055662093),(13,508966136890007593),(17,9335079439121337229399),(18,62871669684270893737582734),(30,9335079439118182834240),(36,75264155684704446714396840),(40,1035941177416278159),(41,74357498236005667501695111),(44,609136323133350497794323972231),(47,29319882625419318772744236),(49,5192923331459230501897484819423285),(56,299483877155943613932113387266356177608777),(62,227804543495808927872617447441),(63,74357793388417197140197542),(64,1139537163857109079),(65,418870503500283925),(67,53332622876737),(68,34155475169369098644021280),(70,539804728798110070748749037703),(73,8560226109437798326437),(74,609136323133382041685091147919),(75,13221855373),(80,38385880456150066664995794306518671382),(81,441397847418920998),(82,1783460090746355756),(91,77380144655278989490208928),(101,9187550532977523703905),(103,117661972979867),(117,14228553877),(118,1071984270166769830),(124,508960088569323561),(127,9335137994716412027049),(137,30240126918697),(141,5050929130352703849243490825650342),(152,648580473110831136),(158,51130982113313),(159,74357461157846294518292615),(160,192968183365676),(161,454900950122274857),(162,77380587593330981982445756),(166,12282306612),(169,12953395252),(175,5192923327529889708911492072898728),(176,76473450448206649755639895),(184,1013430327111630998),(194,626470506182443393436473532585),(208,103914653884478),(210,454903698095767557),(211,10773132750418941878293),(214,9335097462319832473769),(231,9224241334949502181530),(234,292763115857379348),(236,756683909819277361),(240,4169419077551936315397),(246,10773389486384832880644),(254,42540427923880029138430493289587458198),(256,1139527815793680471),(257,8597029514596345782420),(259,6107619350),(260,5111761501465225093730987721425028),(264,220455974060076),(274,67074571862063),(277,810742502202318989),(278,563003834994483255),(279,71335183677961894102442152),(282,70124671222156655263531144),(283,39216871107069651019518920144669016232),(288,98966449594500),(291,76473081517828775259480151),(294,30239925592079),(296,990909029768831124),(300,495452587550908438),(310,1783457341564592145),(315,1992383480595245744132),(317,2821385952321448669251534879840742422269190206),(325,33852284393686771224117264),(326,4362559520),(327,77380587570812985120424005),(329,8855301950424768430248),(331,1085469776657350801),(333,4058747614811174461495),(340,508963386433019926),(347,8388993063),(361,12148088886),(369,8523332621290513662121),(371,5963280989538140254817754913554472),(383,9445872513900143747260),(391,1040447525889581191),(396,382851052867166270),(400,136352328122421),(403,106113677393950),(404,67077793103919),(405,1783478785061494816),(410,119859586490514),(412,1108009767241474203),(413,563017031214342189),(440,1130531065322324030),(442,1819489987276906528),(443,35737819283487),(456,106115691282591),(462,105565935476894),(464,69219341839917901509337148),(465,77380587521267340966174880),(466,119687825511375798970826793),(467,77380587521257994244063262),(468,292766964349403167),(477,42041906563379013144375681031152746644),(482,8302025743298712903873),(492,9076653871010919268502),(495,14647138180724011819012),(513,981899631423725713),(516,32989308690452),(519,222660030251014),(535,139100905971776),(536,360328107061862407),(553,1085491219885859022),(554,224306412503116),(565,2292145044237039006886065057480708),(583,4058707082415199346758),(585,9445872513898734166197),(586,62128246087753),(595,2854839791214963490868506493451175984650166420),(601,5030631862141673035567899817091089),(605,8523355139278918459429),(612,3800421132488084480022),(613,6308732987),(614,92367097438263),(638,14757823148216879308818),(667,1139534414273323038),(672,122060220711062),(675,1013428127551529110),(681,84023517582450822507380754),(682,60479448145951),(684,1040449725718405270),(692,5071174397523272421231499501068471),(696,53332421550112),(702,3763586205431351590988),(712,1044949476249731207),(721,138553499295956),(723,66498779297098099254927508),(725,141304224555072),(729,391843407506776071),(731,436893149621911583),(736,67623992074276),(771,15033147477),(776,37782953708079925550268453),(792,9335137994716411928752),(793,4095641109555126394930),(794,74357830281905344559308966),(802,9335160511064878760114),(808,55531042119757),(868,110621214004751794283593791),(923,633901773084934050682777280661),(929,1040457421158785193),(937,563009333827764284),(943,68726725247036),(945,563000534513369133),(947,2292159899516661791140634542882820),(962,633901773564598933446817489085),(981,213856219611140),(982,53332018872340),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,77380587498711402630520873),(989,224851335888900),(990,7748447747163028619411),(992,12952453172),(993,3350793),(995,563000534983155748),(996,3186967),(998,3252503),(1000,1153060608666992819),(1001,3350807),(1002,5704687637),(1003,51682885427219),(1005,77380587534781988608737473),(1006,3252517),(1007,12080291861),(1009,62129655119919),(1010,391858252457369607),(1012,3252519),(1013,77380144848953015792959657),(1015,418877101442646084),(1016,216057927548972),(1017,37783101282032515427893269),(1018,217707194990636),(1020,222105241501740),(1021,224854020571180),(1022,167679415926828),(1025,3350833),(1026,76473450448213247698206773),(1027,216060075294796),(1033,9445872508950864896200),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1041,3318087),(1043,222657145061452),(1044,14647120165776485146642),(1045,217709342736460),(1046,218259904036963),(1047,224307217989731),(1048,5192923326018621713375473496744086),(1049,15089945594790326706222),(1051,1783487578738401321),(1052,222108194734179),(1053,3318111),(1055,192970331111500),(1056,105015642783903),(1057,486444288650321940),(1058,139096274690133),(1059,454900949786730537),(1060,959377234770149510),(1061,9335065928324669931654),(1062,18135842856281024290144260),(1063,508963389050642505),(1065,4295409716),(1068,77380587552798587014054061),(1070,8892362091552025682056),(1071,90716957876322),(1072,9445872497405590012092),(1073,1787976884513071108),(1074,8560329705973257527462),(1075,51130847756321),(1077,609136323133400058282623778948),(1078,508963389050380329),(1079,97926681115946059326627910),(1080,8855301925678172479529),(1083,250089278182088114108220383238),(1084,1080943079768596521),(1100,77379554490089513994674321),(1105,117658348167263),(1112,72845455396146612939251857),(1114,32989040254995),(1118,100059920695328),(1119,454889953395261445),(1121,900818887225442325),(1123,35737148137504),(1124,130299712036912),(1127,8560329695528098078856),(1132,1139533865322225751),(1133,9187527987482803634230),(1167,887268506998317097),(1169,270245118056177705),(1170,77682819079699906169593920),(1171,1157562001754161216),(1181,35738154885151),(1182,463922444504809545),(1184,8389378110),(1185,68725785419807),(1186,490934695480574020),(1187,67626139820100),(1188,563009333223923780),(1189,6308913214),(1190,463909248217432086),(1191,463922444504735766),(1192,68725986746399),(1193,2028384578034299038793861311807492),(1194,1071984270166614182),(1195,67077793439806),(1196,77380587633869427754893516),(1197,102265185853589),(1198,67624126308374),(1199,51681207705622),(1201,633901773527669425848631042248),(1202,34088551882774),(1203,47832447229983),(1204,66498778846676556148187172),(1205,86867928686625),(1206,6936791021115222950025),(1207,959382182840926341),(1208,959382182841196677),(1209,1819516376227160096),(1210,9445872513898734067886),(1211,1157564209166024768),(1212,60480052568134),(1213,16643711061),(1214,67626274054214),(1215,454910297179234340),(1216,128101158518856),(1218,12281446440),(1219,4295409704),(1220,74357498236005668642955430),(1221,12953395320),(1222,8053588008),(1223,8389509214),(1224,463926290647785513),(1225,9187491976835109216406),(1227,633901773564526867605167014047),(1229,990909030104408265),(1230,47834460618772),(1231,8389509182),(1232,999917328266420359),(1233,67076518060087),(1234,68725785501751),(1235,9334908288592877338778),(1236,30240126828564),(1237,30240126607365),(1238,9445818456959310438560),(1239,9445872508951536042172),(1240,62129319837744),(1241,3320765255823988736044),(1242,98416291004548),(1243,117110136283270),(1245,120960709206164),(1246,274748717414916102),(1247,76472970819349935096955080),(1248,62129319952446),(1249,74357461301979076927676551),(1250,9445872508950931939516),(1251,125352715100269),(1252,138544975421525),(1253,1108003719122149526),(1254,1153060607593250925),(1256,77380587593335931865440464),(1257,6308741171),(1258,1139534415481462938),(1259,9445872500154973159629),(1260,46733808001044),(1261,131407076188334),(1262,77380144857964063808397509),(1263,981901830849675412),(1264,201766424133708),(1265,9445746390018014355616),(1266,8560329690577946525758),(1267,5132071145447509560596275303620756),(1269,8560226109437798129797),(1270,454896551270359060),(1271,35738154885152),(1272,32989040254996),(1273,138555311210671),(1274,33854018585810625662386222),(1275,8389361724),(1276,8389492796),(1277,35737685065760),(1278,8389402689),(1279,16912228417),(1280,68725651284021),(1281,16711589942),(1282,16710549556),(1283,47833118335007),(1284,35737819283488),(1285,3800466176181140906025),(1286,35737819299878),(1287,35737819324454),(1288,35737349390367),(1289,83023128215684),(1290,8560320698775009566884),(1291,727939572700690847966047551493),(1292,45633759518740),(1293,9076816018191838306482),(1294,68727664812085),(1295,68723033915428),(1296,86867257516055),(1297,508960090515644448),(1298,109960826789897),(1299,53332153090118),(1300,68725651243059),(1301,8389361717),(1302,16912187445),(1303,1080917242721935425),(1304,2292135137996457148764911801876486),(1305,2140029502323630850052),(1306,76171182117838041390874820),(1307,139100905971886),(1308,623994323909329235074650570885),(1309,32989040255012),(1310,30226466255621554296102916),(1311,4612194984565687156772),(1312,454914145604223049),(1314,8389492828),(1315,7674638247921714266145),(1316,9335097462319832735945),(1317,9335097462319832735908),(1318,495452588020785190),(1319,34088551882790),(1321,463926291520200745),(1322,454896551404675113),(1323,59380406575172),(1324,486444291267928132),(1325,4612109407376003186714),(1326,328789163828887559),(1327,68727664771137),(1328,454892702644117542),(1329,68723839320112),(1330,508960090515800137),(1331,76171403451734880096239771),(1332,53332018872373),(1333,140754200363239),(1334,67076517978143),(1336,127005875298344),(1337,563017029805154357),(1338,633901471333153050184327495884),(1339,562985691106377760),(1340,563017031214440493),(1341,68725987065921),(1342,508942494772543496),(1343,4612235519708495314993),(1346,454910296508121096),(1347,8191322751502737924134),(1348,33854018585804027250196524),(1349,563017029805252677),(1350,81919790981188),(1351,1040433780048076967),(1354,508960089106333764),(1355,4612194984565687418948),(1356,68725651431484),(1357,563000536661000252),(1358,454910296977907782),(1359,9335137994715606622356),(1360,55528894382085),(1361,454899300049428500),(1362,53332622876704),(1363,436895898602676292),(1364,8560329682331609342039),(1367,36876370028337545041420332),(1368,30240126844950),(1369,117112081981461),(1370,8560320698775009263749),(1371,563017031214735452),(1372,563000534983155732),(1374,9224480046622218576019),(1375,130300517253180),(1376,46733606690866),(1377,68725181423666),(1378,8191075032088595030158),(1379,53332622934047),(1380,1108007568553975958),(1381,9076816017641746686098),(1382,53332152950825),(1383,8302025743298779676831),(1385,8560226109437798293637),(1386,118211795779732),(1388,8389304373),(1389,77380587588826834210037908),(1390,139102919499972),(1391,131956831256656),(1392,68725315903541),(1393,495452589698629654),(1394,114903864606728),(1395,1153045214430617760),(1396,67077793439838),(1397,360328106927792145),(1398,1121523316177813670),(1399,1135012672032972972),(1400,9076811512392852299974),(1401,1108009218089869510),(1402,1108003719121903763),(1403,118210789040275),(1404,563009333827960868),(1405,131957435981998),(1406,4095641104608263618604),(1408,8781695141208258961583),(1409,495452588557656105),(1410,508963387439767593),(1411,68725315657759),(1413,62129655570480),(1414,67627347927110),(1416,9445746396615486808224),(1417,9445872500153832251552),(1418,1153060609606516845),(1419,9445818456959444705440),(1420,9445746393866908729503),(1421,9445818456958974943392),(1422,563017031214735420),(1423,9076870067985173766183),(1424,117111142907997),(1425,71938096822548198350643345),(1426,77380144857960215047700649),(1428,609133602644441497256705409062),(1429,5192923327529446914979628344320041),(1431,574467049787519330996378976388),(1432,9076843046387410083975),(1433,68727060881502),(1434,633901773564580930594052513960),(1435,9445872500153832145056),(1436,77380144857962415681773744),(1437,60480052568102),(1438,8560329696077853819015),(1439,9076816013242291151026),(1440,56631627399206),(1442,9335043396576530505822),(1443,131951059410985),(1444,508942496047562769),(1445,8892371098750474584199),(1446,6494006103054195196039),(1447,131954818285649),(1448,1139534415078768788),(1449,8892375604550803497161),(1450,139101174472878),(1451,9076870068535266418886),(1452,68725315739679),(1453,77380587557302186238763221),(1454,1130533264211607716),(1455,77380587570812985120686244),(1456,68725315715103),(1457,140754200363223),(1458,35738154696735),(1459,8892344063958369771656),(1460,4362510367),(1465,508942496181780497),(1466,9445818456959444811983),(1468,508966136420106257),(1469,454896551270432809),(1471,4612194980714644938793),(1472,16040017982),(1473,1130530513351917630),(1474,3136320334185749331972),(1475,508960089106317320),(1477,382843355748802580),(1478,31131979875570177766735876),(1479,131399223705648),(1480,91812442480676),(1481,91820294275113),(1483,508963389520142377),(1484,6510305342),(1486,1139540462862303411),(1487,1130538760830238870),(1488,495452590638030889),(1489,508942496047636512),(1490,7932901679850289528979),(1491,37480722248671019093557292),(1492,47832917008403),(1493,53332421550148),(1494,6510305312),(1495,633901768398830479986183807017),(1496,77380587498685011130130452),(1498,106115691372716),(1501,1071983720276877513),(1502,9261373528722122129470),(1503,463924642386993193),(1504,60479649619999),(1505,60479649538079),(1506,7674777890300112208007),(1507,1139527817807634633),(1508,62129320009798),(1510,3691388975),(1511,454916893846347846),(1514,508960089911697440),(1515,6308716575),(1516,62129655570512),(1517,563012082741321796),(1518,68727060865084),(1520,68725651243067),(1521,8389361723),(1522,68727060791341),(1523,68727060865116),(1524,8187682863),(1525,6308634671),(1526,139105066926284),(1527,74960485212607560323203220),(1528,37480832969667857997201452),(1529,37480832969667857997201457),(1531,33853465129440271045066768),(1532,33853243727977340482420752),(1533,3959873574),(1534,1040453574143418569),(1535,37480832969660160073408558),(1536,9445818460256972906672),(1537,4787215711312250152694669966196900),(1538,463909248888660009),(1539,508942495712141344),(1540,247725470584791078),(1541,68726255427661),(1542,72846562344937013135351984),(1543,56631425687559),(1544,77380587593335930254500013),(1545,59380540940324),(1546,463924644064911433),(1547,59380540940356),(1548,77380587539285588571758798),(1549,55531578957860),(1550,626470506219228780348556173457),(1551,9335083949869669654692),(1553,77380587498735597255950484),(1554,33853944789819433645621292),(1557,59380406452275),(1558,936859236565573641),(1559,1085493418036633764),(1560,56631627014151),(1561,990910129817288852),(1562,1153060609606778989),(1563,35737282355232),(1565,68723839295520),(1566,108312969494662),(1567,4612140933121606918180),(1569,76473450488747290592059524),(1570,22542538678277),(1571,990910129816895557),(1572,76473450434700800018342033),(1573,122060220710935),(1574,74356870862035935812698271),(1575,118207567093831),(1576,68723839205408),(1578,68725181653069),(1579,118203875909655),(1580,77380587620352031266087112),(1581,7382483003),(1582,9298167939327208341652),(1583,8892371093253319286929),(1585,454893802491289620),(1586,33853944789827131569438764),(1587,33853944789827131569438781),(1588,1819489987478298665),(1589,8892375605650314944687),(1590,968389382095954055),(1591,28413077526199610064093228),(1592,50583642480708),(1593,56631627382820),(1594,77380144655278989489987729),(1595,463926292258414633),(1596,1031444175731146949),(1597,122060219670551),(1598,5192923330552536312854939442921660),(1599,8560329699926614810760),(1600,8412674679794329354372),(1601,633901773121805020831254225044),(1602,138553499295951),(1603,9445872508951535780027),(1604,1153058410315260105),(1605,9445872513900143411373),(1606,77380587633869974691815598),(1607,222657614962764),(1608,217709812637772),(1609,132504104681649),(1610,70126220933327874010955926),(1611,981902929958609095),(1612,486444291670548557),(1613,968391031363379333),(1614,68726725247067),(1615,609136625549358428175966994566),(1616,1044949476249747589),(1617,70126110207823587592184006),(1618,959382182505652371),(1619,463901001410486308),(1620,138555311235258),(1622,999917328266616967),(1623,118211661054084),(1625,9445872508951536099516),(1626,131957436063918),(1627,1067478469435760772),(1628,12027664488512367419431),(1629,463904850171019311),(1630,463906499438460975),(1631,463901001544548359),(1633,7674638256168252850309),(1634,563017030878896181),(1635,138555311210687),(1636,1992383480595044417540),(1638,9445746397715132653728),(1639,9445746389468392456351),(1640,1035950524204638342),(1641,1040449724912951443),(1642,9335178533710866424028),(1643,1067415238993256465),(1644,1139534415078654100),(1645,9445872513900143747292),(1646,6198817646232849596456),(1647,47833118138390),(1648,130298906689604),(1649,131404995559591),(1650,609136020496080754009288392838),(1651,9187514494832574906515),(1652,508963389319012425),(1653,454914145604149268),(1654,9335178533710396661980),(1655,30225949719762040749342724),(1656,9335178527112722612397),(1659,463922444504735782),(1660,8892375604550803300525),(1661,1085497268072390820),(1662,1121526065091354820),(1664,1108003720128938134),(1665,9187519006128649724039),(1666,1121527164602982497),(1668,120960709206212),(1669,1031445275242807497),(1670,9445872506202488479932),(1671,77380144848956865694474416),(1672,1085497268072390852),(1673,9187564039927510933664),(1674,52232909922324),(1675,9224480049372071608498),(1676,35737819299862),(1677,4612194980714980483113),(1678,120960574963845),(1679,8389361729),(1680,8389304385),(1681,9445872508950931841198),(1682,8892407130296810021038),(1683,490925348289396781),(1684,9445818456959444811977),(1685,53330676514871),(1686,53330676473909),(1687,250081419315593285390900969476),(1688,9076883578784056991945),(1689,8302025743298712903840),(1690,8781695141208057897161),(1692,1040449725517054102),(1693,70126147164355531113824388),(1694,626470505997975948301331644585),(1695,906208985126926689974234890300),(1696,1031441426750709908),(1697,8560329699926145007752),(1698,626470506219336877185846263984),(1699,8707908163812835532964),(1700,9445746397715132317841),(1701,1108003719927685270),(1702,1121518367436087446),(1703,140754200355017),(1704,117112082899092),(1705,292768063391268881),(1706,549493036112338997),(1707,140754200436967),(1708,140754200355045),(1709,1108007568553951367),(1710,1080994217999245484),(1711,999917328669073543),(1712,1121518367436087431),(1713,609139043437913678975786860679),(1714,1121528813937500375),(1715,9335137996365948010660),(1716,1819516378173415456),(1717,139104932995303),(1719,77380587629359780612186260),(1720,9335137999112780685444),(1721,35737685082132),(1722,1139528917520589001),(1723,74357129229057803783684231),(1724,139105066508434),(1725,68723168157716),(1726,114905475432540),(1727,68726725025851),(1728,4295393320),(1729,138003609215111),(1730,35737819324436),(1731,1013428127148531847),(1732,122603935555615),(1733,68727060881470),(1734,563012082740944927),(1736,1031445275242733716),(1737,138554573168781),(1738,1031441426146295955),(1739,76473450434700800018735264),(1740,1067478469435760775),(1741,35738289045535),(1742,9335178524913699397813),(1743,35738154885168),(1744,9076798001593969688708),(1745,77380587629359780612186300),(1746,53331481927712),(1747,35737819324438),(1748,1135039063399170237),(1749,508967236401635369),(1750,490917101146767368),(1751,14647102120587555913734),(1752,75264155698215245596508328),(1753,8560320691627848442054),(1754,8892362086054467592393),(1756,16711589952),(1757,9150634525732254580777),(1759,53330676531260),(1760,8228180212511533465736),(1761,1031445275377049801),(1762,1108007568822427798),(1764,131407076245681),(1765,70126147096801536703266948),(1766,8892375602350102446216),(1768,9335137994716412084412),(1769,7932955736241568268438),(1771,1139534415078768836),(1772,1008928925903593630),(1773,1013430876397371487),(1774,1139548160517439581),(1775,77380587588826833874542796),(1776,7859249834636969386117),(1777,71637415128354257066598598),(1778,1040453574142902404),(1779,131957436039345),(1780,47834460635158),(1781,42540184495352216030265569345459986601),(1782,125359158239381),(1783,1837528577726980174),(1784,3320765255824324354092),(1785,42540427911503954656797334156552446120),(1787,76473745681695617137934504),(1788,77380144848951916751347888),(1790,4612235519709502054470),(1791,1842018980395655174),(1792,563003285440069692),(1793,959366236768223379),(1794,626473226191728016115015000223),(1795,123709689569481),(1796,9445872513898734149806),(1797,8389402677),(1798,563017029805056045),(1799,995412079304810628),(1800,8449626711987856973988),(1801,1013427028241260745),(1803,391858251249369095),(1804,1139547611433074913),(1806,68723839320095),(1807,454917444139032612),(1808,4362567711),(1809,130298906689572),(1810,53332622876703),(1811,68727664902209),(1812,9335097462319832539309),(1813,1031442526463664276),(1816,490936345016475718),(1817,70126147164364328548991125),(1818,122603734704231),(1819,563012082741289047),(1820,68726859505751),(1821,123314603060304324365762633),(1822,8449599694789079015572),(1824,8560320698774741164228),(1826,1153060607592603709),(1827,131957302001805),(1828,53332488675408),(1831,68009715161141307633746065),(1834,954875284611965093),(1835,9335137996365679403184),(1836,1139534415213011092),(1837,3800484190580187258921),(1838,9224493560170953719986),(1839,454892702778163205),(1840,77380587593332631719485585),(1841,454914145738465353),(1842,1153060606586691772),(1844,995412079304810661),(1845,56628540219439),(1846,70427788251393435828002964),(1852,54432000286740),(1854,508962288800735305),(1855,990909030104211590),(1856,70126147164364328548991108),(1857,47832447107091),(1858,563017029335531597),(1859,508962287793840164),(1860,27203967239142594794635270),(1861,563003284634468369),(1862,508960090515644447),(1863,5838921759),(1864,62127776063527),(1865,62128715882575),(1866,307043285955912527111399260236),(1867,122060220211335),(1868,279804977871408416812245041188),(1869,1040455223679312073),(1870,47832447107103),(1871,7382720599),(1872,68010268423848631332905102),(1875,3505273228957730586668),(1876,77380587633869427217891501),(1878,53332622811168),(1879,9664471073),(1880,1139547611097530583),(1882,53330676514847),(1883,18611017558423014092934938014148599854),(1886,9335174024612942618772),(1887,8892402627796626940069),(1888,247606143699950350403966746630),(1889,17531416839961858464342022),(1890,563017030409134125),(1891,508967237542551600),(1892,67077793480751),(1894,495452587550883862),(1895,56628540252207),(1896,122060220588179),(1897,954878033323925636),(1898,77380587570810235804811452),(1899,454892702778335252),(1900,540487484917063700),(1901,1153060608667254963),(1903,14161494171),(1904,67077793480783),(1905,37783101318059662709833774),(1907,105565801316527),(1909,67074370428967),(1910,563000536660934709),(1911,68725181481013),(1912,279805279438555332391464910852),(1913,7674750867053080649861),(1914,8117526773515532419205),(1915,3726656680787848798228),(1916,9076870068535266394151),(1917,19647000139804861551255560),(1919,454892702644117512),(1921,563003285574426677),(1922,463904850171043881),(1923,508963389251854384),(1924,7674732831760427630725),(1925,27204041026120537960800260),(1926,53332018855968),(1927,16979255381),(1928,463901001410486280),(1929,28715419661567709145317420),(1930,67102393503549038198374535),(1932,4827785482278566801817606686490711),(1933,954875284611965077),(1934,563012083211083824),(1935,71335183677961894102401192),(1936,81917643251765),(1937,9445746397716005118153),(1939,4362469407),(1940,108312298430598),(1941,26391030702085),(1942,51681207705638),(1943,1139534415213011140),(1944,120960709206149),(1945,1139534415213011077),(1946,6936791021115759992980),(1947,463918594737496105),(1948,55531914371117),(1951,3800484172986658979881),(1952,179771359150084),(1953,3800484189480675614761),(1955,161082346160172),(1956,68726725238869),(1957,1035941177416278183),(1958,98966181159044),(1959,486445391383273513),(1960,4612194981816908029993),(1961,463906499438485545),(1962,563012082741026871),(1963,30829600855720029130375172),(1964,633901773564567414845756317716),(1965,563012082606710825),(1966,508963389520404553),(1967,495452590168531017),(1969,34156176249234388490338350),(1970,454910297112125460),(1972,68723436593188),(1973,67077122302031),(1974,563005484866117705),(1975,56630956449865),(1977,74357498236005667501957255),(1978,454917444138770437),(1979,463926292795170823),(1980,7382507579),(1981,1139547610426384585),(1982,68727664902229),(1983,62128782958640),(1984,283753167957860360),(1985,14646962515047495122948),(1986,143617668984422448746939432964),(1987,508942496182009897),(1988,68726725271643),(1989,68726724976693),(1990,309517654139239919536151314476),(1991,9445746397716005101769),(1992,27203708975711765798461486),(1993,508942496182009901),(1994,62129789599789),(1995,900776557101637670),(1997,436895898468458528),(1998,30829748429675369062522886),(1999,563017031214809165),(2000,222105711403052),(2001,508967237945180222),(2002,499953990302744639),(2005,76473819383094721889534152),(2006,51131653275669),(2007,6308716599),(2008,91816603738182),(2009,67627347927078),(2010,62129319952422),(2011,33551012273072582468943916),(2012,3800452665382795665449),(2014,53332622835743),(2016,56630687752199),(2017,56631426015279),(2018,19647332235249081842548777),(2019,212944427136656478618158940164),(2020,414377899861377029),(2021,508950742452011053),(2022,436884902143926289),(2023,53332018733109),(2024,14647097629632178044934),(2025,139103322218702),(2027,62129655259183),(2028,126451421323334),(2030,35738289045525),(2031,609136625549358410579149946928),(2034,8389255239),(2035,68725315878991),(2037,70126184003803232857030790),(2038,5192923325111779774725656975679637),(2039,68725651497020),(2040,68725584339004),(2041,8892371098750475092164),(2042,77380144799411771899748512),(2043,633898146602645627224366383278),(2045,391858250309730311),(2046,68725181440053),(2047,1040457422299799716),(2050,1112516666678870180),(2052,37782363340203724858834988),(2053,67077591801911),(2054,1819488887765319724),(2055,9335083949870810767524),(2056,563003285574426644),(2057,8523220018653901873302),(2058,9445818456959310471328),(2060,16711688246),(2061,76473007717346079250292900),(2063,77380144848956864352297136),(2065,454899300049461268),(2066,255033179546521786635035754500),(2067,1819484489450373164),(2068,29140078370836),(2069,1035923583082487951),(2070,941292458858586129),(2071,62129319927895),(2075,391853304319385607),(2076,508967237542346769),(2077,77380587629366377950486741),(2078,30225285519868054475153412),(2079,75868987556423631027691686),(2081,596757225156310956348273844374),(2082,141304224751712),(2083,46733606707253),(2085,16711491638),(2086,4169450593402942365729),(2088,76473745654667421163258044),(2089,1153058410315260133),(2090,16711688244),(2091,1153058410315161801),(2093,4868293345967529398097962876371080),(2094,508960090515800143),(2095,8560320698774204096645),(2097,19042611007968290875162628),(2099,633901773564567401644704571412),(2100,5192923329041194570895914067009712),(2101,77380587593330981445533873),(2102,77380587593332631719747760),(2103,36876037950913222093053996),(2104,1085498917339480236),(2106,508967235126427693),(2107,139103723774005),(2108,32988905766931),(2109,1153060608063275196),(2110,9445818463007429484711),(2111,626473529050466816413817823404),(2112,5192893616968946859784893688610984),(2113,1035863652114538537),(2115,16711606324),(2116,1121501872412491828),(2117,77380144848956864553672879),(2118,83017490423861),(2121,19647295310230786880356356),(2122,77380587633869427754893521),(2124,8560329707623531487365),(2125,5192923327529889708908190853595304),(2126,139100301344855),(2127,864796144500637868),(2128,42041541452770861791971978035911262340),(2129,42041541452770861791971978035911262343),(2130,4169401049959085973511),(2131,130299712094256),(2132,508949093990056004),(2134,139095066730549),(2136,10847144912193109417993),(2137,222105711386670),(2138,626470506182461410585037144232),(2139,139103053717710),(2140,16711606336),(2141,16710631478),(2143,8560320698775479427205),(2144,4169419074803425943564),(2146,50583642497050),(2149,222105442885678),(2150,1040433780786299047),(2151,34155881069802362142638084),(2154,8523220018653901873287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4053809719b1 0xa140b78869011e 0x28dc6cf83ad04d2 0xde42cd833f06d2) (w 0x11d423f80b080e3 0x25541dd877d12da 0xde4173409786e2 0x1c3c42f82de84bb)) (q (w 0x38ec36f825d0556 0xa343f887fb0fce 0xeb460383b1043e 0x22340f480810c5e) (w 0x281c43d8071092a 0xde444281611122 0x23641008023007a 0x1b9c62d883285bb))) (q (q (w 0x3cd2173cfd71c76 0xb9c35d809712aa 0x25e1b8877d0d0e 0xd0c25c90c51365) (w 0x1bac09c812b06a6 0x1fb2173cfd71b3e 0x97400780fd081e 0x18bc15582bd05da)) (q (w 0x3f5c6cc83791752 0x1c9c2918b9d0d0e 0x80446c859b0102 0x3f601e802303d2) (w 0x25c3be8cd710d1 0x20407e820306e2 0x1c424a888d0b36 0x5844488a0710f6)))) (q (q (q (w 0x8c01e8379110a 0xb740b788d90402 0xaac0fc82de812f 0x1c404b81bd141a) (w 0x2364442889110f6 0x281c0b080230402 0x1b7c6154071807a 0x1f9c71d83d504ba)) (q (w 0x42cc3f887fb0f6e 0x301c1d8828d043e 0x12541bc8ba9075a 0x3d8c39e8328812f) (w 0xd0c34390c50efa 0x367c17381390256 0x14044df40fd86f2 0x291c27184d708ba))) (q (q (w 0x1ac04580fd04d2 0xb6404b817d10d2 0x21ec00784950072 0x39444688851122) (w 0x18bc503807101c6 0x80446c859b0102 0xf40b0802303d2 0x8c1698200807b)) (q (w 0xc3c424403d807a 0x1c65a88cd90a06 0x133c6f382db0415 0x76c037844d01da) (w 0x3940078185083a 0x199c2cd807101c6 0x2041008023007a 0x188c16f402391b2))))) (q (q (q (q (w 0x10bc641403d8efa 0x8c46c82010b36 0x862038c8d90b56 0x1d2435686af10d6) (w 0x36743bf87150e96 0x394441879b06ca 0x166c304807101c6 0x20401188d90402)) (q (w 0x25e1f8862a80e3 0x381413d87650c55 0x41f481f40fd86de 0x182467686550d42) (w 0x616266807082c3 0x148c2d48edf02d1 0x3c00883f108d6 0x404c07781030212))) (q (q (w 0x5bc1b78373012a 0x3c9c1d983ab10f6 0xa0424a87330572 0x182429388911102) (w 0x166c0b0820110fa 0x1c4040802311b2 0x28dc1b1833f030a 0x6dc04b40958402)) (q (w 0x58686a887a812f 0xae455e8f27001e 0x224444082810e66 0x80443e80230c12) (w 0x1dc43b480970102 0x182451b80950f2e 0x8c46c80710402 0x337a04ac1850102)))) (q (q (q (w 0x2cc007816101e6 0x90c85887e70f5e 0x3f7a079c8810c5e 0x1d2c3be86870c3e) (w 0x1840de80f30432 0xae40fb81f100ca 0x224444082810e66 0x166c6e880810c12)) (q (w 0x6d40db887d032a 0x2fbc079c2010046 0x80439c8185012a 0x25646c8071073e) (w 0xc020b0c2d90401 0x21ec084883101fa 0xae40f182811e4e 0x3cc00788910e66))) (q (q (w 0x182439c887d1102 0x5846e880e501c6 0x2041008095030a 0x2364011859b00e2) (w 0x16c5724095910a 0x255412d820a81e7 0x3f654782191662 0x23c11a80f30049)) (q (w 0x5f41d5886904d2 0x281c1d6887b02de 0x1d0c1e4833f06f2 0x196c0d68363151e) (w 0x9651b88810c12 0xaf415d80fd001d 0x9401e40f38e36 0x403c2cd830513ce)))))) (q (q (q (q (q (w 0x1d0c07988d900e2 0x42640d68201035e 0x8c30480950cb6 0x1ac10540258102) (w 0xeac0be826910d2 0x42a4753403d875a 0x7444e982f10a5a 0xd0c3f887e704ba)) (q (w 0xde47eb803d06a6 0xe40d781e91122 0x1d0c1e4865b0c5e 0x3c182888103b6) (w 0x426407f802501c6 0x18240d786270d0e 0x236404a82010cb6 0x221403880810046))) (q (q (w 0x381c20e8444804b 0x169c56e80e3001e 0x8040db88d90b36 0x196431282470d5e) (w 0x18240128fff07ce 0x23e2011c0810046 0x23da012c7910f32 0x2494427403d909e)) (q (w 0x944848933126e 0x23d401e88ea80d7 0x1ac4bb87950b62 0x1004513403d804a) (w 0xecc27c8bf280d7 0x1ae0c0806b0906 0x16c442780631121 0x8c449888b1106)))) (q (q (q (w 0x8c01e8885111e 0x8c449403d90fe 0x1c62d8884e80c7 0x167c22e834f00d5) (w 0xf241e68b2b0b2e 0x67460986190d0e 0x1b6c3a8888d0c0a 0x2242035c87d111e)) (q (w 0x1ac447808180e2 0x20201ec03d1116 0xf401188930f22 0x21fc442888b111e) (w 0x1ae62c873a807b 0x201433f88930f26 0x20601e859b0046 0x23543c987db2111))) (q (q (w 0xf6011803d0102 0x36e44458a0b1409 0xf4162887d00c6 0xdcc4d94081911e) (w 0x2b6c2538e18812b 0x18c188873718b2 0xf6040859b007a 0x24b44998f5d126d)) (q (w 0xf43c987971212 0x355c01ec0230102 0x2212040c0630f22 0x206040888b145e) (w 0x18c0408db90009 0xc440024081807a 0x3af439b800481e7 0x18c040803d0f26))))) (q (q (q (q (w 0x2060ce8e1e807b 0x2d5a07ec4ff0a7d 0x13c42a440ff8d96 0x61650c851482c3) (w 0x3afa0d6c4991de5 0x84c22b84dd0db2 0x7e61a78eb483b7 0x34aa100c01503e1)) (q (w 0x6fc7c2420386ae 0x91e3438cc4846b 0x9763d8857b1055 0x9ee2e585930bf1) (w 0x792146c1cb1675 0xb4e325864900ae 0x55c06483310241 0x3a173c77b05bb))) (q (q (w 0x110484a830fa0be 0x13ba1b8c4e71b0e 0xe5e22c845b1026 0xe5c2738d0b2129) (w 0xdaa1ddc5950e92 0x1c5c3bd8ea906e2 0x47408f8dc50a82 0x1d2422c89d505ce)) (q (w 0x17dc27385fb0316 0x14041dd43718b2a 0x3382207c9130817 0x1ddc49983d10c0a) (w 0x37146768731125a 0xdc40ab890909de 0x103c787891b13aa 0x17dc3a4845908b6)))) (q (q (q (w 0xdc62ca85fb0312 0x13bc3798eb11111 0x16543bb845908b6 0xa14504440f8e92) (w 0x23bc48c887511be 0x425482b872d0e5e 0x1d242ca840f09ce 0xe5e1cb8886881f)) (q (w 0x24441bc8285075d 0xeec46e88ed10e6 0x425482b87190e5e 0x103c422839709ce) (w 0x1d241b8877b067e 0x6240c585f702de 0x221a142c5950bf6 0xe5e78783718046))) (q (q (w 0x3a1d7cb491231 0x371480283bb836e 0x361c2a0843f0882 0x23bc1d78874881f) (w 0xe5c2739095081e 0x17dc0c4816f050a 0xdac0ab811d067e 0x8fc2fd818b023e)) (q (w 0x1d242ca877b0eee 0x3d2c1338218875f 0x116c6e285410e62 0x13bc37c86f11112) (w 0x55c0ad8159075e 0xe5c22c845b023e 0x17dc2fd8189050a 0x16543bb877b047e))))))) (q (q (q (q (q (q (w 0x275444441578e92 0x55e142839702ae 0x21fa0accf0f1111 0x18a419f819505a2) (w 0x10fc220877b212a 0x150c2a087df0e2e 0x17ec0c782e70926 0x27542fb84e909ce)) (q (w 0x55c3a481590a0a 0x34214415b8b2a 0xcc416e81210a82 0xbf432542858ef6) (w 0x1cc41738dc485bb 0x5644ea8285850a 0x17ec3a4845b02b6 0xa120adc1570b2a))) (q (q (w 0x16542fd874908b6 0x256a142c9d502ae 0x2d44465856d06c6 0x16543a480230a02) (w 0x55c3a4877b110e 0xb9e0ad82850b2a 0x2d4468e82410ad9 0xb9c16288870a02)) (q (w 0x9060ad85950e92 0x2d442b6833112b5 0xb9e2ca87490a02 0x22e41d4c2810751) (w 0x425448888ed0ce2 0x17dc39d86f3077a 0xcfc3bb85fb02de 0x3ec0aa43af8ef6)))) (q (q (q (w 0x237408a83890b86 0xebc38c872f0ada 0xb9c450890d1226 0x1d2414282410ef6) (w 0x55c2ca85fb02de 0x102c44340fb82b6 0x16542fb80fb09d2 0x15c18040fb82b6)) (q (w 0x5562e480fa822b 0xd9c3bf41578f36 0xe5c444415b8d52 0x55e0ab88888483) (w 0xe5c142c30b1125 0x8c142415782ae 0x104c29f4285910e 0x3ccc0738b5085cf))) (q (q (w 0x2bdc00743af89fe 0x1f6c6ba8c6d192e 0x55c3cd84ff1e66 0x17346cb440b9112) (w 0xa142058886881f 0x10be1de877e8817 0x1dfc5af83670455 0x136c1f286ad0902)) (q (w 0x1734791422b8f36 0x17347688da0887f 0x1cd427f8f331832 0x221c3cd81571112) (w 0x305a142c2850816 0x1284380440b87a2 0x189c11c8f1e8883 0x118e0ac82848473))))) (q (q (q (q (w 0x7d2173c5cd05cd 0x1f2235c1c117d2 0x1f619f8b550486 0x3b4424ccca1001d) (w 0x17342678413195a 0x21f477b888c894f 0xa14181887f0fbe 0x21fa266c56f0612)) (q (w 0x21f4271c88d1762 0xc0c142879b0fbe 0x194a266c309099a 0x1c7c2a48adf05fa) (w 0x1dfc83d877b0d0e 0x433432944ef8e6a 0x1a1c56f454f8c12 0xd9c2a786832136))) (q (q (w 0x126c24b84ef06c2 0x1e6c20785fd095a 0x1334181830b0e6a 0xd8623185cd0612) (w 0x14fc38f8c3515bd 0x173425684d5092e 0x2d1c5a789b0881f 0x1e146e844ef9122)) (q (w 0x21f444784ef0d42 0x6343cd840f0f36 0x22445a784b2881f 0x13be43e888510d2) (w 0xd840c6840f216a 0xc0c231830b0e6a 0xa3a1b0c309099a 0xcfc1688b8b032a)))) (q (q (q (w 0x1f7c22e86ad0efe 0xc0c0ab879b06c2 0xc0c43f8285099a 0xd86181887e851f) (w 0x223a207c3590351 0x924448863b1be6 0x432c0e081f504de 0x2e14166882700c2)) (q (w 0xf2c388870d09ea 0x1ecc0cd85190a2a 0x21f4442845d0906 0x1f7c1b0850d0f36) (w 0xc0c147856f0b3a 0xa141848157099a 0x8ae2ce822a8383 0x138a147c5cd1999))) (q (q (w 0x21f43cd87df0456 0xa1418483030b3a 0x1f458a422b8382 0x5bc2b784831086) (w 0xa4464862a80fb 0x223c4488b47088e 0x223432c866b07d6 0x21a43ef887f00fa)) (q (w 0x1c8c007818d0606 0x129c6568ed10e3e 0x133c20982e7051e 0x8ac22e85cd087e) (w 0x1cd40e0887d0a6e 0x1e6c142830908c6 0x1c8c29f407d82ae 0x70624b845c82af)))))) (q (q (q (q (q (w 0x27c2115c38905e1 0x118e19f828581be 0x27c2266c5cd1a91 0x166c443887f0fbe) (w 0xd9419f807d1102 0x11341fb861d0ef2 0x166c6c18e97088e 0x381c22e843f0b9a)) (q (w 0x1e6c0aa8c97001e 0x111c1de8e64887f 0x1e6c58984db008e 0x1c545cf444d8836) (w 0x21fa29bc77709c7 0x1dec19f888113e2 0x367403e88870fbe 0x1e6c2ce8d7509c6))) (q (q (w 0x10fc007844d0836 0x11360048110887f 0x1b043c745a7887e 0x41c00745ab8b6a) (w 0xd1475345d7821e 0xd6c49145e586aa 0x1c5438f8bbc8c33 0x19362c789b28c3b)) (q (w 0x2fe2338c57308a9 0x342138c27104e6 0x1a0e28382c1020e 0x1a4e38d87270a7d) (w 0x1a7a259c4c50965 0x18a2262c7fb10ae 0xd4475a469f8cae 0x1b8e1a883aa8d67)))) (q (q (q (w 0x65438582470c59 0x91e1a882d1059a 0x1bce7878023121d 0x34ea37ac79d1aad) (w 0x20843fa47378cd2 0x8840f84743881a 0x46a3b0c1991826 0x1a8467d411b8cae)) (q (w 0x1dc635d899e8ed3 0x1e1627c854d0a5d 0x171a3dfc4670fdd 0x15bc3af47c5907e) (w 0x1f9e1e486130a4a 0x1f123f7c6ad0c55 0x37c5c547f78d8a 0x3847e34805869e))) (q (q (w 0x26ca404c2ad01b2 0x3bc4b2448b8916 0x20c606c8fd09023 0x18fa419c4050f61) (w 0x145241ac1cd080a 0x20fe06c883d89ee 0x21162f381510bdd 0x2c4242fc4970851)) (q (w 0x2a6428a486b8b32 0x21d66478fa090e7 0x316a3fec7fd050d 0x1a3c4a448a18702) (w 0x1af45e048b78796 0x18ec65c86389173 0x23262c3875e9183 0x2a6a465c5731939))))) (q (q (q (q (w 0x62c58c43a18742 0x23461c48f04919b 0x17ea08dc72b0235 0x39c56d48d388e6) (w 0x235e2c985fa91ab 0x29fc6cf48d98b92 0x1852470c73f06f2 0x1464386856f139a)) (q (w 0xc0247ccf65067e 0x240639a810d072a 0xeb2484c4e9159d 0x162445b490d86a2) (w 0x192413086d6916f 0x15fc2f349138c9e 0x24860698b209237 0x1d4a491c66f1469))) (q (q (w 0xf447b2861b0592 0xd7c76489b2924b 0x2c742c7857b0696 0x24ce2e68d5a925b) (w 0x117249bc5c91ab5 0x182420f87290ad6 0x18a432a8da8927f 0x6dc04b830317de)) (q (w 0x256e304830507e2 0x258670185030671 0x2b3a4bbce411469 0x35a46d5816f095a) (w 0x21ec4158f7f0d82 0x220c79385790b16 0x222c2b780031112 0x3b8c1af875a9307)))) (q (q (q (w 0x3b8449649958ff6 0x24b6344873f148a 0xeca4ccca2916f5 0x2b6a4d8c27f02ee) (w 0x25fc28949b99ade 0xd7c2bd864c939b 0x107c07f464d8696 0x273e736852081ff)) (q (w 0x372a4eac1c71561 0x127405349e787ce 0x1a8c31240a78162 0x12764f38d408163) (w 0xbba4f3c5d31b89 0xa0437149e9838e 0x282610986d6940f 0x14fa50cc59b19d9))) (q (q (w 0x28a63988649094a 0x28be25084a50a81 0x2bc2029c053193d 0x4052521c731083e) (w 0x8841d94a478b32 0x18244324a518452 0x29fe2818ca494df 0x3a2a540c3490469)) (q (w 0x5f41d94a8382fe 0x339c46a4a8f86ae 0x1e4c5b186770cca 0xc6e799831b062e) (w 0x1ea3edc79b0fb5 0x26c055830103f6 0x63c118839d001a 0x1d2c1b583af1dce)))))))) (q (q (q (q (q (q (q (w 0x1ddc3bf8edb13c6 0x115c7998cb70b36 0x3cbc4df847b08e2 0x1cd42a185cf0a8a) (w 0x7ee27f87db0636 0x145c28a83c920cd 0xdae2e48dc48637 0xebe26a879d0bed)) (q (w 0x31e2238c6090d3d 0x10647f9469f8ba6 0x140c071851e8eef 0x2a4633a8eb091ab) (w 0x2a4e10f821d05a1 0x27ba4dac0311369 0x5dc6a94aab86ae 0x15fc62a85ee82ef))) (q (q (w 0x2aee355901e955b 0x248a568c66f1b65 0x1c6438b8e1307ce 0x996132809a95af) (w 0xc0256dc58d1cc5 0x18e40de83f91396 0x325c2a249cb8c76 0x35d456485d315bf)) (q (w 0x1e446444ae589fe 0x2b960868ae495e3 0x296257fc3791381 0x13948364b098d0e) (w 0x42c082800e89cb 0x240734b0f9bca 0x2c4e7a68c809623 0x3ccc0fd8f4d1371)))) (q (q (q (w 0x43456441fb8f26 0x53c3e24b218e6a 0x1bec14a86d8964f 0x2c2c10e8c129657) (w 0xacc11a4b2d8d1a 0x2d263cf90529687 0x3c7a595cb2b0e09 0x2d5e37282130d0e)) (q (w 0x1baa5afc4c10dc9 0x1aec4c74b6b84f2 0x299e19c8a6696db 0xf6639a838f07b1) (w 0x2dbe14a8b5520d5 0x3142a185670e51 0x1cc407f40c58182 0x2dc63518d1081ff))) (q (q (w 0x1cd42a44b7798f2 0x12a41324b7d821a 0x2e261c4899e84cb 0x248a07ec72d01f9) (w 0x248e6a083e70e46 0x3e8a437c81710dd 0x303c65f4b958d7a 0x1df4377877a9737)) (q (w 0x2e7e1be878e973b 0x42da5b7c79916dd 0x2b1a5d9cdc31b6a 0xfe431c4ac78b72) (w 0x1964130864e976f 0x1b5c39884190c12 0x257480546d38da6 0x2ef622b8dd89773))))) (q (q (q (q (w 0x2a9a5e5ce57192d 0x195407f4aa78796 0x1b26364878c81ff 0x12bc3c4848d086d) (w 0x104421c448d8b6a 0x10f401f841097a3 0x12bc2f34411886e 0x109469c4bd38b6a)) (q (w 0x2fbe1ab8e2097bf 0x35325f9c5b91d19 0xfd2509cd611426 0x3f0c3c54bbd977a) (w 0x2fe63d18a4697eb 0x15b2588c00d1621 0xec2607c51d1e52 0x4745d24c21843e))) (q (q (w 0x2e961f88c32823b 0x13fc68e8a131375 0x16de25785b6984f 0x1562614c2630dad) (w 0xfca615c3e90bae 0x3d9223dc02f08f6 0x295e1e8868914ae 0x30d627c84fb1461)) (q (w 0x1c9c1fc8fb11899 0x30e608685430a82 0x3dca00bc01707b9 0x117220ec733083a) (w 0x1adc2b08c419a62 0x18940da852308fa 0x3ffc28180e3157a 0x417c007873307ce)))) (q (q (q (w 0x34d2629c609083a 0xa044ce891d171e 0x24e447d80d3118a 0x1a9418182df060a) (w 0x189c1e48687047e 0xae430481b50c52 0xc1632c8c53122a 0x15a417b8c290c95)) (q (w 0xbf43de499d8e66 0x6d41828e80971f 0x98c18043058c12 0x1ccc0ef8b0118a7) (w 0x109c5a9899c98ab 0xc04250832f08ba 0xae4304873310ca 0x141c281871f001a))) (q (q (w 0x1ada197c509019a 0x11e41f9899d9882 0xd8c16b86290c4e 0x2c30487330ad2) (w 0x141c281871f042a 0xcbc32545698a12 0x1824399856905ee 0x11745a98426865f)) (q (w 0xc042508afb020e 0x1d3400688650c96 0xae41978729066e 0x15a610b87330c12) (w 0x18a431384791339 0x2e3c07182db1c66 0xce43a5874d0ad2 0x1ccc10a832f0e52)))))) (q (q (q (q (q (w 0x23b2197c2b90c12 0x1d6c3ac858d06ae 0x31c18287290e7a 0x8fc16f830301c6) (w 0x6d471486270d0e 0x182439981df0432 0xc16197800b0572 0xb6c31386a51851)) (q (w 0x30462a83010432 0x2194250832f0572 0x1ccc30483050c96 0x189c11f82de8ad3) (w 0x29245f6474d836a 0x228e451898e933b 0x23c448b8b591149 0x37a448e48a39146))) (q (q (w 0x3b4c2fb88a3122a 0x11642b38e7f146a 0x26743d2874f1952 0x40c06684270e52) (w 0xc0c18380ef020e 0x1d3410c863518aa 0xfe425086bb0ad2 0xcbc18288650c96)) (q (w 0x1824399800b001a 0x142c59f40cd8572 0x1a9422d82df0432 0x417c31384271c66) (w 0x1892182c009036e 0x1a8483f8b9d1c1e 0x108c62a86d7146e 0x78c432864b00aa)))) (q (q (q (w 0x38a415c8733083a 0xcbe066800f0c12 0x243a211c003110d 0x22244498e390006) (w 0x1b4421388648ad3 0xb7c51b81df1602 0x240db905f1c66 0xcbe15c8609065e)) (q (w 0x8622b4c569112a 0x1d3416f86b706c6 0x18a43138e3307de 0x3c0db905f060a) (w 0x192c3248b0103c6 0x33415c86090e66 0x38cc20e800e860b 0x6d43a686290066))) (q (q (w 0x1a9606682b90c12 0x189437786f10bed 0x15942af845907e6 0x15a419b87290a16) (w 0x15457d83070602 0x1ccc20e81e310ca 0x1aec06682b90c12 0x864066800f060a)) (q (w 0x157c2fb474d8d4a 0x1bc4394845d0aca 0x1adc19986cb0dde 0xc1c1f782df0ad2) (w 0x417c31486271c66 0x1ccc10c874d036e 0xc1435d82b90c12 0x109a197c6a5065e))))) (q (q (q (q (w 0x219402a800f20be 0xcbc0ef86d118aa 0xc1406682b90c12 0x31e4058845c860b) (w 0xc0419b87290a02 0xae4323842700aa 0x18246358cf90432 0x2c63658733060a)) (q (w 0x3a197c1e30775 0x78c197855f956a 0x334058864f065f 0x2c639983050c12) (w 0x157e00781b70abd 0x334304832f0c95 0x2bea197c733060a 0x78c432805518aa))) (q (q (w 0x33415c86090abe 0xc3a182c32f060a 0xcbc18280b1083a 0x157a058c0cd0c12) (w 0x3dca182c609019a 0x1ada187c733084a 0x189c22e83630d96 0xcc61e83ef05be)) (q (w 0x18a2197c609001e 0x86450d832f0776 0x193c32481df0d4a 0xc1406682b90e66) (w 0xcbe30480b1061e 0x77c31a876d0d6d 0x286c28282190e52 0x38cc1f782df08ba)))) (q (q (q (w 0x3c0db86290c4e 0x33415c87330d4a 0x1064304830f060a 0x2c6058832f083e) (w 0x116419b86ad0e9d 0x210409287bc819b 0xc1631581b505b6 0x2242197c2db0d05)) (q (w 0x19121ddc0b10caa 0xfbc3f745658a0a 0x260a2b4c1b708ba 0x1ec43db8c710502) (w 0x1940308a311106 0x10dc25884c110fa 0xf2444988850872 0x1ab419b83050166))) (q (q (w 0x11741818dd30e52 0x15a400781070a0e 0xae430487330aca 0xfe432d86570cb2) (w 0x107c21280b10c86 0x1d6c44a43058776 0xd5c44143378d0e 0x18ac19b88950873)) (q (w 0x1ca40db83ef0e7a 0xc0c083853b001e 0xae430487330602 0xc1421280b10c86) (w 0x9c82d84ee866f 0x14ec57782de8a77 0x3c29c85f70326 0x210439487a50a0e))))))) (q (q (q (q (q (q (w 0x1ac423e8475019a 0x1824399861f1b26 0x196c32b86590572 0xc1421280b10caa) (w 0xfbc3154193866e 0x331c3944539836e 0x64c29c800f0a0e 0x109415c86090e66)) (q (w 0xc0c19b830508b2 0xcde21b88848327 0x13ba29cc2f90a85 0x26c19b84ad0156) (w 0x31341b682130462 0x1ca416f85670a72 0xf2423d802b0066 0x11743158a1b0a0a))) (q (q (w 0xae43048733036e 0x196c32b86550cb2 0x1094058864307f2 0xc140c98303083e) (w 0x24fc197862a8137 0x26c00783f30a0e 0x196415c86090e66 0x26e0c984250162)) (q (w 0x1ca439e8f7d1129 0x26c343845d0a0a 0xae430487330326 0x26e4438305083e) (w 0x224c0c9c0031111 0x64c32b8892860b 0x26e443809b0162 0xc0402a8103001d)))) (q (q (q (w 0xae40db81b51082 0xa0466e88c4865f 0xe6c44980230756 0x54443d433786de) (w 0x18241d583b31e32 0xae405886430c82 0x256c80d852482a3 0x544081800f07e2)) (q (w 0x115c251826704d2 0xb6416b8055084e 0xae430483370602 0x190432d86570cb2) (w 0x2c432187330136 0x2aa19bc33f0776 0x54410c81d9047a 0x1ec55e81030666))) (q (q (w 0x128c24b895b001e 0xb6402a842708ae 0x196415c86090602 0xa4c19f83bb0cae) (w 0x190c399809b0606 0x195419b8a370cb6 0xa0443e41518162 0x5441b783ab03b3)) (q (w 0xeec058865b067e 0x2c432d81d882a3 0x273c16f41d98776 0x14cc4db84f10527) (w 0xfe415c80ef00aa 0x2c432c809b02a2 0xeac1ab889482a3 0x8c0a8830106de))))) (q (q (q (q (w 0x1ccc05886430572 0x195c44981d90136 0xc0c44188890162 0x158423e845c82a3) (w 0x4920eccba5012e 0xfb4066862b065e 0x25846e9893f0ad6 0x76400781071c06)) (q (w 0x107c27f89b70e52 0x190c04d8151084a 0x2c415c86090e66 0x148c2cf874e8137) (w 0x3362b584ff07da 0x33422e85d50249 0x380c4b085490ad6 0x13fc394809b020e))) (q (q (w 0x33639986090572 0xb7c3b5847d1b51 0x4965d281b7012e 0x194c6e984a51851) (w 0x1ccc08781e30a92 0x496072812482a3 0x49400780e30199 0x1ccc27f872902a2)) (q (w 0x2c432a82b90c12 0xda416f40cd8136 0x77c6294125836a 0xae439982190a9e) (w 0x4943a741518136 0x380c4b0856b02a2 0x1ccc55e80e30572 0x26c443441d98c12)))) (q (q (q (w 0xcbe43e888310f6 0x1d2419bd00f08b9 0x194c10c86d106da 0x764181809b05fa) (w 0x18243998abd0666 0x32d4055436985ae 0xda41098231047a 0x194c132800b00f6)) (q (w 0x26c304873305fa 0x40c181832f001a 0x196432a865b03b2 0x140c15c82930162) (w 0x2ae07180b10cb2 0xae4055833f0525 0x38c05886590a06 0x1d3c22d86d68157))) (q (q (w 0x3c0f1865303b3 0x6d416f823f012e 0x18243998213042a 0x26c05886550572) (w 0xdb416f42318156 0x1ca465485230c42 0x2c439986090572 0x8f41998292847b)) (q (w 0xae439480b10cb2 0x1ca411887330c12 0x8c639986090572 0x31e422e859f0a45) (w 0x4942a782190da2 0x26c11887490e96 0x1ccc30482b90e52 0xb5c19b836c824b)))))) (q (q (q (q (q (w 0x167c3be42318a02 0xdf44cf8894847b 0x8f411fc87b1106 0x187c007810908ba) (w 0x1b4411882df036e 0x153c0a882190d76 0x2c415c86090e66 0x140438f80ab0136)) (q (w 0x2d6444a4231824a 0x220c06688890046 0x2c432b889310f6 0x4fe399813e8527) (w 0xb5e43e8a7d1121 0x6f416b89f911f5 0x115c2b487330602 0xb7c19f86870a02))) (q (q (w 0x6dc23f803700b6 0x4fc00780970cb6 0x195409280ab0572 0xde05883ed0c12) (w 0x1954092c2170dad 0x1824399865308ae 0x8c216bc0b10136 0x2c432a82d71412)) (q (w 0x1ccc329830308ae 0x384216bc09b0c12 0xbf416b432f836a 0xc0c1498841006e) (w 0xde30483ed065e 0xc0c16d900f047d 0x1aec09281510212 0x39400781e30ca6)))) (q (q (q (w 0x2c432a8733006e 0xcbc22b80ab0136 0x21ea01bc60907da 0xdbc3c4813f0b86) (w 0x8c44a899f0e7e 0x2c432b88931112 0x78c32986bb019a 0x1ccc30482b90136)) (q (w 0x1abc1b18230819b 0x25c4ad830305be 0x33400780e5036e 0x195c15c8609006e) (w 0x1a0a01bc0ab0162 0x1ccc444850714ce 0x25e30480030572 0x13ba055c10f1111))) (q (q (w 0xc1408682651e12 0x18ac19f8ba302de 0x2ac00781b705be 0x36ac37384ad0d0e) (w 0x1ccc17e86530d76 0x26c32c82b90c12 0x195432b82810006 0x25c058865b0776)) (q (w 0x22542c683a08157 0xae430482df067e 0x194c6148300819b 0x16c0de8059024b) (w 0x6dc0fb81f1001e 0xae43048733032a 0x33404d80b10caa 0xeec14080970156))))) (q (q (q (q (w 0x221c058865b10fa 0xd5c4394059806e 0x221c06988950b1a 0xc0c4418059006e) (w 0x16605886571126 0x18ac35789a70431 0xb7c01982f90246 0xbf432986d1146e)) (q (w 0x43400781b70ad2 0x18243998565021e 0xce02c809b0572 0xcc04bc159110d) (w 0x25a019c059006e 0x16401b8033020e 0xdc57b80968067 0x492055c0590136))) (q (q (w 0x15942b4800f03c6 0x26c01b8033012e 0xae402c80b10caa 0x2ae05587330c12) (w 0x21c2066c1b5183d 0x17342a0412590f2 0x26c01b8033012e 0x25d20a8c0ab00b2)) (q (w 0x28bc32981df0b42 0x115c0a887a909c6 0xcc04b85650156 0x195c04d80370606) (w 0xae402c80b10caa 0x1892019c7330c12 0x2b0c485403798f2 0x2c44290405991fa)))) (q (q (q (w 0x27cc57d409b8a02 0x2c61e88a588157 0x54627a857714b5 0x1b7c248854d13e9) (w 0xeac3c6878b0492 0x27dc39f8cc508da 0x9fc547415986a2 0xf8c26e844e8463)) (q (w 0x9960c684cc847f 0x1a846888e690ed1 0xb5e3858a0c8527 0x2782182c79d1ab1) (w 0x27dc3ad8d3f08da 0x1cfc3ae854d0e7e 0xcbe4cf89410922 0xcba19bc7110fc9))) (q (q (w 0xf3c4a2436986ae 0x1fe43df87b7148a 0x1d6a1b6c6c715fa 0xe861aa83ab0442) (w 0x14ac15986330459 0x2ea426485bb06da 0xeee7e084011282 0x1f5c49e84f906d9)) (q (w 0x3f041dd83810f0e 0xf5421b436d8802 0x209c24a84890d36 0x29142328e308777) (w 0x10c43d843cf8f7e 0x13ec4d983bb0912 0x263c29a852f09f2 0x1fec3fa8ea710ae))))))))) (q (q (q (q (q (q (q (q (w 0x94c4c743bb8ff2 0x117223dc9410863 0x13262c9847f8b32 0x2c82266c37914c5) (w 0x62472744ef8b9e 0x14ee2cc8f8e8a73 0x368a2a7c7931add 0x141449b45678f26)) (q (w 0x15a60c489088a0b 0x313230fc7931371 0x1e640a246218e6a 0x18ce3cc8d22828b) (w 0x28a2320c59716b5 0x1c5483f4643883e 0x191e3cc8b348c8b 0x273208dc6090235))) (q (q (w 0x9c475b465387a2 0x1a0e39a89ca84e3 0x12ca050c45b0141 0xf945b844b383d2) (w 0x192c12b82d28d4b 0xfac22442578dfe 0x1ae410986d885a7 0x1ac64ee8a748893)) (q (w 0x1c4a378c4d50955 0x89c51d457d8afa 0x26523a6c35b13f2 0x1d723b6c4550e7e) (w 0xf9422e47a58afe 0x1ea63bb80ff1d36 0x1ea3dec4b71f35 0x7c23f2c00b001a)))) (q (q (q (w 0x122454447ef9812 0x179c57e82530dba 0x18a2432c941131e 0xbb2438c65907d6) (w 0x2622192c3250646 0x21ce39886090cb2 0x1e643508b5d05fd 0x228e1a2900890f3)) (q (w 0x95a452c7971a19 0x19240db81af1da6 0x344467d86090e62 0x19a46b242578caa) (w 0x23c60be8d52918b 0x234e2e788d31631 0x360c29f84db0851 0x1c7c38a84570bee))) (q (q (w 0x242609a89f691f7 0x121c4c7490f8266 0x94c31f49378912 0x172c46b493d8496) (w 0x1fac252844891af 0x2d9c568820514ea 0x1c6470984e71aae 0x3592224c6770e76)) (q (w 0x11dc651493f8cea 0x109c4894945888a 0x25860e3894c92b7 0x25d628085931a15) (w 0x327c22b80090411 0x1eea4c1c6091226 0x26f44d449898336 0x13dc74449959476))))) (q (q (q (q (w 0x267628c851509ea 0x2e124afc38912bd 0xf4428c8f6508da 0x37c43e98552934f) (w 0x1c4427a84f708aa 0x1a5c79c89f89363 0x17a409589f69373 0x4ae2d88573218a)) (q (w 0x192a4e5c5b108f5 0x19643048fff1726 0x273e10287ea939b 0x373214bc29f052d) (w 0xa7e23b847d139e 0x1c8c6e580291429 0x27763878bbe939f 0x29ea4f0c7a71ab1))) (q (q (w 0x1a6c7a449f38b62 0x27e242bc85708aa 0x12bc2f64a0994a2 0x28a6753906e895f) (w 0xec412282490c7d 0x1a1c7134a49927a 0x179c232875894b7 0x1e6405b4a638b06)) (q (w 0x299e3fd8856816f 0x1d8253dc69116d5 0x16b47714a7d838e 0x3d941fc8160951f) (w 0x251c3c54161953a 0x301463d82f0928f 0x34d254ec379038e 0x41343ad415782ae)))) (q (q (q (w 0x1ff2561c4b90d1e 0x1ff637286e90442 0x28ca470c35711c1 0x128c0284a3381ae) (w 0xd642448df080a3 0x11844f8894b0f12 0x29a428c870909ea 0x12262c085e701be)) (q (w 0x3eda4e8c79713a1 0x2f5c75685ed043e 0x2d945e08beb1732 0x2b461be817b0762) (w 0x18c23f7c1bf0fdd 0x139c6f54aef96de 0xd961b2887e9603 0x1e2a545c4671515))) (q (q (w 0xb5e1bc81c705ae 0x24ce282893308b9 0x2c86304865519f1 0xcb2591c6cd1645) (w 0x2cd63a382b30702 0x55a19bc3370b65 0x275a0abc7310832 0x9cc63249d78f2e)) (q (w 0x2f4c4ce4b3f9366 0x252c7498df096a7 0x2d765ef800e96b7 0x2efa5a1c2b51685) (w 0x1e846a747438e86 0x2854018873696e3 0x285633a83e71a82 0x1bf438282631a49)))))) (q (q (q (q (q (w 0x9a419f83c7076e 0x3d3c79f8a550d0e 0x21f43cf8d4f111e 0x19d41858881062a) (w 0x1cdc1e4851684c7 0x1fd4431801101c2 0x3b3c29883810c32 0x1cfc2d884f30f1a)) (q (w 0x37dc4478889112a 0x2d246ac87170e5a 0xab443e879f058a 0x4154446830b1102) (w 0x2852279c891062a 0x221c5a487170e32 0x4154162888d09e6 0x13ce4488885062a))) (q (q (w 0x415427982631109 0x9a477f44f39122 0x373423e805b0e0a 0x251424f89e308ba) (w 0x139c300855d0c1a 0x333c74e887a8e6f 0x71c84086a308ba 0xc1482b888f0e2e)) (q (w 0x19d41628737111a 0x139c300855d10fa 0x223239bc8891a26 0x98c38b8719142a) (w 0x98e3cf82c51912 0x2dc422e847d1655 0xc2c4408737051e 0x139c300855d0cea)))) (q (q (q (w 0xc541318d130f3e 0x3732131c88b110a 0x139c4f18cd10096 0x224427982628e6f) (w 0xd7452a4263a0aa 0x1c5c38c8a15111a 0x1e7c57088871912 0xc2c440887d058a)) (q (w 0x3d3a279c885062a 0x32244468715162a 0x13cc44a909d028a 0xef443e82c50f3e) (w 0x98e1318885062a 0x2254446819d143d 0x22243968a911692 0xc2c44082ad04c6))) (q (q (w 0x4154442831510fa 0x298c6f842639122 0x13ce39f874d1282 0x9524f1c3871975) (w 0xd245f04a15979a 0x1d5c48f8524943f 0x92c812491f8ade 0x92e156896505de)) (q (w 0x1112128c59904a1 0x121c2f74417882e 0x2c562ea8b7c890f 0x12ae20985cd0955) (w 0x21fa595c35d13f1 0x15bc03e88951456 0x16a45b687009457 0x2caa5a4c4e71a52))))) (q (q (q (q (w 0x28ac44a8b490d0e 0x1e8c181807d10fe 0x18042b78a2c9457 0xc0c43f8a2b0782) (w 0xc0e03e87a309ce 0x221a14ec29d1575 0x10547f941938326 0x17fc2ae86009457)) (q (w 0xc0e18188909693 0x2cbe0f18ce3165d 0x325a5b6c56f1489 0x1cd40838af706d6) (w 0x324c3558ff696e3 0x115c1c78bb50726 0xc0e1818884970b 0x298c432814902a1))) (q (q (w 0x16e44a084cb0bd2 0x15fc52282290e7e 0x546646887e8293 0xd6c4fc822705a1) (w 0xe0c1c589b28997 0x29145318864971f 0x27dc1af834b0256 0x2912095c5870e7e)) (q (w 0x197c5c248658d0e 0x222255dc4dd1576 0x2aec01182f915be 0x1c7c38a838f1926) (w 0x2ed435487790e92 0x2e043804b858f32 0x2aec5c28ed49703 0x2ed4354838f1926)))) (q (q (q (w 0x224444283030f32 0x22321c7c39316aa 0x1a1c55dc87d1e9e 0x22443cc856f0efe) (w 0xf1c1528868970b 0x3a0bcc16f02f2 0x5e42f44b93804e 0xd845c2887b0b72)) (q (w 0x5143cc838f0612 0x222c4478891110a 0x1bcc48b41798606 0x2b9639a8ae48de7) (w 0x13dc677819d130d 0x1ecc28c85150042 0x1a9c73284810ade 0x18ca240c45f09ba))) (q (q (w 0xe404284810b42 0xf6408f81e70012 0xb841cf8215039e 0x216572810d0f32) (w 0x21408fcc8b0431 0x2163cc830918ea 0x1dac22b84dd1fed 0x1d243198c930b42)) (q (w 0x2121ecc7990e96 0x221c12082c50fbe 0x5e41208ae507b2 0x22141c783610606) (w 0x158c2d040859122 0x32409141798d4e 0x3262b1855915ca 0x1e6406481790ef1))))))) (q (q (q (q (q (q (w 0x140e786331112 0x3263cc811f058a 0x1914698829d08b9 0x1ccc064871d0e92) (w 0xd8418180850cbe 0x21644888850f32 0x57402684eb0131 0x1c9413387030602)) (q (w 0x31ac36681df1802 0x223a04cc65f0e66 0x2b1c43d40c99576 0x61c08fc56f1116) (w 0x1f7c3d941238606 0x21f44468887033a 0x9040c88ae5058a 0xd84181856f0246))) (q (q (w 0xc240428217016e 0x22444428145071e 0x1dfc34380c88247 0xa5405b80990246) (w 0xc240a28085042e 0x22443cc8361110a 0x144444085871e 0x77c07684190133)) (q (w 0x2de162865f0d9a 0x7c2064cb550192 0x37c43b8bff0392 0x2dec1688469055e) (w 0x2234447819d108e 0x221405b80c910fa 0x2d54121833f0ea2 0x2de1b08891010a)))) (q (q (q (w 0x1c941208621023d 0x1a843238f1f20fa 0x221418180b70cd6 0xe3c3cc8361058a) (w 0x22440428b5506ce 0x202c1c640858612 0x3264a080b78fe2 0x1ada08fc79f0dad)) (q (w 0x1824238862707da 0x2f7a091c1b90cae 0x1592029c42500a6 0x174c22e415d8586) (w 0x161c1a887c68323 0x189c0ca803310fe 0x22546ac86ef0c12 0x73e32b86090196))) (q (q (w 0x28e41f8847d19f9 0x99e32b8609217e 0x18243958abd001e 0xe7c2ee89e0852b) (w 0x1adc78f41cf839e 0xa46a18096853b 0x73c32b83eb10e2 0x334c04b42c38c12)) (q (w 0x10740e782c3001e 0x28ba161c6090cae 0x193c184c91305fa 0x195c30480cb0e56) (w 0x288c5e0889e86cf 0x37144f385a912d6 0x1ab422e856505ea 0x107c57d82131e3e))))) (q (q (q (q (w 0x32c35d872b06ce 0xc340e786570c12 0x73c16180970066 0x3a161c8811122) (w 0x1d943b78abd217e 0x190c36b82131e3e 0xc345b1830f09fe 0x1cac30486570066)) (q (w 0xcc04c81ce86cf 0x182406582c306ce 0x35ac44081cf0cae 0x397204cc881039e) (w 0xc3c61e82c10a0e 0x220a065c6570c12 0x244ad40998132 0x28d411d81b908ae))) (q (q (w 0x18243958cfd08e2 0xc2c04c41cf8cae 0xd5c4fc40999102 0x33f434388951106) (w 0x1e4c0aa42c38616 0x1ab422e888b06cf 0xb0e161841f19fa 0xb0c32783090c91)) (q (w 0xb0e32b86090e56 0x2bec184c2130539 0x2bb420f845d0aca 0x182439582f505fa) (w 0xfbc16e80330cae 0x195c304872b0bae 0xdac3d342dd8586 0xfbc22e42f58aca)))) (q (q (q (w 0x854822874e871f 0x141c23c87291e3e 0x31e41c7800f07e6 0xc3c6ac82f305ea) (w 0xb7416180330616 0x192420f864b1a6a 0xbd630486570e56 0x32c1098afb09c5)) (q (w 0x195c30486271e3e 0x84c57d40cb8066 0x222c3c9829d1226 0x356451780cb08f2) (w 0x1cac16182dd05ea 0x26401986570c12 0x2d6443d40cb9102 0x5b444482c39106))) (q (q (w 0x12a414a8729019e 0x340c17982f7094a 0x2bec08d86d703b2 0x225414e8213042a) (w 0x195c304872b0f26 0x1e9a16ecd590066 0xb7217ac917000a 0xa044fd42dd88f2)) (q (w 0x23bc48c88bb061f 0x5b4056816f0586 0x1ca410480cf165e 0x115c25284a9052a) (w 0x76468182f305ee 0x2bec08d86d7196a 0x8e401a8213042a 0xb7411786271e3e)))))) (q (q (q (q (q (w 0x1cac17a8793112a 0xc2c32b8d590c12 0xc22056c03310fe 0xf9417a8afb0f26) (w 0x2bb42508055084e 0xcc30480ad05fa 0x2b66ac86570616 0x28d423a844f039d)) (q (w 0x6e401486570c12 0x11c40198cfd0476 0x143c98916819f 0x15ac07580d08237) (w 0x3c22e85091cba 0xf9c1f283eb082a 0x142c005820881a3 0x8543a78729052a))) (q (q (w 0x109c22b845b053a 0x78c17e82f301a2 0x33c056864b0c92 0x18243958d590236) (w 0x26406580330cae 0x1bd444540ad9102 0xc3404c80ad0197 0x323c4b940999102)) (q (w 0x3d9427b87b6815b 0x3467ad887e819f 0x2be442180d3123d 0x42c5ef411b833a) (w 0x42e468d887c82db 0x412c4408a0310fe 0x27b20e7c099111a 0x21f444688870fbe)))) (q (q (q (w 0xd3c85c41d990fe 0x264183887f03b2 0x7ea0ecc8812096 0xf444483071ef6) (w 0x73c44a8f7b03b2 0x73e82588810132 0x26620ecc19d12d1 0x2242104c1d90ade)) (q (w 0x175c5ae41cf839e 0x346c0028894845f 0x26444690b91112 0x2204183887f1122) (w 0x3bea002d04b10fa 0x22143318d4300b6 0xf2456a888707a2 0x21fc002814301a6))) (q (q (w 0xa0404c888d060e 0x220443e88912172 0x17542a44005a096 0x6040024143883e) (w 0x42e455188812172 0x412c04c887d111a 0x16440830710fe 0x2dea11cc3d11009)) (q (w 0x145a14ac2af0682 0x28fa040c0810e1a 0x14445429d8d12 0x222c37a8005839e) (w 0xb0e82588b2839f 0x2063ef83d10101 0xeea16ecd570009 0x3b2179caaf07f6))))) (q (q (q (q (w 0x21fa17ac6cb083e 0x2204183857f14e6 0x73e39f90bb039e 0x221c1ab82091409) (w 0x42ec04c888d10fa 0x1e4444a904b039e 0x572002c00505ba 0x115c85140998016)) (q (w 0x182457d86d7193e 0x73e3448a9682bb 0x21fc1a78d2b0009 0x7a439c898d0626) (w 0x27c47d689f685bb 0x21fc17bc35106f2 0x35442c9845c85fb 0x1e4c17e8894860f))) (q (q (w 0xc4c16e888b0e76 0x143958739131a 0x3a6216ec66503d2 0xcec7c642fd832a) (w 0xbac02088088613 0x32521c7c2ad05da 0x369c50780ef037a 0x295c287892487b3)) (q (w 0x21fa0e7c689039e 0x1e8439d40818102 0x3d6c43e43ef9116 0x2234188887f05ba) (w 0xfbc32e88910cae 0x1f7c76c43fb8e56 0xc4443f8d59111a 0x1f6a20ac39f0e72)))) (q (q (q (w 0x10541f788870cae 0x2254493888b1ef6 0xfbe395839f07f6 0x187c6ac8fed062d) (w 0xb843c98f7b0b36 0x22521fdc6f5000a 0x224414083fb099a 0x21f444180050dea)) (q (w 0x133400243fb85ba 0x225416e887d0502 0x224220ac3ef1106 0xc164458415060a) (w 0x32c1ab8bdd1121 0x220c44a8305111a 0x2d0c17840cb87de 0x1a3430a430585da))) (q (q (w 0x3bc17683050e1e 0x167422e841f0a82 0x17ec0b783b0882b 0x173c5878011082a) (w 0x22441408367000a 0xf4416e887d0dea 0x22143c98d59111a 0x366c44140119ef6)) (q (w 0x220c448828110f6 0x4437a82dd10fa 0x220c1fd8887012e 0x220c44580cb06f2) (w 0x3f12008c3ef000a 0x258c30040cb855a 0xd4406543ef8b36 0x27d42ab832c87f7)))))))) (q (q (q (q (q (q (w 0x133220ac4911512 0x26422e44278502 0xd6c5404099a142 0x11f62bf8be688e3) (w 0x22541888e0b10fd 0x3ce008888301e6 0x21f44488db901a1 0x1ee428f40d185ba)) (q (w 0x22243ca84ff10fa 0x107c2ea80fc8903 0x12042cb859f08ba 0x3cc44482dd1106) (w 0x12060778d4a81fb 0x2ef2271c56f0bd5 0x138c6848c271a3a 0x13fc00885dd0b72))) (q (q (w 0x3f443d817510f6 0x3cc444842d20aa 0x225430680110982 0xc4404040fd9106) (w 0x221c44182dd10fa 0x20644880d101fa 0xb8439586d102b9 0x3562068c657000a)) (q (w 0x20444688830f2a 0x99c109812281fb 0x168c6428b63023e 0x341432b85dd05ba) (w 0x20444680fd0022 0xc4407988891106 0x2d5c57d40fd9106 0x224435d86091306)))) (q (q (q (w 0x1ab410b8098823f 0x1e540af815d01a2 0x14170872b023e 0x1304444842d1106) (w 0x341432b860905ba 0x20444680fd0022 0x3a04cc0f31122 0x14c3218c79018a)) (q (w 0x13fc68489bb217e 0xb7400282e10e56 0x262029c6570c12 0x223407e80530622) (w 0x3cc44488830102 0x20656c889480a7 0x220c04cc79f16c5 0x3cc44480530cba))) (q (q (w 0x364070847080a7 0x220c3ca8a6a81a3 0x3ce02988850cc6 0xb846d88ab71119) (w 0x98c44282dd000a 0x15fc441873f00a6 0x3f600880f3112a 0x225407e90111111)) (q (w 0x38e207ec01101e6 0x11f44468d050d76 0x2254441805304c6 0xbba08fc01101e6) (w 0x2dfc07782ad01a2 0x2234391854510fe 0x36c402484190622 0x1cac07e811f1112))))) (q (q (q (q (w 0x221416e887d05c2 0x220c002805304c6 0x2dfa024c0f3112a 0x48a068c6890236) (w 0x3ffc1338cfd0476 0x21fc068888d07ce 0x225402488870622 0x221413186db01e6)) (q (w 0xb7443e888300a6 0x1d4c3f3829c8093 0x80c00840538d12 0xfea079c0050092) (w 0x2cc459e40fd86f2 0x345c16a877c8237 0x47e3a485970a02 0xde4091c2810761))) (q (q (w 0xd0c4d9415d8302 0x85e19f8dbe82bf 0x42133c2c5062d 0x21f4002804902ba) (w 0x225416e8d6b1122 0x574448400581e6 0x1267038ca08023 0x1f12079c3571f0d)) (q (w 0x19345f3415d8e8a 0x3b8a14ec73f163a 0x16d42f342d58d82 0xc461e58df085bb) (w 0x1d6a18bc3510595 0x21fa1fdc35b1a4e 0x2ccc47344718626 0x2254002830d11ca)))) (q (q (q (w 0x3d54447447d8b52 0x2ccc47a44e3800a 0x225418a800509c6 0x23da271c47d0b52) (w 0xc5423e84e3134a 0x256223ec8950b52 0x166c271cd0b178e 0x14264448f0f110e)) (q (w 0x1cec38a87190e5a 0x11f43c988850cf6 0x2c942e886d888fb 0x2d9c03b8205031e) (w 0x26b45888ee719a2 0x142e2cd851f0ef6 0x336c6e686a707ed 0x17cc004806f19aa))) (q (q (w 0x34f424f87370856 0x1c5438b87190a16 0x19dc0028eb10e76 0x220a285c79d0626) (w 0x188c105826914ee 0xc4c43f850b112a 0x2d9c02b86771b9a 0x11f436d826300de)) (q (w 0x1c140ff862680af 0x1c5c27383f700ae 0x3734004879d0e76 0x15e23e867700de) (w 0x1ac4382825b13b5 0x2d9c02b83e508f2 0x19dc002806f1b9a 0x98c28584e70f3a)))))) (q (q (q (q (q (w 0x263a02bc47d0db6 0x98c28588950b52 0x2c9435d847d0db6 0x15c6688b67040a) (w 0x19dc3ce8d65000a 0x81459c405788fa 0x127c2528ca316ce 0x11720ffc4e708ae)) (q (w 0x5bc3008b49053e 0x1e740ff84e700ae 0x343a02bc47d0cee 0x7fe12d82130d72) (w 0x139c6518a7513b6 0x1ac41028dcc853f 0x1b62102c4e70e06 0x1bc42e820503fe))) (q (q (w 0x1c64668849f1c26 0x15c39d8b630892 0x1e7433b80050a16 0x221423e86db04c6) (w 0x2e2c1e4824680af 0x223c7aa904a83ff 0x3c8c22e4205800a 0x1e4c2cd80fb0a76)) (q (w 0x221402b8205112a 0x1cec396809687ef 0x81444a44498f26 0x221433d83f70892) (w 0x8160f48739131a 0x11241fbca011129 0x166c55588948893 0x17dc43f856f0892)))) (q (q (q (w 0x139c189816f2096 0x220c448879d1a26 0x19ec18a8057040a 0x1e4c07d4057910a) (w 0x8161bc890c81f7 0xf9c4ba8e07089d 0xf940498c2e8627 0x1ce44c6409389ba)) (q (w 0x1a340d18c12862b 0x11f63968af28893 0x147a18ac39f0629 0x127e3a48597181e) (w 0x2632285cc790a39 0x11646ef453b873e 0x1a5441545458b2e 0x36c70b87b11d82))) (q (q (w 0x1d7c384874101aa 0xd743b1875d13e2 0x12144be4557855a 0x12161ae85570eba) (w 0x53e422814f12c9 0x5262bf814913ed 0x261a16ec93705b9 0x1686170856b873e)) (q (w 0x1db22d1c6891655 0x22847cf85bf070e 0x1cfc74f898f133e 0x188e08285408bd7) (w 0x1ea322ce9b0091 0x291203dc0af1986 0x15fc1e787a518ce 0x191e2da85ad0e7e))))) (q (q (q (w 0x3e82324c5b915a1 0xde45dc464d9412 0xebe2e683ae8caf 0x344232ec4e113ad) (w 0x21fa331c6a118f2 0x1c441fd42bd857a 0x1b0c5f486e88ccb 0x56e3cc815a8d73)) (q (w 0x170236bc2271615 0x29441d98cc5043a 0x12e421e45c1869a 0x2f429946ef9516) (w 0x1ec449e8c350afa 0x3e7c78e8433086a 0x2fa419486b9074a 0x18424a873f0d86))) (w 0x43580ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,2040039),(3,220453289377796),(8,1080917241245392937),(11,11953868503918762827785),(12,10773348923201055662093),(13,508966136890007593),(17,139102516093015),(18,1157564208629350464),(25,127008962437301),(27,71335183677961896652873934),(30,9335079439123485098071),(36,8560302679977648242821),(40,126457260597391),(41,7858979576872180686908),(43,136904298537032),(44,9298113886226611609650),(47,29319882625419318772744236),(49,139104865656919),(53,633901773859728835223649689800),(56,508963389251969097),(61,515043509127709532470593568902),(62,139103321989303),(63,74357793388417197140197542),(64,16912130101),(65,418870503500283925),(66,9334921796638550655048),(67,53332622876737),(68,34155475169369098644021280),(70,539804728798110070748749037703),(73,8892375604549394178217),(74,27203708975713965157236780),(75,16980295892),(76,1121528813937418433),(77,986405429537308807),(80,4685749185468306613876755190439958),(81,441397847418920998),(82,1783460090746355756),(83,7637744768020833730696),(85,9298289548613520146631),(86,34155733500347324243025952),(88,486444291267928137),(91,19345137664825822487609374),(98,74357276821027540949966995),(100,309513421939550492413498064926),(101,2398355985748178935849),(102,9335083949869669720237),(103,122407465861130195111559172),(104,7858875987482875699241),(117,14228553877),(118,1071984270166769830),(121,563012080190865449),(124,508960088569323561),(125,1139547610023706843),(126,562985691240636457),(127,1085494519158989007),(137,30240126918697),(138,74356280566225577106915463),(141,74357498236005668173193351),(142,8080642276071874658451),(143,5132058767558347808823805551747237),(145,508942496181854240),(146,1080969473349263401),(149,68725987065943),(152,648580473110831136),(158,51130982113313),(159,8523251546600273862791),(160,192968183365676),(161,74357461270451130555687062),(162,9335137994714801250492),(164,68725986992159),(166,12282306612),(167,240189083004140848546203312159),(168,77380587633869974691758132),(169,12953395252),(170,1153060607929049303),(171,8781695141207789461705),(172,563006032876912693),(173,1139543211641413805),(174,37178011155901248191430686),(175,27203708975713965023019052),(176,4990022472861050915551807011364884),(182,1040449725516734599),(184,1013430327111630998),(187,292768063391260689),(188,76473450488745095125958811),(194,414377898989232148),(200,1004420928229703839),(201,14363033721),(208,103914653884478),(210,454903698095767557),(211,10773132750418941878293),(214,67405252300894482151415941),(224,119860794851527),(231,37783101282028116576337973),(234,292763115857379348),(236,8117526714682196795433),(237,72846340956972236735357093),(240,4169419077551936315397),(246,10773389486384832880644),(252,53330676457503),(253,5132066196407398642239044331307188),(254,42540427923880029138430493289587458198),(255,574473393843658245207314833428),(256,216195324652363781),(257,68725986828343),(258,562985691240636448),(259,6107619350),(260,7858875980883054469161),(264,220455974060076),(267,103910358917182),(274,67074571862063),(277,30239120154646),(278,563003834994483255),(279,8523364151434700537988),(280,68723839148049),(282,17531453724441157293981700),(283,39216871107069651019518920144669016232),(284,454910296508080181),(286,9335178530960543686844),(287,8892375595753301155976),(288,16980295801),(291,70126147029208501911461908),(293,255033179546553311831286497284),(294,30239925592079),(296,1013427027905683604),(299,4888650045273899197649841059971253),(300,495452587550908438),(302,37782363308677425270931460),(305,136902150586440),(306,9445746393866841890961),(307,105565331456053),(310,1783457341564592145),(312,2271852729299684337516471925555249),(315,1992383480595245744132),(317,8302021238599640678559),(322,46733271162933),(325,33852284393686771224117264),(326,495452590638030895),(327,9445746393866841956512),(329,76473450461726246140805320),(330,454899300452180009),(331,132503634845841),(333,4058747614811174461495),(334,563012082606915630),(335,42540407629094653273488819960527028425),(340,508963386433019926),(347,8388993063),(350,12013690932),(353,136901411913768),(361,70126147083293487807922309),(362,37783101327077308130345006),(363,495452588222111785),(366,68725987049551),(369,8523332621290513662121),(371,9076811512392852299977),(377,11419342039569402597539461141567576391942203097132),(378,8892375605649576943782),(379,68723839262773),(382,408554368845263309126966394926),(383,9445872513900143747260),(385,1013416031312281672),(386,2287643987311497232388),(387,8302030245799030014100),(388,2535603291982183741980529763196974),(391,508942495577874464),(392,222854899623056136560672432172),(393,8560320698225253752968),(394,16711688232),(395,562985691106394148),(396,382851052867166270),(397,633901773564567340621071032340),(400,136352328122421),(402,33539064520726),(403,106113677393950),(404,67077793103919),(405,1783478785061494816),(407,4612190477665109000252),(410,119859586490514),(411,391853303446970375),(412,1108009767241474203),(413,563017031214342189),(432,12953509940),(434,139101174472756),(435,1139547610023682263),(436,563011532918104126),(437,1108009218089869462),(438,37783027504060120504393772),(440,139096341798996),(442,1819489987276906528),(443,35737819283487),(455,25995041347460474903707669),(456,106115691282591),(459,16979533911),(462,105565935476894),(464,563017027993190445),(465,77380587521267340966174880),(466,119687825511375798970826793),(467,77380587521257994244063262),(468,4169256927622238306335),(471,9187564039927376830671),(477,2535571097681963826411982419247148),(482,8302025743298712903873),(487,68724644716614),(492,574474001885821943890972172341),(495,14647138180724011819012),(503,633901773527669425848630968480),(507,138544639647797),(509,563017027187785773),(513,981899631423725713),(516,32989308690452),(517,486445391383535689),(519,88255274455431388676268036),(520,98531217821736868141146180),(522,166076406500958993480489496562583478845484),(523,8560226112736668975239),(526,8560329705973458854023),(529,14228070487),(531,563012080190808105),(535,9445872506202152771745),(536,68725785485359),(538,2535581002109378302528177295400969),(540,12885925949),(543,76472860093842898354847876),(544,77380144848943670346965168),(548,508963389520125997),(550,819742003734659205),(553,1085491219885859022),(554,224306412503116),(561,103909553528885),(565,549464995813982215),(568,16711491636),(573,8389378095),(574,1121520016971980998),(575,1013431426824708302),(576,1108003719927685143),(578,309513422972698779774437728296),(579,436901396831920160),(580,436900846606147637),(581,28715308972093318854197292),(582,549492486155345988),(583,4058707082415199346758),(585,9445872513898734166197),(586,62128246087753),(588,8560226109437932355718),(590,574473397090807682966138028164),(591,9335052420825128517766),(595,8560302678328783478967),(597,71939388270291888180371598),(599,436900846203641888),(601,74962256284648831390654481),(605,8523355139278918459429),(610,37480722248663321169739820),(612,123709890928846),(613,68723033874452),(614,68723839262768),(625,633901773896658347769571459273),(626,77380587593332631518183569),(631,1013428127954034847),(633,37782510954695309593600053),(638,14757823148216879308818),(642,1108009218089869447),(644,633901773896658350518417637577),(645,8449599697538059485390),(667,77380587570808036982833302),(668,8301967182756440096913),(669,12952993832),(672,122060220711062),(674,9445872508401713111253),(675,1013428127551529110),(679,9335174023513430990996),(681,84023517582450822507380754),(682,60479448145951),(683,37782326455722776493203496),(684,1040449725718405270),(687,70126147164364877029589126),(690,9335160511064878801074),(691,9335174023513430991036),(692,8302025743298309906577),(693,12952453160),(696,53332421550112),(702,302088200883787143912926838834),(712,1044949476249731207),(720,12953509928),(721,68727060865077),(723,5132006767728730303081102806540434),(725,62128917176382),(729,391843407506776071),(731,436892599463444511),(736,562985691106353184),(747,118209782145156),(754,37782437136186119910039598),(757,563012083210969143),(771,15033147477),(776,37782953708079925550268453),(780,562979093835259945),(782,138003138920510),(783,9335174029560744943764),(784,7932955736241568268447),(785,999917328065093779),(792,9335137994716411928752),(793,1139543211641413806),(794,74357830281905344559308966),(800,9445872504553489522901),(801,8560329705974398599375),(802,70126220946838673094656133),(803,309518863434079994479945261126),(804,6510092319),(806,14905532197249095270432),(808,55531042119757),(809,454914145604149284),(811,60477502054422),(814,1139543211977195725),(817,76473450461726245939486926),(818,563017029201076269),(824,15053106167432971141196),(833,64986773391275530333773922),(841,122060220711091),(847,69219231389185426411004063),(850,1085494519158907081),(856,633901471333153050184327495877),(857,563003284097769503),(860,67077793251375),(868,13503566162689428013134),(873,8855513641600037798089),(875,508963385963290661),(881,562985691710398512),(887,4612235519709502054408),(888,72846562295392469364818062),(889,1139533865389334624),(929,140212619958855378489330408779871489957894),(934,68723168157741),(944,463926289976598566),(947,2292159899516661791140634542882820),(948,1139543212379906212),(950,37783101232484672585809966),(952,16040042558),(955,8892371098751414640836),(962,51133398310982),(978,563017030140862524),(980,8892371100951109099721),(981,213856219611140),(982,53332018872340),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,77380587498711402630520873),(989,224851335888900),(990,436895898267099168),(991,51132458672198),(992,12952453172),(993,3350793),(994,29017724957496355706208286),(996,3186967),(998,3252503),(1000,1153060608666992819),(1001,3350807),(1002,5704687637),(1003,51682885427219),(1005,9335079445721427542209),(1006,3252517),(1009,62129655119919),(1010,109962438271113),(1012,3252519),(1013,77380144848953015792959657),(1015,247725470450524196),(1016,216057927548972),(1017,37783101282032515427893269),(1018,217707194990636),(1019,274853822103412251329483603998),(1020,222105241501740),(1021,224854020571180),(1022,279807697290302658488111005712),(1025,3350833),(1026,46733808115765),(1027,216060075294796),(1032,83017289097269),(1033,9445872508950864896200),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1041,3318087),(1043,222657145061452),(1044,14647120165776485146642),(1045,217709342736460),(1046,218259904036963),(1047,224307217989731),(1048,1787975784867209222),(1049,14647178705423942434820),(1050,495452588758982663),(1051,1783487578738401321),(1052,222108194734179),(1053,3318111),(1054,50583239294995),(1055,50583239565331),(1056,105015642783903),(1057,486444288650321940),(1059,454900949786730537),(1060,959377234770149510),(1061,9335065928324669931654),(1062,18135842856281024290144260),(1063,508963389050642505),(1065,4295409716),(1067,1010196855121254340687550840876),(1068,77380587552798587014054061),(1070,8892362091552025682056),(1071,1035942826683719814),(1072,9445872497405590012092),(1073,1787976884513071108),(1074,15905824860),(1075,51130847756321),(1077,9445746392767196111008),(1078,508963389050380329),(1079,119989577323913041765015622),(1081,1040457422434017446),(1082,3579096234050057658412),(1083,250089278182088114108220383238),(1084,76473450452700903064961188),(1100,77379554490089513994674321),(1104,7382458423),(1105,309513120482948917892873568300),(1106,9335137998564702724284),(1112,72845455396146612939251857),(1114,32989040254995),(1115,563012081533165641),(1116,508963389251788831),(1118,100059920695328),(1119,454889953395261445),(1120,98531513046213137300832328),(1121,900818887225442325),(1122,1121528813736173783),(1123,35737148137504),(1124,68726725287996),(1125,68726725288027),(1126,9445746393866908999839),(1127,8560329695528098078856),(1128,463901001746030623),(1129,9445746393866707402911),(1130,120960574726291),(1131,9445746396066267529375),(1132,9445746396066402181280),(1133,9187527987482803634230),(1136,68727060570167),(1144,35738288988177),(1148,633901768398830475038046003220),(1149,633901168695811224612172914893),(1152,7932969247040450379935),(1156,68723503538197),(1159,8388878357),(1161,74357793388417197140459718),(1165,563003286044188752),(1168,117111142457365),(1169,623997044287571266022216900756),(1174,8389533797),(1177,9076811512392852275335),(1179,8389271631),(1181,35738154885151),(1182,56629546967087),(1183,1121528813467656393),(1184,8389378110),(1185,68725785419807),(1186,70126110248358183530209478),(1187,495446542250442814),(1188,563009333223923780),(1189,6308913214),(1190,463909248217432086),(1191,463922444504735766),(1192,68725986746399),(1193,2028384578034299038793861311807492),(1194,1071984270166614182),(1195,67077793439806),(1198,67624126308374),(1199,51680737746966),(1200,463909248217456662),(1201,633901773527669425848631042248),(1202,34088551882774),(1203,47832447229983),(1206,6936791021115222950025),(1207,959382182840926341),(1208,959382182841196677),(1209,1819516376227160096),(1210,1031448024424554697),(1211,76171182117838041390915780),(1212,60480052568134),(1213,16643711061),(1215,454910297179234340),(1216,128101158518856),(1218,12281446440),(1219,4295409704),(1220,15089675365617135403014),(1221,12953395320),(1222,8053588008),(1223,8389509214),(1224,463926290647785513),(1225,9187491976835109216406),(1226,247727119650816006),(1227,633901773564526867605167014047),(1228,4612140932571314167849),(1229,990909030104408265),(1230,3394583758416736583686),(1231,8389509182),(1232,999917328266420359),(1233,67076518060087),(1235,269901457077455982749745725444),(1236,30240126828564),(1237,30240126607365),(1239,9445872508951536042172),(1240,212951379493263056944465543198),(1241,3320765255823988736044),(1242,98417364869254),(1243,117110136283270),(1244,68726255534125),(1245,120960709206164),(1246,274748717414916102),(1247,76472970819349935096955080),(1248,62129319952446),(1249,74357461301979076927676551),(1250,9445872508950931939516),(1251,125352715100269),(1252,138544975421525),(1253,68725987008559),(1254,609138438938101369166222458921),(1255,4706086068968265568331064403099785),(1256,76473450493253093336817872),(1257,6308741171),(1258,463901001746030614),(1260,46733808001044),(1262,463909248217538601),(1263,981901830849675412),(1265,56628540227631),(1266,8560329690577946525758),(1267,1108005919286091926),(1268,463901001544704022),(1269,8560226109437798129797),(1271,35738154885152),(1272,32989040254996),(1273,68725987008577),(1274,33854018585810625662386222),(1275,8389361724),(1276,8389492796),(1277,35737685065760),(1278,8389402689),(1279,16912228417),(1282,16710549556),(1283,4612194960923569856553),(1285,3800466176181140906025),(1286,35737819299878),(1287,35737819324454),(1288,35737349390367),(1289,9187478466036428349572),(1290,4058562949632722518030),(1291,727939572700690847966047551493),(1292,9335178533710396661973),(1293,9076816018191838306482),(1294,68727664812085),(1295,68725651234869),(1296,86867257516055),(1297,508960090515644448),(1298,109960826789897),(1299,53332153090118),(1300,2474709014497637597165485470105644),(1301,8892371098750877769924),(1302,16912187445),(1303,131406069620886),(1304,2292135137996457148764911801876486),(1305,25691813696313193794682884),(1306,76171182117838041390874820),(1307,139100905971886),(1309,32989040255012),(1310,30226466255621554296102916),(1312,454914145604223049),(1313,1040455223410835663),(1314,8389492828),(1315,9445818456958840709280),(1316,463909248888594464),(1317,9335097462319832735908),(1318,495452588020785190),(1319,34088551882790),(1321,463926291520200745),(1322,454896551404675113),(1324,486444291267928132),(1325,130300517498945),(1326,328789163828887559),(1327,68727664771137),(1328,454892702644117542),(1329,563017030140936269),(1330,508960090515800137),(1331,2535578529251540516355800075452460),(1332,53332018872373),(1334,67076517978143),(1335,8560329707622524969126),(1336,127005875298344),(1338,633901471333153050184327495884),(1340,563017031214440493),(1341,563012081197359145),(1342,463926290647719977),(1343,117111143178387),(1345,68725986893841),(1346,454910296508121096),(1347,8191322751502737924134),(1348,33854018585804027250196524),(1349,68727664648261),(1350,81919790981188),(1351,309519165997576291463540981806),(1352,1139547611097391305),(1353,29140346839060),(1354,508960089106333764),(1356,68725651431484),(1357,563000536661000252),(1358,8191322699276136931369),(1359,9335137994715606622356),(1360,55528894382085),(1361,454899300049428500),(1362,53332622876704),(1363,436895898602676297),(1364,8560329682331609342039),(1365,68723839262752),(1366,563003285440143392),(1368,30240126844950),(1369,117112081981461),(1370,8560320698775009263749),(1371,563017031214735452),(1372,563000534983155732),(1374,9224480046622218576019),(1375,130300517253180),(1376,46733606690866),(1377,37783433377460240830177313),(1378,8191075032088595030158),(1379,6510313503),(1380,1108007568553975958),(1381,9076816017641746686098),(1382,53332152950825),(1383,8302025743298779676831),(1385,8560226109437798293637),(1386,118211795779732),(1387,623997044545875231447554105545),(1388,8389304373),(1389,563005484597682249),(1390,139102919499972),(1391,74356981655105213906362518),(1392,68725315903541),(1393,495452589698629654),(1394,9335020892328396513439),(1395,1153045214430617760),(1396,67077793439838),(1397,360328106927792145),(1399,9335137994716411928769),(1400,1139547611433148617),(1402,1108003719121903763),(1403,118210789040275),(1406,4095641104608263618604),(1407,508963389050462263),(1408,5192893615155299808378178881724585),(1409,495452588557656105),(1410,508963387439767593),(1411,68725315657759),(1412,1067408643198722116),(1413,62129655570480),(1414,67627347927110),(1415,1040453574142976132),(1416,12080816263),(1417,68916630976875148218654852),(1418,7933045821429597528223),(1419,9445818456959444705440),(1420,9445746393866908729503),(1421,9445818456958974943392),(1423,9076870067985173766183),(1424,1085494519158710445),(1425,596756921412191515098672783505),(1427,237713202851810145945258303511),(1428,609133602644441497256705409062),(1429,8389492789),(1430,62129320009773),(1433,68727060881502),(1434,32989308706842),(1435,9445872500153832145056),(1436,77380144857962415681773744),(1437,60480052568102),(1439,2211030262009598127979195036737580),(1440,56631627399206),(1442,9335043396576530505822),(1443,131951059410985),(1444,1153045214363517088),(1445,8892371098750474584199),(1446,6494006103054195196039),(1447,131954818285649),(1448,1139534415078768788),(1449,3579082728199514390534),(1450,139101174472878),(1452,68725315739679),(1453,34155622797368732877774892),(1455,508967238280945737),(1456,68725315715103),(1457,140754200363223),(1458,35738154696735),(1459,8892344063958369771656),(1460,4362510367),(1461,508966136889843753),(1462,14832083052),(1463,1139543212245393585),(1464,8302003219252859297939),(1465,508942496181780497),(1466,9445818456959444811983),(1467,72846304058987637320040653),(1468,508966136420106257),(1469,454896551270432809),(1470,8191322758108935544991),(1471,4612194980714644938793),(1472,77380144848943668265959486),(1473,1130530513351917630),(1475,508960089106317320),(1476,68726859161631),(1477,382843355748802580),(1478,31131979875570177766735876),(1479,3320765255824324263967),(1480,91812442480676),(1481,81923415285894),(1482,62129319755838),(1483,508963389520142377),(1484,6510305342),(1485,463924641380319239),(1487,60479448293407),(1488,495452590638030889),(1489,508942496047636512),(1491,37480722248671019093557292),(1493,53332421550148),(1494,6510305312),(1495,633901768398830479986183807017),(1496,77380587498685011130130452),(1497,9335137994715740938441),(1498,106115691372716),(1499,109408789782626),(1501,1071983720276877513),(1505,60479649538079),(1506,7674777890300112208007),(1508,62129320009798),(1509,5132046386948807724935747141689520),(1510,3691388975),(1511,454916893846347846),(1512,807167736395659413863899660294),(1513,53332488609865),(1514,508960089911697440),(1515,6308716575),(1516,62129655570512),(1517,563012082741321796),(1518,68727060865084),(1521,8389361723),(1522,68727060791341),(1523,68727060865116),(1524,8187682863),(1526,139105066926284),(1527,8389140511),(1528,37480832969667857997201452),(1529,62128917127199),(1530,549499634591744047),(1531,33853465129440271045066768),(1532,8892344070555909496992),(1533,3959873574),(1534,1040453574143418569),(1536,9445818460256972906672),(1537,4787215711312250152694669966196900),(1538,463909248888660009),(1539,508942495712141344),(1541,68726255427661),(1542,72846562344937013135351984),(1543,619037123143232547231437594758),(1544,77380587593335930254500013),(1545,59380540940324),(1546,463924644064911433),(1547,59380540940356),(1548,77380587539285588571758798),(1549,55531578957860),(1550,626470506219228780348556173457),(1552,292768064733552672),(1553,77380587498735597255950484),(1554,33853944789819433645621292),(1555,1121518367771648213),(1557,8523364153085176357047),(1558,936859236565573641),(1559,1085493418036633764),(1560,56631627014151),(1561,990910129817288852),(1563,35737282355232),(1564,609133602644351443409858052199),(1565,68723839295520),(1566,108312969494662),(1567,4612140933121606918180),(1569,76473450488747290592059524),(1570,22542538678277),(1571,990910129816895557),(1572,76473450434700800018342033),(1573,122060220710935),(1575,118207567093831),(1576,68723839205408),(1579,118203875909655),(1581,7382483003),(1582,9298167939327208341652),(1583,8892371093253319286929),(1585,454893802491289620),(1586,33853944789827131569438764),(1588,1819489987478298665),(1589,8892375605650314944687),(1590,968389382095954055),(1591,28413077526199610064093228),(1592,50583642480708),(1593,56631627382820),(1594,77380144655278989489987729),(1595,463926292258414633),(1596,1031444175731146949),(1597,122060219670551),(1598,5192923330552536312854939442921660),(1599,8560329699926614810760),(1600,8412674679794329354372),(1602,138553499295951),(1603,9445872508951535780027),(1604,1153058410315260105),(1607,222657614962764),(1608,217709812637772),(1609,132504104681649),(1611,981902929958609095),(1612,486444291670548557),(1613,968391031363379333),(1619,463901001410486308),(1623,118211661054084),(1625,9445872508951536099516),(1630,463906499438460975),(1634,563017030878896181),(1636,1992383480595044417540),(1639,9445746389468392456351),(1640,1035950524204638342),(1642,9335178533710866424028),(1645,9445872513900143747292),(1648,130298906689604),(1650,609136020496080754009288392838),(1652,508963389319012425),(1653,454914145604149268),(1654,9335178533710396661980),(1655,30225949719762040749342724),(1656,9335178527112722612397),(1659,463922444504735782),(1661,1085497268072390820),(1664,1108003720128938134),(1668,120960709206212),(1669,1031445275242807497),(1670,9445872506202488479932),(1671,77380144848956865694474416),(1672,1085497268072390852),(1674,52232909922324),(1675,9224480049372071608498),(1676,35737819299862),(1677,4612194980714980483113),(1678,120960574963845),(1679,8389361729),(1680,8389304385),(1684,9445818456959444811977),(1685,53330676514871),(1686,53330676473909),(1687,250081419315593285390900969476),(1689,8302025743298712903840),(1696,1031441426750709908),(1698,626470506219336877185846263984),(1699,8707908163812835532964),(1701,1108003719927685270),(1704,117112082899092),(1706,549493036112338997),(1709,1108007568553951367),(1710,1080994217999245484),(1711,999917328669073543),(1712,1121518367436087431),(1713,609139043437913678975786860679),(1715,9335137996365948010660),(1720,9335137999112780685444),(1721,35737685082132),(1722,1139528917520589001),(1723,74357129229057803783684231),(1724,139105066508434),(1725,68723168157716),(1726,114905475432540),(1727,68726725025851),(1728,4295393320),(1729,138003609215111),(1730,35737819324436),(1731,1013428127148531847),(1732,122603935555615),(1733,68727060881470),(1734,563012082740944927),(1736,1031445275242733716),(1738,1031441426146295955),(1743,35738154885168),(1746,53331481927712),(1747,35737819324438),(1749,508967236401635369),(1750,490917101146767368),(1751,14647102120587555913734),(1754,8892362086054467592393),(1757,9150634525732254580777),(1759,53330676531260),(1760,8228180212511533465736),(1761,1031445275377049801),(1762,1108007568822427798),(1764,131407076245681),(1766,8892375602350102446216),(1768,9335137994716412084412),(1769,7932955736241568268438),(1771,1139534415078768836),(1773,1013430876397371487),(1774,1139548160517439581),(1776,7859249834636969386117),(1777,71637415128354257066598598),(1782,125359158239381),(1783,1837528577726980174),(1784,3320765255824324354092),(1788,77380144848951916751347888),(1790,4612235519709502054470),(1791,1842018980395655174),(1792,563003285440069692),(1795,123709689569481),(1796,9445872513898734149806),(1797,8389402677),(1798,563017029805056045),(1801,1013427028241260745),(1804,1139547611433074913),(1806,68723839320095),(1807,454917444139032612),(1809,130298906689572),(1810,53332622876703),(1812,9335097462319832539309),(1813,1031442526463664276),(1817,70126147164364328548991125),(1818,122603734704231),(1819,563012082741289047),(1820,68726859505751),(1822,8449599694789079015572),(1826,1153060607592603709),(1827,131957302001805),(1828,53332488675408),(1834,954875284611965093),(1835,9335137996365679403184),(1836,1139534415213011092),(1837,3800484190580187258921),(1839,454892702778163205),(1840,77380587593332631719485585),(1842,1153060606586691772),(1845,56628540219439),(1852,54432000286740),(1854,508962288800735305),(1855,990909030104211590),(1857,47832447107091),(1858,563017029335531597),(1859,508962287793840164),(1863,5838921759),(1864,62127776063527),(1865,62128715882575),(1866,307043285955912527111399260236),(1867,122060220211335),(1869,1040455223679312073),(1872,68010268423848631332905102),(1875,3505273228957730586668),(1878,53332622811168),(1879,9664471073),(1880,1139547611097530583),(1882,53330676514847),(1889,17531416839961858464342022),(1890,563017030409134125),(1891,508967237542551600),(1892,67077793480751),(1894,495452587550883862),(1895,56628540252207),(1896,122060220588179),(1898,77380587570810235804811452),(1899,454892702778335252),(1904,67077793480783),(1905,37783101318059662709833774),(1907,105565801316527),(1909,67074370428967),(1910,563000536660934709),(1911,68725181481013),(1912,279805279438555332391464910852),(1914,8117526773515532419205),(1915,3726656680787848798228),(1916,9076870068535266394151),(1921,563003285574426677),(1922,463904850171043881),(1923,508963389251854384),(1925,27204041026120537960800260),(1926,53332018855968),(1927,16979255381),(1928,463901001410486280),(1929,28715419661567709145317420),(1930,67102393503549038198374535),(1933,954875284611965077),(1934,563012083211083824),(1936,81917643251765),(1939,4362469407),(1941,26391030702085),(1942,51681207705638),(1943,1139534415213011140),(1944,120960709206149),(1945,1139534415213011077),(1947,463918594737496105),(1951,3800484172986658979881),(1952,179771359150084),(1953,3800484189480675614761),(1955,161082346160172),(1956,68726725238869),(1958,98966181159044),(1959,486445391383273513),(1960,4612194981816908029993),(1961,463906499438485545),(1962,563012082741026871),(1963,30829600855720029130375172),(1964,633901773564567414845756317716),(1967,495452590168531017),(1969,34156176249234388490338350),(1970,454910297112125460),(1972,68723436593188),(1973,67077122302031),(1974,563005484866117705),(1975,56630956449865),(1978,454917444138770437),(1979,463926292795170823),(1980,7382507579),(1983,62128782958640),(1984,283753167957860360),(1985,14646962515047495122948),(1987,508942496182009897),(1988,68726725271643),(1989,68726724976693),(1992,27203708975711765798461486),(1993,508942496182009901),(1994,62129789599789),(1995,900776557101637670),(1998,30829748429675369062522886),(1999,563017031214809165),(2000,222105711403052),(2002,499953990302744639),(2005,76473819383094721889534152),(2006,51131653275669),(2007,6308716599),(2009,67627347927078),(2010,62129319952422),(2012,3800452665382795665449),(2014,53332622835743),(2017,56631426015279),(2019,212944427136656478618158940164),(2020,414377899861377029),(2021,508950742452011053),(2022,436884902143926289),(2023,53332018733109),(2025,139103322218702),(2028,126451421323334),(2030,35738289045525),(2034,8389255239),(2035,68725315878991),(2037,70126184003803232857030790),(2039,68725651497020),(2040,68725584339004),(2042,77380144799411771899748512),(2045,391858250309730311),(2046,68725181440053),(2047,1040457422299799716),(2050,1112516666678870180),(2052,37782363340203724858834988),(2053,67077591801911),(2054,1819488887765319724),(2055,9335083949870810767524),(2060,16711688246),(2065,454899300049461268),(2067,1819484489450373164),(2068,29140078370836),(2069,1035923583082487951),(2070,941292458858586129),(2071,62129319927895),(2075,391853304319385607),(2076,508967237542346769),(2077,77380587629366377950486741),(2078,30225285519868054475153412),(2081,596757225156310956348273844374),(2083,46733606707253),(2088,76473745654667421163258044),(2090,16711688244),(2091,1153058410315161801),(2094,508960090515800143),(2095,8560320698774204096645),(2097,19042611007968290875162628),(2100,5192923329041194570895914067009712),(2103,36876037950913222093053996),(2104,1085498917339480236),(2106,508967235126427693),(2107,139103723774005),(2108,32988905766931),(2109,1153060608063275196),(2113,1035863652114538537),(2115,16711606324),(2117,77380144848956864553672879),(2118,83017490423861),(2121,19647295310230786880356356),(2127,864796144500637868),(2130,4169401049959085973511),(2131,130299712094256),(2134,139095066730549),(2137,222105711386670),(2139,139103053717710),(2140,16711606336),(2141,16710631478),(2143,8560320698775479427205),(2144,4169419074803425943564),(2149,222105442885678),(2151,34155881069802362142638084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b8c522858f0ed9 0x20b221ac495086a 0xe34389801b0d12 0xf7c431880d017a) (w 0x1fe43fa82110f6e 0x11ec298843314f6 0x16ec2978941109e 0x18439f843509f2)) (q (w 0x93412a401b80ca 0x6ce0d9887e84ab 0x39a16fc2df10fd 0x38c43f40e7858a) (w 0xb6616c887e81c7 0x21fa072c0e510fd 0x25b443f42db85b6 0xae615c887e886b))) (q (q (w 0x21fa15dc2bb10fd 0x6bc43f436386c6 0x6d60da887e835f 0xc720dbc1b710fd) (w 0xb140dc431d858a 0x14be51b887e8373 0x21fa298c97110fd 0x124c43f45339846)) (q (w 0x1bd664d887e8927 0x21fa394ce7f10fd 0xb14075472b936e 0x1cde1628ee681d7) (w 0x230a3a0ce2910fd 0x417c43f474f858a 0x1d7e601887e8ea7 0x427a0fec2c503f9)))) (q (q (q (w 0xb1411b4763858a 0x286050887e846f 0x21fa3b2c2c51e99 0x29fc43f476f91aa) (w 0x1f1e1628b128f4f 0x21fa0fdc2c503f5 0xb1404d455f8abe 0x1f7e1628b108137)) (q (w 0x21fa066c0cd10fd 0x95c43f40338066 0x1f9e16289ce84af 0x21fa162c2c50939) (w 0x47c43f449d9642 0xf6c4ec8e5e823f 0x2b9c5f6877a9013 0x2302405c365166e))) (q (q (w 0xc22406c6050d7a 0x1a247708f491d92 0x16f45c743098e7e 0x302c18448458b8a) (w 0x21c624887c48613 0x21fe39f878b1282 0x227e49b8fe50875 0x4041bf83850ff1)) (q (w 0x1e00387b70f9e 0xdfe070819b1351 0x12ca3e7cd150f89 0x10ea459c6db0e72) (w 0xb4245dc1f5163e 0x2fa47c848c3832e 0x3b843738f890646 0x3e7c4c7899f13f2))))) (q (q (q (q (w 0x2b9c22e48d58e7e 0x155a47bc79b166e 0x12142f345578b0e 0x12162c385570b5e) (w 0x22546ca85a31119 0x155e448800d1096 0x1a242ab8b6d0edd 0x22546ca888d1122)) (q (w 0x3a2abc00d1096 0x13fc28545af9bc2 0x157c3918d409097 0x1114227804b0e56) (w 0x29743db404b8f4e 0x3d1c0f6455f846a 0x2e4a0f6c6890d22 0xc4c6c885030fbe))) (q (q (w 0x13fc70943139a16 0x13fc4cd490d96e2 0x247e798800e9233 0x243648684ff18da) (w 0x1e8c0b7820511e9 0x17242738d290bf2 0x8164868e9b11ca 0x24d410285a31261)) (q (w 0x13fc4998729093e 0x3a6c2e48dc31252 0x18542e28f62840b 0x1c3c15989d30652) (w 0x24a449882ed0e16 0x1e8c18f449f8712 0x3bc24f8b671a52 0x3a5c20d88a90a82)))) (q (q (q (w 0x147c1e48c0f1b0e 0x309c10287150a3a 0x152c74d85c911ca 0x8164868dc309fe) (w 0x267c47a843f1269 0x12ac1c486bb0cae 0x3c6c3804d1152 0x3bd4472851f0182)) (q (w 0x133c521841301de 0x127e48684ff0a8e 0x384c24f820508b9 0x34743b2420589fe) (w 0x1172267cac9093f 0x34743b28547181e 0x152e48c84ff0e2a 0x361c2d484ff099e))) (q (q (w 0xc7a267cd870e56 0x1e8c20d8e9716ce 0x24fc694800f0b47 0x1dbc37a85a9121a) (w 0x201c40f880c8bf3 0x16f4403cc170d16 0x2f6c45748f58b8a 0x3634497492591ea)) (q (w 0x10fc4488925114e 0x195a21fc42d0a4e 0x23cc49589258d7a 0x16f44038890924f) (w 0x249445548078b8a 0x10fc4938807113a 0x1504077842d0a4e 0x10fe2d4800f0836)))))) (q (q (q (q (q (w 0x238c47388f51135 0x1dbc1e485f9087e 0x10b429386f50a3a 0x8144868dc309fe) (w 0x304088443f899e 0x10fc3ef854b1592 0x10fe48685a9099e 0x24cc088836b15bd)) (q (w 0x151c0b8845c899f 0x168c69441718836 0x2ccc44a45a3921a 0xcc46ae877d1122) (w 0x63a090c121042a 0x84c12d808d078a 0x381c69984ab0daa 0x168c090856d08ba))) (q (q (w 0x5c429e8047009a 0x1cb468e851d001e 0x370c27f84cf0e2a 0x2464102862f121a) (w 0x152c6e2408d887e 0x3042a3845d0b92 0x3648c800d0ede 0x340468d87123d)) (q (w 0x2592006c4ff0a3e 0x236440887b0712 0x4863d182a30fd5 0xcfc0b8c9f71129) (w 0x2343498b67086a 0x325c2e680ef020a 0x11742a380c10ade 0x166c2cc8b710b26)))) (q (q (q (w 0x8ac43d408d801a 0x414046887d038e 0x164c22e854701de 0x2dc4440800d0b32) (w 0x290c447800d0b32 0x342cc859308ba 0x2f9c498408d89fe 0x23a2102c9351252)) (q (w 0x84e47188e717b6 0x151c060808d0aad 0x342cc859308ba 0x111c74b8b92811b) (w 0x13fc1f38d41042b 0x85628d82148457 0x96e4978b89114d 0xcc660b86891121))) (q (q (w 0x24e41c488f51381 0x84c12d8331115e 0xf24115842d0a4e 0x1aec10284ff0a42) (w 0x3c6c3804d0956 0x8ac10a852107d2 0x173452182e70e6a 0x11747038c970a8e)) (q (w 0x164c2cd856f09fe 0x816046800d0b32 0x22a425583890ee1 0xfa40078d87009a) (w 0x24d447282150a42 0x139c046800d0b36 0x17345218547040a 0x13fc17387350826))))) (q (q (q (q (w 0xe245d088968427 0x22344408895133e 0x166c088804716ce 0x8146da808d001a) (w 0xb9c39a84130a8e 0x3a109c21309fe 0x104c27f821512de 0x341098d87042b)) (q (w 0x173410284e7011a 0x1bc402682148427 0x23400682130d76 0x104c2e6854709ce) (w 0x3600684c9040a 0x2362ca859d192d 0x81627387a31199 0x267c4a0857b0fed))) (q (q (w 0x163c4fb421393ee 0xbaa109c3570426 0x141c2d3421593ba 0x267a115ca430a8e) (w 0x8844fc425b9be2 0xcc60cb835b03e2 0x11dc3908f1b05bd 0x26bc17f814510f2)) (q (w 0x133a1e2c3650f32 0x104e38d8727057a 0x22947998d711e5d 0x3c3c44a4435801a) (w 0x11de03e8880887f 0xe1c44188951116 0xdac63c44cf86f6 0x14f627f8f2f1a96)))) (q (q (q (w 0x2a1a2a5c6d31775 0x1a2abc3f90c6e 0x13dc17782eb1736 0x71c10a456d8e22) (w 0x168e570843e842b 0x169e0e280f705dd 0x194a2fcc1971b59 0x189236ac3d1187e)) (q (w 0xf961f286a30cd6 0x145428c84691361 0xc411d81b888d3 0x1c6480286250a42) (w 0x11b434d46f18e2e 0x1fae1408f068ee3 0x2520bdc17b0bdd 0x6046df8c37118e))) (q (q (w 0x93c1298a4e812b 0x201e15a81008fef 0x85450682f10086 0x1fd454487cd038e) (w 0x6743b8489786f2 0x1dc61078f691f16 0x2ae244dc4730b49 0x17a452c35d0b0e)) (q (w 0x134c5e2405f8aea 0x131c0bf85ee89a7 0x222c75785ee82ff 0x12b427384eb0aeb) (w 0x15bc33583e7088a 0x26a445288e8914f 0x34c4da8d170e66 0x169428085611a82))))))) (q (q (q (q (q (q (w 0x10ac7ff86a5032a 0x229c2938023190a 0x34c45245618bba 0x22945d98894914b) (w 0x15862b088891c56 0x222a452c59b0de5 0x1e8c58048a98ac2 0x350401380789157)) (q (w 0x22ac2ff87e7031a 0x139c33583e719a2 0x350203cc7a310ba 0xf9c03a80270fce) (w 0x1e412388828fcf 0x117444a80d31456 0x16643f3800f1b2a 0x2294454885d12ea))) (q (q (w 0x1584453866b07ce 0x1e4006888a80f3 0x2d8c44940798ac2 0xc4227862d0dee) (w 0x38ac33583e7004e 0x91c5098892848f 0x24c0dc42479c56 0xa4617866b03b6)) (q (w 0x169444d8c2f089e 0x10645d982470aba 0x229c33583e7001a 0x1e4449409380f2) (w 0x1e743788c8880f3 0x19ac1f3842d00ae 0x1a843c886fa80af 0x110c2508057190a)))) (q (q (q (w 0x1e40028feb0856 0x19ac1f388a70126 0xf9442e85a480af 0x2a7c162872300de) (w 0x243ef809b1a82 0x15e33583e700ae 0x1c8c28190bf01cd 0xf9c02b851d0a4a)) (q (w 0x134420b40578cd6 0x1e9c007407988ba 0x1642049c3e700ae 0x14c203cc07909ba) (w 0x24a04dc7530e46 0x15c04d83e700f2 0x25d42ba40938cd6 0x164427584ad0ade))) (q (q (w 0x1e9c335809b001e 0x14041f380570a3a 0x165c22e40578126 0x26e280845c8127) (w 0x296a02ac0550229 0x2afc31641158e7e 0x1dcc845852e83b7 0xb1674788ac848f)) (q (w 0x3a20bc06d09a5 0x110e71586f501c6 0xeb2095c5b10255 0x1cfc17944a18c9a) (w 0x134e01f87ba89a3 0x1ed464784311731 0x2f4c428885518ca 0x2f5a218c7570d36))))) (q (q (q (q (w 0x1cbc64444dd8b72 0xb2c11386e68a03 0x3b0a13ec34d04fa 0xd042044045808a) (w 0x14c627688988a4b 0x298c19182290861 0x25043d2857f148a 0x40247f743238e7e)) (q (w 0x130448d44319366 0x158610e8a3a8abb 0x36022bac4b10dc9 0x141421445a5873e) (w 0x3eca23ec72d08fa 0x141635e86b91d22 0x10da326c7351871 0xeb225bc3cb096e))) (q (q (w 0x1c4418d469b9842 0x70218dc0df1582 0x1c7c29f85f711f6 0x319409987bc8de3) (w 0x29142028229133a 0x16d42bf87a50c8e 0x3de2323c73f0b5a 0x1bde6328c250922)) (q (w 0x1c8e2de85c508a9 0x1fc4383881f1181 0x3eca3a9cc5b0f16 0x11f2122cbe9048a) (w 0x152222dc00508b6 0x41e39a8507020e 0x11f6527804112c9 0x13dc01f80e11e81)))) (q (q (q (w 0x12dc28c8b870822 0x12de26083cb154e 0x36fa3b9c8311339 0x2f3485947a79f42) (w 0x217654682de8fcf 0x2266337872d1c31 0x1df2404c0e11011 0x226e39e870719c2)) (q (w 0x145c1a884f517e1 0x2a645f848a59716 0x2fc2453c4f50a1e 0x144c30887130aa2) (w 0x229416482c7114e 0x24dc21b42c7844e 0x16744e245519fca 0x3c141c483a6914b))) (q (q (w 0x1418a9055111e 0x222404b80231126 0xe8a1d3c79b0bba 0x312a147c155051e) (w 0x1c2c2fb82ed011a 0x1af44e0878b0b52 0x381c466887b0712 0x1e6c1d381551122)) (q (w 0xa8c5e58de28747 0x55400686790242 0x48657784e70f36 0x55464b808d1389) (w 0x1c7c2f9853e914f 0x17ce3bc877f0e2a 0x2c06081bb05bd 0x151c255804d0222)))))) (q (q (q (q (q (w 0x378c22e84130dda 0x229c2f986a90d4e 0x48443e8f0506ca 0xb841d184e715de) (w 0xe240c58155001a 0x1e6c1d3828f064e 0xefc732404d8bba 0x197c3bb86a71a1e)) (q (w 0xa141b241218f36 0x124a1d1c77f067e 0x3cb40ce81bd1706 0x21f402d8b4703ee) (w 0x11e444682e3088e 0x16a409083a30d5a 0x117426d859d0bee 0x13444784190456))) (q (q (w 0x634193818b0712 0x344438155051e 0x1e6c2ee82e1074e 0x2e005844c809b) (w 0x159a090c7650a81 0x1e6c3ed8ae7077a 0x125c090418d8b36 0x3ccc27f85f70a3e)) (q (w 0x224c01188890b9a 0x1343cd859b031a 0xb8439c831c8243 0x2e6c3ea89a6831b) (w 0xab430288090816 0x15e42c589b28457 0x1f640d48001133a 0x26a41a383590f6a)))) (q (q (q (w 0x8ac147c7d5050a 0x7a424182ad13c6 0x22140908887031a 0x133c147422b809a) (w 0x196c32781bd05d6 0x1d442ee888d0c12 0xa3e0f48483055a 0xf443ea88f90509)) (q (w 0x1cc420f828f05c7 0x1e6c0c6822b111e 0x25c443804d110a 0x31ec31f418d8242) (w 0x23145a381f48457 0x2894002888f038e 0xa3e026879b04ca 0x26341478f431119))) (q (q (w 0x221c4498005111e 0x1341cf8885012e 0x8da090c18d0242 0x1c7438f874918f2) (w 0xf43508dd119da 0x1344448fd3012e 0x11720c6c98b0242 0x10bc30042378242)) (q (w 0x114c11b859d0d4e 0x1e6c0c6889306ce 0x1f54443418d8242 0x1dfc19f89f1046f) (w 0xa3e3cd859d0d4e 0x336c171c2e31119 0x221422e85950e92 0x221c090804d0f36))))) (q (q (q (q (w 0x2fe422e428f851e 0x10d41de879b11b2 0x63414780231112 0xcfc4f8418d8242) (w 0x554069845d1cca 0x1e6c79784ff16a2 0xa3e01188890242 0x1e6c2cd8e6510c1)) (q (w 0xef460c83ee8747 0x13422c83a30f36 0x224a1d1c18d0242 0x253c856428f851e) (w 0x235c2d48a21110a 0x1dec14780fb077a 0x22241d1845d0e92 0x166c090804d0f36))) (q (q (w 0x55460c87da81f7 0x484026879b01f6 0x1dfc35682e281f7 0x118c442879b0b3a) (w 0xa3e02680fb110e 0x11742ca87490ef5 0x1e6c4438463051e 0x202a090c0fb0242)) (q (w 0x4840c5879b0b36 0xb8e0908152851f 0x8c01e85670589 0xd9402682e31112) (w 0xa3e443828f0242 0x39943b78933001d 0x1c7c1478f2f1e66 0x221c2cd84930e2a)))) (q (q (q (w 0xa3e09083650f36 0x1c542e68a430de1 0x29b443d42c58e3e 0x117423a85f70b52) (w 0x124c39e88f70316 0x4841b2879b0efe 0x5540908493058a 0x173422e42c58f36)) (q (w 0xb142ce879b02aa 0xbfc621877885c7 0x1dac220853e8747 0x54c1e083a30e2a) (w 0xaf4283836505be 0x2214675888c874f 0x3042a1871505fe 0xd9428383a701a6))) (q (q (w 0x13542b7828f0242 0x1674171845d1636 0x1e6c0268155058a 0xb7c0a983a28183) (w 0x3c6c184210d26 0x4841b280c101d2 0xb8c22e828f0a1a 0x1e6c0aa82c50b3a)) (q (w 0x1a840a986808183 0x107c1e087030e02 0x3040058541145e 0xb8c22e84d51636) (w 0x48482a804d05c2 0xb142ce879b02aa 0x30658d845c8017 0x1e6c0aa800b0316)))))))) (q (q (q (q (q (q (q (w 0x2232005c2c50b3a 0x10f425980e987a2 0x22144488869169e 0xa3c026887d144a) (w 0x1174132812120aa 0xb142ce81550016 0x2e09081530f36 0x1f9402381271d41)) (q (w 0x1fe2026c0af00f6 0x2c04b407b8abe 0x25a005c28f0a1a 0x11c444940af8046) (w 0x2242090c889015e 0x17dc85685a9109e 0x1e4c035867712c6 0x2224449859b085a))) (q (q (w 0x1ae12080970242 0x21843bd8e651f55 0xf404b41218b36 0xf6216806b1112) (w 0x293a035c4011605 0x3a9a093c3871dd6 0x2ccc7cf8f7906f6 0x1cfc53c86bd1b16)) (q (w 0xcc496888c82a7 0x9064418153111e 0x946128827b08b9 0x62412884d11109) (w 0x1cac118886909da 0x53409f848310fa 0x3e8444588271d4e 0x15ec2c7836f06e6)))) (q (q (q (w 0x27dc4fc832f0b0e 0x18bc44882b906ae 0x22347628003110e 0x2d6443d873f0066) (w 0xd5c112413f9106 0x4fe39f8883027e 0x222c83781891bb5 0x1cfc27585870af6)) (q (w 0x30ec51442518ade 0x21a439f817d0af6 0x27e4112869504a2 0x2d6443d835702e2) (w 0x15c44686051372 0x223c44a873f1106 0x94637b906e82e3 0x200c21d81ef0511))) (q (q (w 0x1bdc6f78bf71682 0x1004110906f0b7e 0x20ac5fb886e83df 0x1b142df848e84cb) (w 0x3b147d0428f926e 0x5f40f782650756 0x161c14788270942 0x27dc4fc82250f0a)) (q (w 0x221420083cf06ae 0x1cfc441850d02e2 0x225409f888f1122 0x2bc44a82410846) (w 0x42cc3d340af8a4e 0x7741cd8dd2827f 0x2fcc442410f821e 0x1df4448871f1c7a))))) (q (q (q (q (w 0x17a20b8cb550c66 0x16e40ba81710ade 0x221a0b8c07d1116 0x1f444585b91c4a) (w 0xe4c0b8839510f6 0x2ed4357839510f6 0xe5c6a5888882e3 0xc2c01888930eca)) (q (w 0x167c28d845d0c56 0x1c5438e871f0e92 0x3ac35787790efe 0x14fc0d687648063) (w 0x2b7485b8c971a96 0x13fc6ba83e71b86 0x2fcc44488850e6a 0x1e6444988910046))) (q (q (w 0x5c407580310f2a 0xe5443d8bb506c2 0x1f4445839316aa 0x9e0138ad48063) (w 0x1cf43838e230ef1 0xd844c3819d0f1a 0x222c2dc839f05c2 0xc41dc888d00fa)) (q (w 0x21ec1c9836f16aa 0x2b244444031872a 0xbec4a085a90b86 0xe5443d836f05f2) (w 0x2212075c031112a 0xd820b8c8870aba 0x3ac44380310102 0x3ae36a88468063)))) (q (q (q (w 0x220a0abc65f02ad 0x6b639f803114be 0x84c1448aa3015d 0x200c0b9817d1f5a) (w 0x11b46f78c650bc2 0x10e41d689f90756 0xe8436281ad0a9a 0xdbc4a0899f0d8e)) (q (w 0x6b639f80311106 0xdbc0d683691105 0xa7444641ad8062 0x1b0c0ac888f0066) (w 0x25044cf84910d7a 0xc4441836f035a 0x7762eb8ac8835b 0x21f20f7cab30eb9))) (q (q (w 0x4c2694241829a 0x40e2009c43d086e 0xa764488869168e 0xc62162c37902b1) (w 0xb8e1bc900b0e12 0xbe61c3874d2019 0xbee005807d11bd 0x21f218cce8514cd)) (q (w 0xb744d841af835e 0x16045a942dd8292 0xe562c088fc8727 0x28ca1cbc2bb0679) (w 0x37c21cdcbe517c6 0x7bc4f843a38b7e 0xe9e1ae88c883df 0x1e62cb8ded00f1)))))) (q (q (q (q (q (w 0x2652012c0251025 0x124454443b98fde 0xf062678328877f 0x2f621f7c4650989) (w 0x23c815440b8d1e 0x10860b9887a8827 0x2222217c1811115 0x104c0b540af815e)) (q (w 0x2a2209c10d1ba6 0x59411983350fca 0x173c0488547009a 0x10cc518404d89ae) (w 0x58427a84f70962 0x65416f80d31eca 0xf4452e81f103ea 0x15a444888850502))) (q (q (w 0x3f4c44385cf1892 0x77c019852f111a 0x374c29c8413037a 0x53443e816f0572) (w 0x13bc2e7810d0e6a 0xe7c8438893015e 0x2a60be8869085e 0x16742ca804d08b9)) (q (w 0xf047bf89b2809b 0xf2c38484f51296 0x4e41a185190a2a 0x22141408f871fba) (w 0x13462485691122 0xdbc42083990436 0x21f40b787510152 0x173c0868181029a)))) (q (q (q (w 0x13bc443817d10d2 0x224c217839f015e 0x348444a404da10e 0x2bc2778887009a) (w 0x421c1cf842f1126 0x1e5c452404d8842 0xe3c23e899c8153 0x5363438b80815f)) (q (w 0x357a0b0c67910f9 0x115c5bb41df8baa 0xe6602b8ad68467 0x3512209c0571245) (w 0x1b1c1464439801a 0x31606380c4851b 0xb52063c2490489 0x1cfc11242458d86))) (q (q (w 0x91e3ba8246844b 0x7ea124c407051d 0x88459f41fb801a 0xb56781843e851f) (w 0x21f2203c67710f9 0xa8443e42998532 0xa8e151887c8543 0x21f221ec67b10f9)) (q (w 0x196c43e44478cda 0x114e339887c889b 0x21f222cc66110f9 0xc3443e44638cce) (w 0xa46148887c861b 0x21f203bc07710f9 0x75c43e406f80de 0x6c60d8887c83af))))) (q (q (q (q (w 0x21f203ac07510f9 0x82c43e446588e2 0x7960f481e48417 0x6ea0f3c1e903cd) (w 0x7a40dc41bb83d2 0xa9e0f482a68373 0x1a1218fc1e9063d 0x7a433f447183d2)) (q (w 0x123e0f4867c88eb 0xc72190c1e90641 0x7a4133431d83d2 0x99e36d84b283d3) (w 0x12461ad85f913f1 0x6e2250c1af0c51 0x8ee31486250476 0x822255c6c717e9))) (q (q (w 0x111c25044b386ba 0xee01d800689a3 0x194c70082c919d5 0x3fea269c3d10afe) (w 0x135e16588770e22 0x146e34a858f1489 0x26ca29cc26f0fc5 0x16d42ef853f8d72)) (q (w 0x223a2aec73f0b06 0xa4410c455f800a 0xfb431642918532 0x1afc2ba42998d46) (w 0x27dc2bd8ee28aeb 0x6c50b457f9656 0x22141ef85a10002 0x1fd43f488831102)))) (q (q (q (w 0x2d64599847b0676 0x170c5eb89670e7e 0xdc444a459590f6 0x1656001859506e3) (w 0xf7c0008065142d 0xd742bf43df8fd2 0x1c1c5db85408aff 0x27043c580ef0b52)) (q (w 0x17a635e838912ca 0x12622f9c34d1f25 0x1824369849b0236 0x10643988bbb0cb2) (w 0x12661a78eee8237 0x14e4f880d300a5 0x2ad22fccce51a01 0x6c622686090362))) (q (q (w 0x11e20d80471a01 0x115c6a887df0851 0x35842d48b328853 0x196e1f88ad48c9f) (w 0x7cc11480670515 0x67452a8f3f1e9e 0x1440b54661838e 0x313c5ca46678a82)) (q (w 0x16a4796466d9382 0x101a339c1c7153a 0x320233bceb103d2 0x19a427f80090fbe) (w 0x13fc2fc46799d62 0x9e01580268bf3 0x9bc78e824f14c1 0x8400f89a88057))))))) (q (q (q (q (q (q (w 0x10261a48408849f 0x1a3c7b4898908a9 0x205c1f0467b9dc6 0x19ec4158001206e) (w 0x29ba33dc6890d1e 0x433a33eca71089a 0x1b1c4cf467f90c6 0x3f0c245468186f6)) (q (w 0x2bf43c58979131e 0x185a245c73f0c0a 0xda30bc6970346 0xa4c32a80ff023e) (w 0x1da430489af028a 0x1a1639883650d42 0x1522220c4970881 0x17414544979bf2))) (q (q (w 0x35411a8a6103e6 0x1fbc1ac8347132a 0x2a8452a819d1dae 0x16043d94693855a) (w 0x1032351c19d01be 0x33bc40f863d08a2 0x20f43d7870d171a 0x1ecc0cd8a690a32)) (q (w 0x37c0c28359068e 0x26bc0a2829288a3 0x2eba356c6a120d2 0x1ab2357c19d12fe) (w 0x125a356cb6f0caa 0x75c31a44978882 0xd943bc463588b2 0x1afe0e38a4c8d73)))) (q (q (q (w 0x18946b38e571ca9 0x336c199871d0522 0xa4622386a1135e 0x1c02199c5cd16e9) (w 0xa9e36c8c11054e 0x23b4005807d11b9 0x8542ab86be8da7 0x32cc6b345578712)) (q (w 0x111c0d782470dab 0x216401a81b8848f 0x223c03588848373 0x1384355870080d7) (w 0x225456c88868d57 0x1bc6523845c8ddb 0x62c46988d70181 0x2c6c46c86f08eeb))) (q (q (w 0x235c2e8845c8de3 0x17ec2c98e068eef 0x275444745938bfe 0x1ddc25285da8efb) (w 0x2fe42ff8b4914ea 0x1dfe10f8fca8bb7 0x53e2f3814f0bdd 0x39e23c2c3cb1849)) (q (w 0x15d667485750eae 0x101407b81cd1299 0x11de23b88948eaf 0x1e6e12789ab170d) (w 0x21723edc4f71aa9 0x18b431383c90e4a 0x76a3f2c6870fc7 0x1f920edca9b0792))))) (q (q (q (q (w 0x40c18047e5867e 0x1e6c2608ef08fd3 0x73e1e881ce8fdf 0x160404384870111) (w 0xf244a4448797aa 0x107c22e48038d0e 0x202e20290a49013 0x1cc0368ed1001d)) (q (w 0x1ce0b989fa80db 0x213212fc25f03cd 0xffc21d48139062 0x8b21ffc4b100c2) (w 0x37fc28787f5105e 0x1ec2409c9f11026 0x1d543fa882d0fb6 0x9523aac8130692))) (q (q (w 0x6fc3fb826f070a 0x287c3fa4255855a 0x1fca1c2c83f0f62 0xe143aa8c63033a) (w 0x18641bf85a704aa 0x1840f94255855a 0xa046284385846a 0x220444a8883009a)) (q (w 0x1d5615d8a1a8b4f 0xa0c5bc88b3138d 0x1f6e7958fc88507 0x1fce15a84f70e25) (w 0x97a409c2ad0771 0x8040fa404f809e 0xad405a82ee8403 0x1d6c2c48c2484bf)))) (q (q (q (w 0xab430c42b58eba 0x1d74114875885df 0x211c28882d08ebb 0x14461a8819d1332) (w 0x205e13a83550765 0x8f226bc19d09ad 0x34c23c89f1067e 0x14762cf8d510a3a)) (q (w 0x42ca426c10b1aed 0x31947c5484f9cd6 0x31e46194859841e 0x22546ba888490bb) (w 0x6040ba889c90c3 0x11cc3b2851e90c7 0x1564225844500ea 0x11ce1f184ff0832))) (q (q (w 0x3192437cc8f1445 0x221a43bca451c1a 0x103c0c2487d8b02 0x103e06f8ceb0f66) (w 0x16d439f84d310ed 0x420748778b5a 0x1f8478685df0ee6 0x16d43de88271922)) (q (w 0x22144438aa50b5a 0x136626c845c881f 0x177e1c387f70f1d 0x37c404f83cb170d) (w 0xe1c7ca86e90ffa 0x208c208409f8702 0x134c17c86470796 0x21ea269cbd310ee)))))) (q (q (q (q (q (w 0x1e1c04f4647821a 0x179c0a785ad015e 0x225204fcbd30982 0xdbc26983c70f32) (w 0x5bc2f185b9015e 0x1eba0a7c89117a6 0xe3c3e58519049e 0x20fc156847d0aa6)) (q (w 0x178e2f98f9c89a7 0x2cd44ab80bb0fdd 0x1041bc87470682 0x1061568d19141e) (w 0x2ee2078181130d 0x2ea3a3c181081d 0xc4209ec40f027a 0x2bc28c84f506b2))) (q (q (w 0x2f4c06f8a69050a 0x2be43188eb028e 0x53a188c3cb1361 0x27c424482a1067e) (w 0x22143ea8eaf013e 0x103c293813d015e 0x27e44387470176 0xe2435d8ef91e59)) (q (w 0x14fa057c5b91786 0x1c2427a83470796 0x29a40c2851917a6 0x130406f85812052) (w 0xf2c25589b28177 0x39e438484f5068e 0x29a45e981850a32 0x24c42c080df2052)))) (q (q (q (w 0x72431d40bb8176 0x114435e813d8e1a 0xe54483890514d2 0x27c293860d0176) (w 0x202c06f83928177 0xa863518928829f 0x53e7a1814f1255 0xa840a786a31205)) (q (w 0x2d7a05dc09f0176 0xd1c29f414f968a 0x61438484f5096e 0x37c8148a6917a6) (w 0x149c04f84c10b02 0x221444880bb0c5e 0x1b141fe8b0c8177 0x15544d942a19ed6))) (q (q (w 0x7240f9439395fa 0xcfc43c440f80c2 0x26ca25bc3c9032a 0xf2c1a3806108d6) (w 0x14640c2899d0e12 0x16b406f902914d2 0x1e2412980b688d7 0x614384894b068e)) (q (w 0x37c8148a69158e 0x16047e78bd308d6 0x12dc4754253813e 0x1ecc0c289031216) (w 0x1a8c56c8fcf0a32 0x2ec12983950e9e 0x11f484940bb813e 0x32e08983790196))))) (q (q (q (q (w 0x40a453483110a31 0x16045638bd301be 0x94e04f80bb0a4e 0x118443c86e5120d) (w 0x323c0ca83c908d2 0x134c19f85b50f0e 0x26a428c890311d6 0xa142448ac72196)) (q (w 0x44c3519029208e 0x94c1ca874f00b2 0x27c29380bb055a 0x1b0c1378ec680b3) (w 0x20641f0848c8177 0x2dec42a819b18ca 0x3e2c1a487711ed2 0x160c39f820f055e))) (q (q (w 0xc3444942538ae6 0xe562038eb08623 0x31622e860b0189 0x17e46a58d751b86) (w 0x13fc3b287df01ce 0x13fc4dd8d1d07c3 0x14396887d08d7 0x189a246c56f1126)) (q (w 0x161c44a44b7889a 0x2ccc448448d891a 0x15562ea869e8a7f 0x11ae396800508d5) (w 0x221a305c6691d61 0x4234336446b88d6 0x12b46d5469f86f2 0xdf46c547478bee)))) (q (q (q (w 0x3123a7c89110f6 0x17e46a58dc307c6 0x34743ef876501ce 0x1427f8d091376) (w 0xf8e44380c58e5a 0x86436c82970d55 0x335439b82a70e96 0x117435384e10152)) (q (w 0xd9c3c98005075e 0x1540878e08854f 0x381c38f872710be 0x4342fb85430a82) (w 0x1e4c39680050b9e 0xa9c448405586ce 0xea2087c56f073e 0x1084087887b069e))) (q (q (w 0x15bc1cf81e900aa 0x1562c6888b112a 0x2244087c69f1101 0x22541ca830d111e) (w 0xf8c2c68055000a 0x1d8a02ac48d0ade 0xccc22e42a7873a 0xd9e3cb865d02aa)) (q (w 0x147a02ac0551125 0x181c443439d893e 0x29521d4c56f018a 0x221a1d7cf4f1c8a) (w 0xd6c46143e39392 0xea61d48892891b 0x270a24fc1b1001d 0x173442544e18e62))))))))) (q (q (q (q (q (q (q (q (w 0xff42e345c98b92 0x1f4005888087fb 0x181e2c688868b8f 0x15bc2e38895018a) (w 0x18b2062c3a91126 0xfac2278029214e 0xea425686e88753 0x314441444f8cde)) (q (w 0x3a4450a405580aa 0x1522062c387049a 0xd6c3fa424d820a 0xf2c63245c78692) (w 0x145428c875909ea 0x1c9c0278dd28c5b 0x1172027c05116fa 0xd9a028c54706d6))) (q (q (w 0x10e22a3c59b0b92 0x1e5c0aa8e57192e 0x1aae04689448873 0x40f2322c4190c89) (w 0xb3c0938359068e 0x1c9e15680df050a 0x352c4f390b70a15 0x13c0b5450b89fe)) (q (w 0x35406d8fc6809f 0xd3c0c24737855a 0x3c43d840df81be 0x13042f740f181ee) (w 0x222c442889101ef 0x9a47634763885e 0xa141b7833f078e 0x5bc85d86bd1e0a)))) (q (q (q (w 0x220c3ca8005111e 0x3de44380f70ec6 0x7d2027c10d009d 0x43a142c1c3018e) (w 0x224429d88830622 0x43e4498005111e 0x142c29dc0ef13a9 0xc2c44088d110f6)) (q (w 0x1d8e002888f0e5a 0x220443d86470a15 0x1d8c4418f5302f6 0x5ee002888f0e5a) (w 0x1cec3ca87eb1105 0x223c396817b08ea 0x5ee44884c1000a 0x1cb4327853b0bf1))) (q (q (w 0x362a285c005111e 0xc2c441853f10ea 0x2f64348850b1102 0x1304002888f0816) (w 0x5ee0bd88951122 0x3da205c42908b9 0x2040bd88910bba 0x154087817b110e)) (q (w 0x220207bc8851126 0x1724509417b9eaa 0x1722214cf330b36 0x28b223fc5cd08fe) (w 0x222c23f8c270b36 0x7ec5f388948a17 0x222c22d850b111a 0x224c07b80551122))))) (q (q (q (q (w 0x173c29d866683f7 0xdbc1c4887b064e 0x222c18588811e0a 0x21ea285c005111e) (w 0x1af42d485cf173e 0x14ee4498005111e 0x17fc29fc16f1745 0x70608685410382)) (q (w 0xdf4166870b0f15 0x1f541a781c110f6 0x1e4c29d87470b3a 0x220435e888b08b6) (w 0x3dc28588831ea6 0x224c002888f021e 0xd4477641c19122 0x142c44181c1112a))) (q (q (w 0x3dc02a81fb110e 0x361207bc893021e 0x1e540f441c1846e 0x3bc56441fb8e76) (w 0x116e43689d50b52 0x1af40fd8ba11301 0x1cb4002888f112a 0x3dc21688911126)) (q (w 0x116a0fdc10f05c2 0x116e002888f0e5a 0x224c22d8ffd110d 0x7ee0fd810f1122) (w 0xc2e471830b11e5 0x113c09284e913d5 0x42ea092c66f07d6 0x420a0fdc89303f6)))) (q (q (q (w 0x38d432643eb800a 0x1e2c1b7844f8d7a 0x1c1c341445b8d7a 0xa041d8836f0d7a) (w 0x21ec323842f08b6 0x22042ee855f1172 0x224c087889107d6 0x361c657445b83f6)) (q (w 0x22542eb874f1326 0x1af41cf8899024a 0x3bda092c005111e 0x70c0e487f51062) (w 0x223414a844914c2 0x22040068887024a 0x154140888f1116 0x43c0fd83eb000a))) (q (q (w 0x224422d889301ee 0x1df4240845c81ef 0x22541d780250b3e 0x1e7c3968005111a) (w 0x263444984ff01ee 0xd241468660804b 0x157c012888d14aa 0x224c33486db04c6)) (q (w 0x221a012c98d01ee 0x157c446810f9e86 0x1b6c131898d004a 0x9607b88930cd2) (w 0x26401290191125 0x96441889301ee 0x102a04cc39507ed 0x191c68089e71a96)))))) (q (q (q (q (q (w 0x7a444a86b310f6 0x1cb400284ff1d62 0x23144458669073e 0x49406f8886824b) (w 0x166c23540df8132 0x191c2fc41258a1a 0x1433b867903f2 0x941cf80f70e5a)) (q (w 0x352c4ef41fb9126 0x21ec32380d313ce 0x3d4c359888105a2 0x1cb40fd889506a2) (w 0x2640ce8005111e 0x3dc01280df111a 0x7ee44984ff00aa 0x7ec445812507ed))) (q (q (w 0x49602a8893004a 0x43a0fdc2371545 0x223c442888d024a 0x1402a80df0132) (w 0x9601280f71126 0x2a4402a83f71105 0x1b6c012842d04c6 0x24d2012c89301ee)) (q (w 0x182425b405581fa 0x192a06fc6870133 0x3de3048a71089a 0x1e8c27380570bb5) (w 0x4964fa898e821f 0x17b214aca712085 0x19f20c1c1830986 0x5f4555439587f2)))) (q (q (q (w 0xb2c4de82ce82fb 0xfae6968880875f 0x138a1fbc0251111 0x102e39d87150e32) (w 0x42b44368d2d1319 0xfdc44085b1112a 0x2e9c29c44499122 0x11ae85c889288b7)) (q (w 0x11ac448830f0619 0x60485c430f9126 0xc3e4498449061e 0x2242224caab1101) (w 0xfdc449855f1c6e 0x2632187c88b061e 0x22244428401160a 0x2204449855f004a))) (q (q (w 0x1af414d8d8a87ef 0x224423583f68537 0x22041bc8b9487ef 0x224c2af84010abe) (w 0xb0a235c0251112 0x2392161c55f1eaa 0xb0c0bd800501fa 0x221423583f681fb)) (q (w 0x306429f8ae682f7 0x166c39d84750c82 0x10fc3c98887061a 0x22241a78005112a) (w 0xb0e449872f004a 0x12342c78ea71665 0xdcc1bd89091572 0x157c1a78d8b1746))))) (q (q (q (q (w 0xc4444980251112 0xfdc187817b0586 0x1a1c421417b9122 0x3ec1de88db1a1a) (w 0xc2a07dc79303d2 0x180407d82e11762 0x19bc21e85451c0e 0x166c30f840b01a6)) (q (w 0x2224787842d0da6 0x224c44a8793004a 0x1c6428440fb861e 0x9421e8e190e2a) (w 0x22540f488930f26 0x5ec07d839f061e 0x381c29f86008587 0x1e4c82b859b0a8a))) (q (q (w 0xc3c449872f061a 0x222478782c3110e 0x3ec1a78895004a 0x3bd407340fb82f6) (w 0x1f7c6eb8cd10a06 0x294c70383c90bee 0x19bc21e892b0a8a 0x24442cd861f0816)) (q (w 0x3c3c3c980fb1262 0x1401288951112 0x39e187889302f6 0x223407dc39920ad) (w 0x1d4444187a11ea2 0x3ff444042c38abe 0x224c4c682c3110e 0x224c0bd90b91122)))) (q (q (q (w 0x224a161c0e7061e 0x224416180e701fa 0x2b1400740fd8622 0x16441d484a30826) (w 0x17c42fa84c90b32 0x1d3c1898e07088a 0x19bc4ba83e701f6 0x223435e82810ea2)) (q (w 0x224c0bd855f1a36 0x3f407382c3061e 0x3f624c888681f7 0x224416180e701f6) (w 0x2b7420b845c81cf 0x1d4037800e81f7 0xab451089e880eb 0x336c38e8d6682f7))) (q (q (w 0x1ddc58b845c8587 0x289a185ca4711ae 0xc341f5430f8e22 0x157a186c98d1126) (w 0x22242d888931f72 0xc3444990bb004a 0x1bf415f82968623 0x6f407786bb0602)) (q (w 0xdbc67b85351ebe 0x19a4350834f1b7e 0x16c40c188690802 0x223c50588810e5e) (w 0x1e440128889000a 0x33220c1c0e71126 0x30c438884fb1542 0x10042d88a270a6a))))))) (q (q (q (q (q (q (w 0x223c01288891416 0x60c4468893000a 0x16c44a74183828e 0xc5a14bc0251112) (w 0x33da15fccc90336 0x289c27d82bf0392 0x22242008a0b0b62 0x22541878297004a)) (q (w 0x1444784010306 0x2224188830d1126 0x21ea0c1c147004a 0xc440c181c983f2) (w 0xa5e13188828307 0x15c44642bf8db6 0x1cbc0f44301910a 0x98c442889515e2))) (q (q (w 0x60c44980e70db6 0x1402a430d861a 0x27cc44440559126 0x224c07382bf004a) (w 0xf20c1c183061a 0x5bc55588951432 0x22044b3887b0616 0x220c39d87150e5e)) (q (w 0x1e744448407062a 0x224c012888b01ce 0xc363ce903a857f 0x48419f81d91119) (w 0x39c3ce859b061a 0x222c44a8893085a 0xc2c0c588828243 0x94444855f02f6)))) (q (q (q (w 0x5ee07388930f3a 0x1d440bd8f5300a9 0x19a4104888c80ab 0xd44440872f0e76) (w 0x39c3ce90191106 0xafc09080551126 0x2d4202ac1831116 0x7ba090c34f1e42)) (q (w 0x48444a83510e7e 0x101c441873b0e32 0x1b6c131888b0f3a 0x7a2090c89301ce) (w 0x224c07386db04c6 0xb8402a81830242 0x221428088808243 0x222c3ce80550242))) (q (q (w 0x221c07388930306 0x9601288890b46 0x10aa02ac35103fd 0x147a073c4450b22) (w 0x11343048643216e 0x13fc447888d112a 0xab416680d31112 0x223406f89f88243)) (q (w 0x65409080df911e 0x37c1b841219476 0x28ec0ca850d0242 0xec5584121804a) (w 0x2a5401f87ef0e6e 0x200201dc0d5170e 0x5fc5328287191e 0x2d7c375856f0d86))))) (q (q (q (q (w 0xf241e686130a46 0x34c00e8bf30076 0x222427f81a30982 0x222c0908bdd06e2) (w 0xab451d82cd1122 0x104200ec50d004a 0x1b0c36085c706e2 0x1a1c1e4881d16be)) (q (w 0x189c31487d90fba 0x13043bf81950352 0x2234304844d004a 0x4cc2f7403b911e) (w 0xec4d4803f8276 0x22443cd84c10a1a 0x3694437403b9116 0x29948608c8e8243))) (q (q (w 0x4de0908139026e 0x31615687f70189 0x209a09bc1372195 0x1fe42c185731dc2) (w 0x1cfc1a48be70d12 0xec062813682f7 0x74448888b0982 0xc02c8888803b)) (q (w 0x9400e888b110e 0x11f47ce401d885a 0x31423e85e28077 0x13041bc8041141e) (w 0x7600e88911116 0x1063fb8e6b1d8d 0x6a20c1c21f20e9 0x1e6c15682cf026e)))) (q (q (q (w 0x22d401f87f50fba 0x1ec445084c11f2a 0x3e5441a88a10fea 0x13043cd86bd0082) (w 0x7600e88911116 0xfe36085b50f11 0x1042020c73301ed 0x2b42da882308ce)) (q (w 0x76600e8986815b 0x25cc2f785b10159 0x7640c084c11446 0x482056c88b1122) (w 0x261c7bc87f90302 0x2b435e85051f2a 0x74448888b0982 0x30cc0618d78803b))) (q (q (w 0x2d5410c83c919e2 0x9bc7c08328815b 0x9439c831c8187 0x16602c88868243) (w 0x1ec486580d320f1 0x1946488c8f1866 0x10ec3df83c900c2 0x4845be83f9152a)) (q (w 0x16a42dc856f10f6 0x2ec2608a230bde 0x2224216805909fe 0x21320ecc895215a) (w 0x3c41d241e98baa 0x13744af8b990b56 0x2b20ffc5b90712 0x23c19c8a95216e)))))) (q (q (q (q (q (w 0x5ac0b383f9083e 0x182427f87310a92 0x219c0ca900e811f 0x174c2ea8a6508ba) (w 0x5bc304808f0b52 0x67409b82d0811f 0x220c018808f111a 0x224405d80f91d5e)) (q (w 0x2254086842d00b2 0x311a056c01d1116 0x223420f8847216e 0xc42d4808f0a92) (w 0x4d4757888314ca 0x1cc4448813301f2 0x434216805909fe 0x222c44a80ad01a6))) (q (q (w 0x2fcc43d408f803a 0x764090808f015b 0x222c44a90ad1112 0x382c4478891003a) (w 0x7ac433408f9116 0x16a47da8a650bda 0x18bc2608187009e 0x10b403888891d8e)) (q (w 0x1af414e81210062 0x222c04787eb1106 0x22440568891003a 0x4c412401d9116) (w 0x248450f40138822 0xbec47740318812 0x23e22d89b280e3 0x2f5c1c1814b0659)))) (q (q (q (w 0x2b639f8349055e 0x12c425c815d1381 0x3e628284cf0782 0x48654986d705a1) (w 0xff209bc6d31229 0xde48058b950e8a 0x11431d414b8d7a 0x1c448e40458c72)) (q (w 0x1af40c1812080e3 0x5760a385948243 0x267a0b3c4e1001d 0x76605b8941077e) (w 0x2bf44d9893d133d 0x9247b783cf0996 0x22520f5c4090802 0x35ec104c4770016))) (q (q (w 0x98e2b5801d043f 0x7be1ae84ff03dd 0x98c15fc73f046e 0x7410488890ad6) (w 0x28ec0ca80de859f 0x37e00e820906ba 0x306c1278ea70cfd 0xd2416485c70c36)) (q (w 0x37c5ee868917ce 0x1cfc19d8263024e 0x2244167801d0412 0x12e459340df8ad6) (w 0x301c2ef8f7f0e8a 0x3165e683c1018a 0x2cd44f881290759 0x11f40628f9d0682))))) (q (q (q (q (w 0x28341bc8d190be6 0x1b4422e40c5855a 0x3dc2b28a4b00fe 0x29c43988609089a) (w 0x13bc5b4887a80ff 0xaac0ca807e81ef 0x22541a782cd05a2 0x1fe44780df1106)) (q (w 0x221c03f82391119 0x7406f888301ee 0x31444080f7046e 0x37c441801d0bba) (w 0x15203fc8891122 0x113427788870faa 0xdf4440888d10f6 0xd440ac82c517ba))) (q (q (w 0x223c00e888900fe 0x15644880df1106 0x223434783950775 0x8941b98a791102) (w 0x1cfc1628bdd13f2 0xd44448888f02b2 0x220c02a90ad112a 0x2da40a5405581be)) (q (w 0x9f43fc89c11076 0x17741568cbd06f2 0x7410488831ef2 0x1fe02a88910d7a) (w 0x1cd479985d70a79 0x1c3c1e08044818b 0x4846b986bd0e16 0x8244418f790bba)))) (q (q (q (w 0x221c3ea88910d7a 0x223403f8881018a 0x154444801d112a 0x31c03980f880ff) (w 0x2cb4302869f008a 0x8244418f7900fe 0x222435e801d0bba 0x7ba039c0551122)) (q (w 0x15d44f8407f8e7e 0x1fc44388310f9e 0x228441a83890fea 0x742ee82ad13c6) (w 0x1cfc19d8b331f3e 0x224444486bd1b16 0x21ec27786ec80ff 0xcec03f8881108a))) (q (q (w 0x2ccc39f8d8b1f3e 0x1af400e80730ea2 0x1ce02a88911112 0x100414d8153130d) (w 0x154448800306e2 0x147a02ac073004a 0x290c264821f01a6 0x14741fa407389fe)) (q (w 0x375c799853d0c3a 0xde468c889501de 0xab40398883058a 0x1ce447873109fe) (w 0x9439c832100a9 0x37c2063c01d0412 0x254c2a984f507fe 0x1f3441687f30e26)))))))) (q (q (q (q (q (q (w 0x27c44d484090b8e 0x44c156873f0676 0xdfc12a81cf116e 0x7cc164843081bf) (w 0x1edc11a806107fe 0x3641c782f90702 0x22dc12a837f01be 0x740898073110e)) (q (w 0x31c39f833b085a 0x1ce44880551112 0x13242e48d1d03b9 0x13fc0688a43111a) (w 0x220437687311122 0x2224063875100e6 0x1ce4478055003a 0x3d406fc2070af9))) (q (q (w 0x1a3c0cd876709f6 0x1cfc15689f91476 0x220424a835d16fe 0x42b444a80551122) (w 0x3a9c06440f580e6 0xcec00d86ef0186 0x13ec06f40c98e7e 0xf2481b825d04ee)) (q (w 0x1a3c44686090c56 0x2dfc0ca819b0d0e 0x10247b48f8b143e 0x1cfc0648349055e) (w 0x223c02a8891092a 0xe7c03990ad112a 0x15fa064c0f505c2 0x281c24a837b06e6)))) (q (q (q (w 0x15444880c91106 0x57403990ad112a 0x940398891085a 0x326001837080e7) (w 0x21a443d8189009d 0xcec7cf85a9108a 0x1af46c58b330506 0x1fc44081ad0e7e)) (q (w 0x2244216801d1112 0x94039862f00aa 0x2d433d401d818e 0x362c46a8ae3127a) (w 0x12547b781eb0d7a 0x7420080250006 0x1544488073018e 0x165c26c8e60803b))) (q (q (w 0x61c63a89970722 0x75c591404f8f32 0x13940278b55076a 0x15622c82a30f32) (w 0x3ccc3e382a703f9 0x1e5c06284350b36 0x13bc27f801d085a 0x1fe119845c80e7)) (q (w 0x2d63cb82930521 0x27e2063ca711551 0x1b2206fc35b0d2e 0x76207ac85b1922) (w 0x111c36a41139ed2 0x49e2cd83668243 0x576363838b133d 0x2eb464784af104d))))) (q (q (q (q (w 0x15443d41899b4a 0x1fe40c48eaf02ea 0x66e44a8883003a 0x165c0de82f508b9) (w 0xe1c31982eb0b3e 0xd1c0cd41cf8486 0xab422c8895039e 0x220c2d0888113e2)) (q (w 0x16844408d7b003a 0x66e44788891106 0x22040cd821f1115 0x2020cdc8830b42) (w 0x221c04f888b031a 0x1684440842d0336 0x20600e88891106 0x6364f882231351))) (q (q (w 0x66e0ca87691129 0x1684440818d0101 0x6040c440819106 0x1c2c5f487f8831b) (w 0x6046b989fb031a 0x2e2c722861483b3 0x22347b283d10e1a 0x3f4c0398887016a)) (q (w 0xbd4398842d0f2e 0x1ce00e845914e2 0xe7c03981d91115 0x191c6e940738a4a) (w 0xb341be80b58556 0x941a88159035a 0x764039889483b3 0x223c6c2888114e2)))) (q (q (q (w 0x2232039c8890102 0x408c16884cb0336 0x204039834d003a 0x165c3194073911e) (w 0x1a8431a8081806e 0x1cc422c80ff0c12 0x15475781888337 0xe2401d82ea80ab)) (q (w 0x743fc805510f6 0x1fb201dc2ad111e 0x11f443d81d100aa 0xec1c084dd05d6) (w 0x8244458059039e 0xab422c842d112a 0x7444785a11102 0xec15f80728077))) (q (q (w 0x222444185a11102 0x1e640cd86ac8077 0x66e1ac8a3a80ab 0x225402a888d0346) (w 0x742d088810e9a 0x222444788830076 0xd3c0c687a68077 0x39640e7c88b00ab)) (q (w 0xec03980d31112 0x13f20e8c073046e 0x18444c7850f0172 0xaac4aa82cb0d76) (w 0x21ec5388c250c42 0xdcc440846d0422 0x8944fb836f06fa 0xd440ac82c5198a)))))) (q (q (q (q (q (w 0x1b6c0e888950e7e 0x1cc00e888f08b2 0x367a039c03b1112 0xa5205cc34d0ac2) (w 0x2da422c887b0c8e 0x1cc10d80b91102 0xec444888f003a 0x263c29484368077)) (q (w 0x1aec25686110c26 0x26437e8705111a 0x28ec4fc81950d0e 0x74447845913ee) (w 0xab401d90ad112a 0x121444587a306ba 0x7415190ad112a 0x1ce4c388830076))) (q (q (w 0x74639f8ea705e5 0x22340848103093d 0x74410d80df052a 0x11b443d8003110e) (w 0x2d64112888106e6 0xb140ac89f713f2 0x7444784590db6 0x1cc856889506a2)) (q (w 0x59201dc0250076 0xbb42ea809101de 0x165c1b7845d066a 0x2cc4cb83c70b3e) (w 0x6243db816f1d5e 0xab400e87992196 0x5d40c44073867e 0x1cc43d84dd0ff2)))) (q (q (q (w 0x223430281a51736 0x27c40ca833f0242 0x22543cc82a31352 0x10b44458059003a) (w 0x220c104803b13c6 0x254c4ca4073855a 0x1bf435d88351142 0x111c35080d501b6)) (q (w 0xab401d801d111a 0x36c831873681bf 0x2f3c1c9410381aa 0x293c5cc86c50c6e) (w 0x13741c48bc30b72 0x37c3028b9b0206 0xa8c15689e300e6 0x222c00e88950f32))) (q (q (w 0x222444182090076 0x1d5c3db4073930e 0x1dd443d80db01aa 0x215a06fc01d0f46) (w 0x20d461883cf0d8a 0x384418824b080a 0x1fec06f888701b2 0x7436d87f90fea)) (q (w 0x4bc59a40df9d9e 0x35ec06f8a1f0692 0x220c4448e0b1116 0x1ce4c3803b00e6) (w 0x187428e40df9a5a 0x13fc1bc8547137e 0x40c06f888a8207 0x369c077801d085a))))) (q (q (q (w 0x221a06fc0731112 0x1cc15680df1582 0x166c79983e081bf 0x18bc0e781039cb2) (w 0x42639a88950076 0x74402831b01d1 0x27c445879701d3 0x2204084809f910e)) (q (w 0x74216889501be 0x30ea06fc0731112 0x15cc63789b30bc2 0x222a084c73f1ed6) (w 0x305416340f781ee 0x1bdc30283d11c3e 0x3dc4438ff120de 0x11b417b88810212))) (w 0x1cfc1a889f7198a 0x1b6c03980df0d02 0x1ce444803b003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,2040039),(3,212944729368084356829397696516),(5,139103321989175),(6,123709488275657),(8,1080917241245392937),(9,252565762871169663307878670354),(11,11953868503918762827785),(12,10773348923201055662093),(13,37783101218971123716530185),(14,16106725429),(17,139102516093015),(18,983093),(19,118211795296389),(21,4612194980714175127593),(24,959374481158529077),(25,127008962437172),(27,71335183677961896652873934),(29,56079992397864),(30,1139536065151549513),(31,67077793390671),(32,1071983720276615208),(34,272377942098461814094416937000),(35,9076766475296462413959),(36,8560302679977648242821),(37,70126147105815334437290036),(38,100609676443681),(39,5132046386948364940015487828615313),(40,9076811512392449597590),(41,64379912089459718198059061),(42,436889300391862316),(43,132506520821961),(44,968390481539768373),(47,3579087227949844643884),(49,139104865656919),(53,8486403054310846292009),(54,8191322753160126275721),(55,110510113611816),(56,1013427572224737344),(57,387349703685406760),(58,110510717607976),(59,110510650499112),(60,5132046386948918418909888769073287),(61,1480759518735630159382039777918980),(62,139103321989303),(63,8892371100950639321294),(64,42041724011790269223018924200020156590),(65,418870503500283925),(66,9334921796638550655048),(67,53332622876737),(68,34155475169369098644021280),(70,9335065932723656401095),(71,2515298595528151884133139717914665),(73,1139532216055480524),(74,29319771890910581945237545),(75,16980295892),(76,1062976521021718568),(77,117112150016204),(79,5132046381810393295084788954603560),(80,4685749185468232741331510697033750),(81,441397847418920998),(82,1783460090746355756),(83,7637744768020833730696),(84,1139543211977056444),(85,9298289548613520146631),(86,562982392571371551),(87,74357498236005660722913311),(88,486444291267928137),(90,7932955736240762019870),(91,19345137664825822487609374),(92,35737819324461),(93,508960089106145321),(96,77380144799409572540940448),(97,549501280100622344),(98,9335083949321189236919),(99,8560329682326978748456),(100,8322490455),(101,2398324456701556834308),(102,9335083949869669654580),(103,122407465861130195111559172),(104,7858875987482875699241),(113,117107988783156),(114,117107988668468),(115,70126184003807081819349188),(116,9445872423179158822965),(117,309515538334565630801816657956),(118,1071984270166769830),(120,1787959290716413956),(121,563012080190865449),(122,119688157651861513295216716),(123,7933059319027494035509),(124,307043285697640093481462784030),(125,76472417322445533625852039),(126,116556621684789),(127,1085494519158989007),(129,76473634924661184183050293),(131,999917328065290387),(132,309516143240287372276832518188),(135,5111763977345156036496301869244576),(137,20771459316574032321027953587843792926),(138,15905824833),(141,8855477612803018793106),(142,8080642276071874658451),(143,5132058767558347808823805551616052),(144,77380587593330981109792808),(145,508942496181854240),(146,309518863507853457226652549166),(147,9335137992517187461333),(149,8389402711),(152,648580473110831136),(155,1013426472713093184),(158,495452589429956615),(159,1819507580134080556),(160,192968183365676),(161,74357461270451130555687062),(162,9335137994714801250492),(164,68725986992159),(165,58156016982919947896027276365378543646),(166,77380144722825282889556030),(167,626464157734965962655899828297),(168,77380587633869974691758132),(169,563012082741207105),(170,1153060607929049303),(171,8892402627247810994377),(173,1139543211641413805),(174,68726389334047),(175,27203708975713965023019052),(176,132506789158952),(179,69823657405502941157277828),(182,1040449725516734599),(184,7822320275905384816734),(187,292768063391260689),(188,76473450488745095125958811),(189,309519165702428367590812663852),(190,68723839262737),(191,62128917282833),(193,62129789444141),(194,414377898989232148),(196,222657614782496),(198,222657614782529),(200,1004420928229703839),(201,14363033721),(205,30240126902308),(208,103914653884478),(211,10773132750418941878293),(214,105015642398841),(215,125905154768936),(216,1040457422299242536),(217,95118829854772),(218,125905692565556),(219,125905155432500),(220,42540427889220429376047691204699529257),(221,1026915284114505769),(224,116552595071029),(228,86867928686645),(232,170159794863445433416895061316957062414380),(234,292763115857379348),(235,127005338427432),(237,70126146885093315647807548),(239,118211392823431),(240,4169419077551936315397),(242,819750800901324841),(243,1035923583015108649),(244,9076766473647597805703),(245,4612149937022662254612),(246,309519165997400627436425879556),(252,53330676457503),(253,954818650702258217),(255,34155733401256585957990404),(256,26391030841349),(257,68725986828343),(258,8892344071655152689311),(259,6107619350),(260,15101075580),(261,8560081975006121230376),(265,37782732324629193467346974),(266,463909248687333417),(267,103910358917182),(274,68723839303727),(277,8191322703126977626135),(278,563003834994483255),(279,8523364151434700537988),(280,68723839148049),(282,17531453724441157293981700),(283,14227513365),(285,70126147164355527891656745),(286,9335178530960543686844),(287,8892375595753301155976),(288,12281348136),(290,4612194986215491715130),(291,5192923329040936266926642786893864),(292,68726389661775),(294,74357129229057803179778195),(295,37936842579973),(296,20272998835497638142692696884855029804),(297,2535578528345141326569956111196201),(299,4888650045273899197649841059971124),(300,495452587550908438),(301,37782990552020230328475692),(302,37782363308677425270931460),(303,30239120072723),(306,18611220419660878860834362446597111824),(307,9150616447001911697425),(310,1783457341564592145),(312,2271852729299684337516471925555249),(317,8302021238599640678559),(322,56628003282952),(325,33852284393686771224117264),(326,56631627276335),(327,269901155030468521481835331633),(331,136896714440768),(332,8892375604549931081892),(334,1080943082788888617),(335,42540407629094653273488819960527028425),(336,56631359037513),(337,132504104607784),(340,508963386433019926),(346,2535603291679657116643798167175212),(347,8388993063),(348,12282388532),(349,12550823988),(350,12013690932),(353,77380587593332633129156772),(361,70126147083293487807922309),(362,53332153114677),(363,495452588222111785),(364,12684795956),(365,11074183220),(366,2535541388632547240735489061740588),(367,846774597487591476),(369,495442692818870327),(371,9076811512392852299977),(375,562980193548214313),(379,68723839262773),(382,408554368845263309126966394926),(383,9445872513900143747260),(384,132505446154312),(385,1013416031312281672),(386,2287643987311497232388),(387,8302030245799030014100),(388,563012082606972981),(390,9335174030110769291477),(393,70126147159865127840849973),(396,20771662165439751099645084773223088172),(398,136351656091689),(399,136352328237097),(400,136352327180329),(401,37783064384042968009056329),(402,33539064520726),(403,106113677393950),(404,67077793103919),(405,1783478785061494816),(407,4612190477665109000252),(408,562979093499682854),(409,9445818456959310553295),(411,391853303446970375),(413,563017031214342189),(432,12953509940),(433,139100906020916),(434,139101174472756),(435,9335137992517187502295),(436,563011532918104126),(437,1108009218089869462),(438,37783027504060120504393772),(440,68177841807444),(442,1819489987276906528),(443,35737819283487),(450,1480759518735482562907052374548484),(456,106115691282591),(459,9224227824150619832372),(461,309519165370332922820027269124),(462,990909030103965749),(464,563017027993190445),(465,28715309021635663869960236),(467,68726725287989),(471,238718271128633350),(476,2029380566378843766790),(480,558513431587323951),(482,76473450452709699157786676),(487,68724644716614),(492,574474001885821943890972172341),(495,8052369180830694199088212418568223),(497,138552692973661),(498,1085493419445952713),(503,37480722248666069948809260),(509,563017027187785773),(513,981899631423725713),(516,68723436593172),(519,463910896545333255),(520,98531217821736868141146180),(522,166076406500958993480489496562583478845484),(526,8560329705973458854023),(528,10603733025),(529,14228070487),(531,563012080190808105),(532,76473745600622026812989589),(535,15032918049),(538,9335137992516717682876),(540,76473450466227646342176944),(543,8322211925),(544,9445818463005751959728),(545,8449577176790337634356),(547,132506789388328),(548,100063947268128),(550,128108608659496),(551,64986773391280478941487207),(552,17115838926879333119116646660031455238),(553,128108474212392),(554,224306412503116),(561,128108608430120),(562,16710533160),(564,2211010453760302005698900166688788),(568,9150666052578913615913),(569,574474001627558523517201195048),(573,8389378095),(575,8449622218285310992597),(579,34155733477834273908514848),(580,436900846606147637),(581,37782732347149391365619756),(583,9150666052579048063017),(584,562979093499682824),(585,9445872513898734166068),(586,62128246087753),(587,42540285934638239735802494555430191254),(590,1085494519158644788),(592,8560320698773867495464),(595,8560302678328783478967),(597,67077122310191),(601,959335446885081129),(605,8523355139278918459429),(610,37480722248663321169739820),(612,123709890928846),(613,68723033874452),(614,68723839262768),(616,8892362092100639424552),(617,27808467073957205939494942),(619,250090185171618751255503347753),(622,6510043167),(624,8523395679382683246727),(631,1013428127954034847),(633,37782510954695309593600053),(648,4612140928723359014953),(653,8389435469),(663,139100905914420),(664,77380144799411771899371665),(665,77380587498735596114968628),(667,77380587570808036982833302),(672,122060220711062),(675,9335137994716412043477),(677,8855477612803018834121),(679,9335174023513430990996),(680,68724778934340),(681,84023517582450822507380754),(682,8449613206687674048671),(683,8191322699275465728031),(684,1040449725718405270),(686,309519165554845425396550680620),(687,2039910),(691,9335174023513430991036),(692,8302025743298309906577),(694,2089330851418863430236513585381380),(696,53332421550112),(702,302088200883787143912926838834),(713,9445746397715535306912),(720,12953509928),(722,12952436776),(723,9298023766404100423721),(725,62128917176382),(727,64382974645346053278277766),(729,391843407506776071),(731,436892599463444511),(736,562985691106353184),(740,8449622218285445210325),(747,118209782145156),(754,37782437136186119910039598),(756,7932608915081540313119),(757,563012083210969143),(771,14228103261),(773,1139547611097506007),(779,563005485335617581),(780,562979093835259945),(784,7932955736241568268447),(785,999917328065093779),(790,20771662165439751357913012605045538836),(792,9335137994716411928752),(793,1139543211641413806),(794,9076883578784056729640),(802,8560329705424642711685),(803,118209782145054),(804,6510092319),(808,55531042119757),(809,454914145604149284),(811,60477502054422),(813,1031442526463230085),(814,1139543211977195725),(817,76473450461726245939486926),(818,563017029201076269),(822,968356390840885310),(824,15053106167432971141196),(825,7932563858195015458857),(830,1040457421293019176),(832,68726389481519),(834,633901773564576426994089599028),(841,4132525571261367492649),(845,35738289020960),(849,454916894383054889),(850,1085494519158907081),(853,5132024102819174781986969403130057),(855,77380586962747860722294825),(856,633901471333153050184327495877),(860,9445872513899807907892),(863,495452588020785193),(881,562985691710398512),(886,16913170485),(887,4612235519709502054408),(888,9445818456958974992544),(889,1139533865389334624),(890,968391031362986036),(913,224306748031007),(915,36875927229897140192215044),(916,990909030103826484),(917,117107988676660),(923,25994192765706785817534470),(928,9335097462319832473652),(929,140212619958855378489330408779871489957894),(934,68723168157741),(937,272377941655830038214613516332),(938,9076816018191838306356),(942,68727664771117),(943,4787215711312250152694669764755508),(944,463926289976598566),(948,1139543212379906212),(950,37783101232484672585809966),(951,120960574447668),(954,77380144799407923139190943),(955,77379554494589265062920351),(962,2271899776763833066040989986439212),(978,563017030140862524),(980,8892371100951109099721),(981,213856219611140),(982,53332018872340),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,77380587498711402630520873),(989,224851335888900),(992,12952453172),(993,3350793),(994,29017724957496355706208286),(996,3186967),(998,3252503),(999,237713202704231689755954495508),(1000,1153060608666992819),(1001,3350807),(1002,5704687637),(1003,51682885427219),(1005,3394583755666279964677),(1006,3252517),(1009,584377824689692690899568074804),(1010,574473395282612384192801513524),(1011,1819489987679674417),(1012,74355948493304303359090835),(1013,4169428084751191253033),(1016,216057927548972),(1017,549493036313665555),(1018,217707194990636),(1020,222105241501740),(1021,224854020571180),(1025,1067461421971505237),(1027,84023517550923424750297094),(1028,1040451375120089287),(1029,4169428084751191056391),(1030,98531623726679228825583688),(1032,83017289097269),(1033,247727119315271686),(1035,562985690569449504),(1040,3252551),(1041,3318087),(1043,222657145061452),(1044,14647120165776485146642),(1045,217709342736460),(1046,218259904036963),(1047,224307217989731),(1049,14647178705423942434820),(1051,1783487578738401321),(1052,222108194734179),(1054,50583239294995),(1056,105015642783903),(1058,427883750270271519),(1059,454900949786730537),(1060,959377234770149510),(1062,74357129229057803783757959),(1063,14905433118057158860849),(1065,4295409716),(1068,309518863434048459936100737077),(1070,69219120722232883017269396),(1072,968391031631347784),(1074,15905824860),(1077,9445746392767196111008),(1078,508963389050380329),(1080,33551233697059560227438622),(1081,1040457422434017446),(1086,14227873885),(1087,37782474043190564507598878),(1099,152464945163502311546685179008287045394462),(1101,9335043396577402855492),(1103,68724778934280),(1104,7382458423),(1105,309513120482948917892873568300),(1112,72845455396146612939251857),(1115,563012081533165641),(1117,4990062091780815136696132941717512),(1118,100059920695328),(1119,454889953395261445),(1123,35737148137504),(1125,68726725288027),(1127,8560329695528098078856),(1130,68727060938860),(1136,68727060570167),(1144,35738288988177),(1152,7932969247040450379935),(1159,8388878357),(1161,74357793388417197140459718),(1174,8389533797),(1181,35738154885151),(1182,56629546967087),(1184,8389378110),(1185,68725785419807),(1186,70126110248358183530209478),(1187,495446542250442814),(1189,6308913214),(1192,68725986746399),(1198,67624126308374),(1199,51680737746966),(1200,463909248217456662),(1202,34088551882774),(1210,1031448024424554697),(1211,76171182117838041390915780),(1213,16643711061),(1218,12281446440),(1219,4295409704),(1223,8389509214),(1224,463926290647785513),(1227,633901773564526867605167014047),(1228,4612140932571314167849),(1230,3394583758416736583686),(1231,8389509182),(1232,999917328266420359),(1233,67076518060087),(1236,30240126828564),(1239,9445872508951536042172),(1240,212951379493263056944465543198),(1241,3320765255823988736044),(1244,68726255534125),(1245,120960709206164),(1248,62129319952446),(1250,9445872508950931939516),(1253,68725987008559),(1254,609138438938101369166222458921),(1256,76473450493253093336817872),(1258,463901001746030614),(1265,56628540227631),(1266,8560329690577946525758),(1271,35738154885152),(1272,32989040254996),(1273,68725987008577),(1274,33854018585810625662386222),(1275,8389361724),(1276,8389492796),(1277,35737685065760),(1278,8389402689),(1279,16912228417),(1282,16710549556),(1285,3800466176181140906025),(1286,35737819299878),(1287,35737819324454),(1288,35737349390367),(1294,68727664812085),(1295,68725651234869),(1297,508960090515644448),(1298,109960826789897),(1299,53332153090118),(1306,76171182117838041390874820),(1309,32989040255012),(1310,30226466255621554296102916),(1312,454914145604223049),(1313,1040455223410835663),(1314,8389492828),(1316,463909248888594464),(1319,34088551882790),(1321,463926291520200745),(1322,454896551404675113),(1324,486444291267928132),(1326,328789163828887559),(1328,454892702644117542),(1330,508960090515800137),(1332,53332018872373),(1336,127005875298344),(1338,633901471333153050184327495884),(1341,563012081197359145),(1342,463926290647719977),(1345,68725986893841),(1346,454910296508121096),(1348,33854018585804027250196524),(1349,68727664648261),(1351,309519165997576291463540981806),(1352,1139547611097391305),(1354,508960089106333764),(1358,8191322699276136931369),(1360,55528894382085),(1362,53332622876704),(1366,563003285440143392),(1371,563017031214735452),(1374,9224480046622218576019),(1377,37783433377460240830177313),(1379,6510313503),(1380,1108007568553975958),(1381,9076816017641746686098),(1382,53332152950825),(1383,8302025743298779676831),(1385,8560226109437798293637),(1388,8389304373),(1389,563005484597682249),(1390,139102919499972),(1394,9335020892328396513439),(1396,67077793439838),(1397,360328106927792145),(1400,1139547611433148617),(1402,1108003719121903763),(1403,118210789040275),(1406,4095641104608263618604),(1407,508963389050462263),(1409,495452588557656105),(1411,68725315657759),(1412,1067408643198722116),(1413,62129655570480),(1415,1040453574142976132),(1418,7933045821429597528223),(1420,9445746393866908729503),(1428,609133602644441497256705409062),(1429,8389492789),(1430,62129320009773),(1433,68727060881502),(1434,32989308706842),(1436,77380144857962415681773744),(1437,60480052568102),(1440,56631627399206),(1445,8892371098750474584199),(1446,6494006103054195196039),(1448,1139534415078768788),(1450,139101174472878),(1453,34155622797368732877774892),(1456,68725315715103),(1458,35738154696735),(1460,4362510367),(1461,508966136889843753),(1463,1139543212245393585),(1465,508942496181780497),(1471,4612194980714644938793),(1472,77380144848943668265959486),(1475,508960089106317320),(1480,91812442480676),(1483,508963389520142377),(1484,6510305342),(1485,463924641380319239),(1488,495452590638030889),(1489,508942496047636512),(1493,53332421550148),(1494,6510305312),(1496,77380587498685011130130452),(1501,1071983720276877513),(1505,60479649538079),(1508,62129320009798),(1510,3691388975),(1512,807167736395659413863899660294),(1513,53332488609865),(1521,8389361723),(1522,68727060791341),(1524,8187682863),(1527,8389140511),(1528,37480832969667857997201452),(1529,62128917127199),(1533,3959873574),(1534,1040453574143418569),(1536,9445818460256972906672),(1538,463909248888660009),(1541,68726255427661),(1542,72846562344937013135351984),(1545,59380540940324),(1547,59380540940356),(1549,55531578957860),(1550,626470506219228780348556173457),(1554,33853944789819433645621292),(1557,8523364153085176357047),(1558,936859236565573641),(1561,990910129817288852),(1563,35737282355232),(1565,68723839295520),(1566,108312969494662),(1570,22542538678277),(1572,76473450434700800018342033),(1579,118203875909655),(1582,9298167939327208341652),(1583,8892371093253319286929),(1585,454893802491289620),(1586,33853944789827131569438764),(1588,1819489987478298665),(1589,8892375605650314944687),(1590,968389382095954055),(1592,50583642480708),(1593,56631627382820),(1594,77380144655278989489987729),(1595,463926292258414633),(1596,1031444175731146949),(1598,5192923330552536312854939442921660),(1599,8560329699926614810760),(1602,138553499295951),(1603,9445872508951535780027),(1604,1153058410315260105),(1607,222657614962764),(1608,217709812637772),(1609,132504104681649),(1611,981902929958609095),(1612,486444291670548557),(1619,463901001410486308),(1634,563017030878896181),(1639,9445746389468392456351),(1645,9445872513900143747292),(1661,1085497268072390820),(1668,120960709206212),(1672,1085497268072390852),(1678,120960574963845),(1679,8389361729),(1684,9445818456959444811977),(1685,53330676514871),(1687,250081419315593285390900969476),(1699,8707908163812835532964),(1701,1108003719927685270),(1709,1108007568553951367),(1713,609139043437913678975786860679),(1715,9335137996365948010660),(1722,1139528917520589001),(1726,114905475432540),(1727,68726725025851),(1728,4295393320),(1732,122603935555615),(1733,68727060881470),(1746,53331481927712),(1749,508967236401635369),(1751,14647102120587555913734),(1757,9150634525732254580777),(1759,53330676531260),(1760,8228180212511533465736),(1761,1031445275377049801),(1764,131407076245681),(1766,8892375602350102446216),(1768,9335137994716412084412),(1774,1139548160517439581),(1777,71637415128354257066598598),(1784,3320765255824324354092),(1790,4612235519709502054470),(1795,123709689569481),(1797,8389402677),(1798,563017029805056045),(1801,1013427028241260745),(1806,68723839320095),(1807,454917444139032612),(1810,53332622876703),(1813,1031442526463664276),(1817,70126147164364328548991125),(1819,563012082741289047),(1820,68726859505751),(1827,131957302001805),(1828,53332488675408),(1836,1139534415213011092),(1837,3800484190580187258921),(1845,56628540219439),(1854,508962288800735305),(1857,47832447107091),(1859,508962287793840164),(1863,5838921759),(1865,62128715882575),(1866,307043285955912527111399260236),(1869,1040455223679312073),(1875,3505273228957730586668),(1878,53332622811168),(1879,9664471073),(1880,1139547611097530583),(1882,53330676514847),(1890,563017030409134125),(1894,495452587550883862),(1898,77380587570810235804811452),(1904,67077793480783),(1905,37783101318059662709833774),(1922,463904850171043881),(1925,27204041026120537960800260),(1928,463901001410486280),(1929,28715419661567709145317420),(1930,67102393503549038198374535),(1936,81917643251765),(1939,4362469407),(1942,51681207705638),(1943,1139534415213011140),(1945,1139534415213011077),(1947,463918594737496105),(1953,3800484189480675614761),(1961,463906499438485545),(1963,30829600855720029130375172),(1964,633901773564567414845756317716),(1970,454910297112125460),(1972,68723436593188),(1973,67077122302031),(1974,563005484866117705),(1975,56630956449865),(1978,454917444138770437),(1979,463926292795170823),(1980,7382507579),(1985,14646962515047495122948),(1987,508942496182009897),(1988,68726725271643),(1994,62129789599789),(1995,900776557101637670),(1999,563017031214809165),(2000,222105711403052),(2002,499953990302744639),(2006,51131653275669),(2007,6308716599),(2009,67627347927078),(2014,53332622835743),(2017,56631426015279),(2022,436884902143926289),(2023,53332018733109),(2025,139103322218702),(2028,126451421323334),(2034,8389255239),(2035,68725315878991),(2040,68725584339004),(2042,77380144799411771899748512),(2046,68725181440053),(2047,1040457422299799716),(2052,37782363340203724858834988),(2053,67077591801911),(2067,1819484489450373164),(2068,29140078370836),(2070,941292458858586129),(2071,62129319927895),(2088,76473745654667421163258044),(2090,16711688244),(2094,508960090515800143),(2104,1085498917339480236),(2107,139103723774005),(2109,1153060608063275196),(2115,16711606324),(2137,222105711386670),(2139,139103053717710),(2149,222105442885678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf45aa86cf0125 0x1a8409082990586 0x6540d1888d088e 0x37e00e87990546) (w 0x37c4c3819b00e5 0x2254104888b00b2 0x220c0398889085a 0x486302861681bf)) (q (w 0x37c097c74d130d 0x20cc31e40df80e6 0x18847b581bd1056 0xb2c155870b0e1e) (w 0x2eb406a80db043a 0x6040ea89fb1b4a 0x21ec10d8841069a 0x18bc081888b0c92))) (q (q (w 0x1cc05c88810e6a 0x27c44480df0076 0x37c444801d085a 0x132c1108082813f) (w 0x27c44a89f713f2 0x1ce03980df069a 0xf3c124836d04b5 0xdc44c38f6f0802)) (q (w 0x9401d80730006 0x940018371025e 0x3e847d6408380e6 0x3dbc4fb81eb104e) (w 0xd442008249079e 0xec039800306e2 0x289a04fc083004a 0x7aa05cc73f0cca)))) (q (q (q (w 0x20c04f85c1121e 0xec039800306e2 0x1da4446403b804a 0x7451d8a55032a) (w 0x31ac04040738076 0x3fc30486550d42 0x21ec20f8b148103 0x167c2cb8ac708ba)) (q (w 0xf240698c330ade 0x22340ce884705a2 0x7403988810102 0x10b401d805909fe) (w 0x26bc1f6809280e7 0x20607f86a11a22 0xec00e86db0d25 0x117458a887a8107))) (q (q (w 0x15bc2cf8597158e 0x624865409389fe 0x2ec431981330486 0x2024049409f8f32) (w 0x223404f859f0b2e 0x164039833f0102 0x743cc842d0076 0x20444680831102)) (q (w 0x222c02c8073067e 0x10b444182090f32 0xc82040c895003a 0xec39c8083873e) (w 0x3fc331409f804a 0x34447e981b881bf 0x182432a87690d42 0x3962097c79701fe))))) (q (q (q (q (w 0x1abc443859b0f72 0x743cb812f111a 0x27c04041598076 0x2fa415b8a608103) (w 0x382c04041658e7e 0x17245644189911e 0x1bb427f84c9073a 0x1d44398888d01fe)) (q (w 0x222c00e888f0102 0x12cc01d41898312 0x221c1e880ea8337 0xec0c4819d0336) (w 0xc72040c88f0102 0x9401d873905c2 0x137402f8ac681d7 0x2c54319887b0486))) (q (q (w 0x1e6427f84410126 0x336c3a4885c80bf 0x34c63c8f588127 0x42dc66d80930e92) (w 0x2dbc075888100be 0x16400e87990d42 0x222404082a1085a 0x12ac15883ae80bf)) (q (w 0x2fc442887450f56 0x304c1e683d50d3a 0x6745298605081e 0x222c150805f111a) (w 0xec00e86db0412 0x17e44a88890102 0x1e5c08180e9110d 0x18bc00e80551116)))) (q (q (q (w 0x2047a988810e6a 0x225402f88830076 0x94c50f40559112 0x24e705805480bf) (w 0xabc1c181170659 0x5744fb846d184a 0x1bc4193835d1656 0x24c44587a30336)) (q (w 0x1cfc040801d0db6 0x1bb4441888900aa 0x942049c0550ea2 0x3dc4438f431fe2) (w 0x27dc440846d0212 0xd4434082f7198a 0xec00e86db0126 0x222402a873f0102))) (q (q (w 0x220c1ac807280ab 0x22240ac888b013e 0x2ca2039c89500aa 0x24043c681bd0b52) (w 0x220c43d8647071a 0xcaa040c8810e6a 0x203c04085b902ea 0x1c2c38787b70f62)) (q (w 0xebc06d80d50556 0x83410790291026 0x13fc02a8197081e 0x2224216803b00b2) (w 0x223c44182091116 0x6f405a405980e6 0x7c4165836f06fa 0x9d41a688810756)))))) (q (q (q (q (q (w 0x1540cb88891ea6 0x1cc44780590076 0x74c362898e80b3 0x1fb443d872304ba) (w 0x1edc3dd86210d32 0x6f4706875b035a 0x19444082ab0562 0xcc439f835b00c2)) (q (w 0x16424882ef0c32 0xec4448055041a 0x65467d4055804a 0x2cac409888d0d0e) (w 0x7436d83370d26 0xec02a800306e2 0xf242a84059804a 0x11b42bd8d1118ca))) (q (q (w 0xd7459589f70d0e 0xc1b8888d0db6 0x1ce00e802500aa 0x1cc0ce81650225) (w 0xc1b8888f00b2 0x1b6c01d8055004a 0xf7c3fa4059803a 0x170c583838b0706)) (q (w 0xc1b8805916c2 0x166012803b00aa 0xac403080651ead 0x83424882ef0662) (w 0xdc439f805907f6 0x9401d80550006 0xdcc23681d080b3 0xcbc4fc89f7044a)))) (q (q (q (w 0x1ce4041805880e7 0x1fe202cc0250076 0x9400189cb00be 0x19c14289b280bf) (w 0x2061e7826510b2 0x2040ce8f690915 0x9241e7882700be 0x100401280031ede)) (q (w 0x2e4033826480bf 0xf3c02f81210922 0x940018f6f0492 0xc1b880590802) (w 0x7436d803b00aa 0x1c448b401d804a 0x1a2c64c86e48077 0x1ffc263828680ab))) (q (q (w 0x13143f886e50dce 0x1dc2748c7e80b3 0x11cc22e405f88c6 0x19e5fe85d50ba6) (w 0x2792038caf70235 0x283c1ec81bd0b52 0x2af4007408186f2 0x24e42086208107)) (q (w 0x5aa04fc4df0805 0x2eec2a584a90baa 0xc0118136816b 0x103201dc6f30076) (w 0x3ecc3c440b98d8a 0x1dda074c6c70386 0x19a075c59310d6 0x157452240f788c6))))) (q (q (q (q (w 0x267c4a08b99048a 0x4262298d468207 0x3aa089c5830ce1 0x12458740eb8316) (w 0x2a2c34a8c168093 0xcec4228ae8822f 0x1cfc35e8d8b1f3e 0x1c620c80708243)) (q (w 0xcec5bf802b02f5 0x2b4c11d402b8e7e 0x4de7ff86090cb2 0x5662df8e931fcd) (w 0x57630c870b0675 0x6744cc8c1b09ad 0x3f600680fc82cb 0x7444282051106))) (q (q (w 0x3430389f682d7 0x5ee1ae801d110a 0x22240bd8e0b1115 0x3f4c253888082f7) (w 0x173c11b836713e2 0x62600e8885001a 0x220c43d837d0755 0x220c134834f0312)) (q (w 0x22140b082090872 0x22f20c4c895003a 0x62e00e888515ca 0x221c11b85810309) (w 0x21ec217818b030b 0x62444a888b1d6a 0x62e444889102f6 0x1ec439b81a30149)))) (q (q (q (w 0x3545cd8a3b13c6 0x223c30289f101b6 0x584444830100ce 0x51c156801d110a) (w 0x22440c4888b030a 0x62c44180851102 0x74444817b112a 0x42dc1ce40a5804a)) (q (w 0x7444285591802 0x1374697419789fe 0x3540e581cd1476 0x223c4f88f2d01b6) (w 0x38944438301032e 0x21ec1c485b9003a 0x2143cc8881014a 0x940c588830546))) (q (q (w 0x6244458895003a 0x296444889102f6 0x6f459d80b91681 0x1ec405980750416) (w 0x1fc43fa8195103e 0x2e6c55089e3075e 0x2224033888f0c0a 0xa8c00e888502c2)) (q (w 0x29a2033c2ad111a 0x17bc25a84bf1362 0x3abc03388870b02 0x5840a38c1d10d2) (w 0xd641a381891116 0xcfc4428891028a 0xd3c44180851102 0x22240bd8895014a))))))) (q (q (q (q (q (q (w 0x1fd2033c025003a 0x72c4b28aa101e2 0x221c0cb888f1e5a 0x21ec2dc83891c4a) (w 0x220444682ad00ce 0xa8c0428799028a 0xd1c1a783591106 0x2254012801d110a)) (q (w 0x22440bd81891116 0x19e052833f1112 0x29600e80fd1109 0x2b3c2b4816f0261) (w 0x1cd4028859d09b6 0x220c00e8885021a 0x220456c88950412 0x34443823713e2))) (q (q (w 0x3a028c01d110a 0x325c2ea81df0c46 0x14842cb90b707d2 0x3c8405cc4ff1376) (w 0x22544308ae51102 0x14444581851c16 0x19c444801d110a 0x7407b888480a3)) (q (w 0x3dac85b889a81ab 0x15440683dd0906 0x1af42868aa10c0a 0x93c343846e81b7) (w 0x6408484bd0b0a 0x36c44680590352 0x1fc43ec8815103e 0x223c35e89e30f6a)))) (q (q (q (w 0xab44d4819501aa 0x2b9405c888101a6 0x222400e888510c2 0x824445889500ce) (w 0x1e1c02a40199106 0x134c24487271362 0x8401f85a11102 0x1eb428c87090e1a)) (q (w 0x221c11b85810f66 0x220c104888b0032 0xd741a3834f06b2 0x51c0338051067e) (w 0x2947fe89868033 0x2214444800d110e 0x2da44414021803a 0x6443d80210412))) (q (q (w 0x222c0fc89848043 0x14600c887b0042 0x21ec44083891021 0x15642f4888e80ab) (w 0x221c028888100aa 0x19c00e88851c4a 0x21ec010888b0b72 0x12200cc8890032)) (q (w 0x173c2318e9b0832 0x2eec35d8bc28043 0x14616087e88093 0x1d46e68b4b1091) (w 0x6b4028405982c2 0x1172028c73314e2 0x9ec03b88cf047e 0x11240be816f10d2))))) (q (q (q (q (w 0x14444084e702c2 0x2214293819300b2 0x6483b8895003a 0xc9c0874051804a) (w 0x164028888280b3 0x64c83b8161028e 0x222c00c8527004a 0xeb2028c01d110a)) (q (w 0x220c1be83510842 0x21ec58388810606 0x1b6c00e888b00a2 0x287400c9077112a) (w 0x6483b88950e7e 0x102409a8c3a80a3 0x331434a857b0916 0xc0c441835113ee))) (q (q (w 0x1cfc3028617003a 0x19e012800306e2 0x2c1c02c82f71105 0x8c36d80671102) (w 0x64c180800306e2 0x7444285271116 0x22140b08019004a 0x146028888f003a)) (q (w 0x942868e0b06e1 0xc44380510032 0x20a028c0250032 0x6c44ba841d0156) (w 0x118c30480410cfa 0xd444c340418e66 0x104446868913f2 0xb8429381930046)))) (q (q (q (w 0x9400c800306e2 0x7444280511122 0x180c7e180448083 0x114c1f386250062) (w 0x23543438689111a 0x362c39f86bd0676 0x221429381931122 0xb840018371003a)) (q (w 0x640288041111e 0x16641894041804a 0x8c30483e7146a 0x9400c85270326) (w 0x11600e888508c6 0x114446835d00a5 0x149c0c980511122 0x64012800306e2))) (q (q (w 0xe8a022c0411102 0x2ccc817874d1f3e 0xdc46c5873f0d7a 0x223c029c0250006) (w 0x222c0208881008a 0x10602888910032 0xf9c3128687074d 0x221423180410c12)) (q (w 0x118c0634045803a 0x10400c801d110a 0x16c40ac84f280b3 0x1a2446580591102) (w 0x1444488045111a 0x221a022c0190082 0x64020804505aa 0x16671b888e808b)))))) (q (q (q (q (q (w 0x1444488041008a 0x9400c80c90032 0x15dc2e2828e8033 0x250437180ad08da) (w 0xdf45b289f913ee 0xd44288816b10f6 0x221400688870032 0x7ec00c4041803a)) (q (w 0x11600e8885001a 0x19ac4e884a71b91 0x114446812f0c62 0x139c4418041112a) (w 0x7444288910606 0x48443d40418032 0x2234038888f089e 0x221439f81ad0612))) (q (q (w 0x11601286db003a 0x10402282090641 0x3444380190e72 0x9400e88851116) (w 0x22343ea8c628083 0x221400688870032 0x81443d4045803a 0x3d4c78288830712)) (q (w 0x221402287a9111e 0x220a022c019003a 0x82406c80e10196 0x14600c830918c6) (w 0x152c08d850705cd 0x315c58140678e62 0x1af443689d500e3 0x22340338075911e)))) (q (q (q (w 0x2204022889100a2 0x221400688870082 0x1064458019003a 0x32400c84b30601) (w 0x9402081931112 0xf9c09b4045803a 0x34444689751c0e 0x32400c80451122)) (q (w 0x9402081931112 0x146445801d110a 0x2dc0618c2d1279 0x1cfc0908d8b02a6) (w 0xc44ba8e0702ba 0x2244068888d07ce 0x6444480c9008a 0x221401280410326))) (q (q (w 0x144447888b003a 0x2244028888f00a6 0xc60208889008a 0x72444140419c16) (w 0x94018808515ca 0x1a4a022c01d110a 0x223c20c865f0102 0x221402288811322)) (q (w 0x11600c8891003a 0x114028c6a3110d 0x644468041112a 0x220a022c8890062) (w 0x15c44380851f9e 0x224400e8885008a 0x10444a80250062 0x221402b81c080a7))))) (q (q (q (q (w 0xcfc0c24077803a 0x220403b8883028a 0x15c020889500a6 0xc400e8885008a) (w 0xd740b240459122 0x114064801d0006 0x108a029c0250032 0x224402280530602)) (q (w 0x3a022c025003a 0xa74083806d05a6 0x1aec24d81e3094a 0x19645dd88730a96) (w 0xc400e88850832 0x14e00c80450db6 0x2b742ec80271b81 0x2ff45728af7045e))) (q (q (w 0x14420c84ff1856 0xc42ee801d110a 0x9e00c8041112a 0x14456e809f0889) (w 0x1af41e483f9053a 0x223c2478a531792 0x221439c888d004e 0x11436d8031003a)) (q (w 0x10444a8019004a 0x2bd404f85ae804f 0xf9c56e80fb192e 0x1142028cd751c56) (w 0x18342c08a69027a 0x1af414e8051110e 0x11436d8053111e 0x225439a80270032)))) (q (q (q (w 0x7444288890082 0x2e402a40278062 0x744428d750ab2 0x9c4448041112a) (w 0x6463180d3046e 0x2d2020c0271102 0x293c0c3810b06de 0x6f4441829d03ca)) (q (w 0x20443d86bb0da2 0x1245dd88730a96 0x1064020888d0cb2 0x1b6c018801d110a) (w 0x220400c80451112 0x9c4408075004e 0x9e00c80451112 0x44c4e686e11c91))) (q (q (w 0x38e444687fb0d76 0xc401581591396 0x221425d8f6902ba 0x1140018887003a) (w 0x9401380c90032 0x9406480590e66 0xae01380450062 0x7444284bb0771)) (q (w 0x220415685b3110e 0x9c00c80030056 0x9c0648059004a 0x660128031008a) (w 0x2e200ec7090781 0x19444f40259aea 0xae1bc8672804f 0x1eba018d0b30129)))))))) (q (q (q (q (q (q (q (w 0x225c3e582750402 0x101415980bd0202 0x30143638a0d05e2 0xde416b86c5038e) (w 0x11600c90868083 0x12610c80190ea9 0x3fc31a84d118f2 0x643988609093a)) (q (w 0x19644bb804a80a3 0x12e00c860907ce 0x346e18c850a95 0x106c037844a80a7) (w 0x641f3844308a6 0x34ac42783b080ab 0x36041bc842f031a 0x151c028888b111e))) (q (q (w 0x8c4448055110a 0x3bc33640598032 0x1b635e83790cae 0x2e642178da50111) (w 0xde4448888b0b56 0x1cc4447406f9106 0x1cac2e4806d1ab6 0x220c0378e590b36)) (q (w 0x2244011888909fe 0x1642d2806f8032 0x8c4448055110a 0x220202ac019112a) (w 0x15600c80550482 0x2f0a02cc0190481 0x77c447887b0d7a 0x222c07190b70236)))) (q (q (q (w 0x38ac6e184431122 0x18344428301001a 0x1da2006c019112a 0x1a8439880df023e) (w 0x15540b340758032 0x110a03bc4ff07e2 0x13fc442888118da 0x15546ad40818032)) (q (w 0x38c072800f09fe 0x77c85b40838032 0x6407180e5001e 0x360068080810b) (w 0x2892020c6490081 0x6d40f9839118ea 0x2b1c3af887b032a 0xbfc3e8856f0e3a))) (q (q (w 0x220c3cc8365135e 0x1d444781c70082 0x10b401186db0d42 0x1c443640418032) (w 0x223c038c6bd0552 0x93203ac0411122 0x7fc43d80770aaa 0x2e1c54a806507f2)) (q (w 0x20639884ff0792 0x2440b481051595 0x21ec0b785490722 0x2b1c2f7841f0b52) (w 0x15bc2cb90b714ca 0x22639884c109fe 0x2b2a048c5b91f79 0x42c27081630ba6))))) (q (q (q (q (w 0x21ec0c383910116 0x30cc071872b0122 0x182404080cd0112 0x130443480750e62) (w 0x104448806f04ce 0x10600c84ff0e72 0x4fa03ac0190f81 0x30dc040c18d118e)) (q (w 0x220403a8883009a 0x3444a80190082 0x1bc440404180aa 0x222c10480c50a8e) (w 0x222400688950082 0x1192006c8950046 0x11c22540238032 0xf9c221841b0cde))) (q (q (w 0x224a020c0190e5a 0x15600680478046 0x1c5416f80850ef5 0x196a037c0190e36) (w 0x1fac447408581ca 0x10a472c408b800a 0x182c448808b1116 0x224c4418041110a)) (q (w 0x10602a8895001a 0x50a02ac01906c1 0x34449408b8e62 0x640209055001b) (w 0x1e5c22382c28083 0x220a048c019035e 0x222c50290551416 0x8c002888f061a)))) (q (q (q (w 0x2bfc502409f8032 0x64002888f0b62 0x153c16c8566814b 0x415444140ab8032) (w 0x27c44880a5015b 0x34055888b1112 0x3600c8041112a 0x10600c8363190d)) (q (w 0x84a04fc9fd0019 0x14444780a59c3a 0x2242028c889001a 0xde404f805111c2) (w 0x642d2800d1106 0x223c08a809880a3 0x267c1d0836d0133 0x6bc39f860d0602))) (q (q (w 0x27e00c8379001a 0x27c4488d8b0131 0x6bc006888306f2 0x642d2801900a2) (w 0x26635e900a80a3 0x25042d48a9d06d1 0x22241bc800d0db6 0x27c0798890813f)) (q (w 0xda204fc379001a 0xde400686db1e6e 0x2b0c44240ab813e 0x12c7c383b10bca) (w 0x25044cf888f0d86 0x2ac44882810132 0x1d444418379013e 0x266028800d0e7e)))))) (q (q (q (q (q (w 0x101405e8daf0fe9 0x85417882eb0d8e 0x6aa04fc1c7133e 0x3c440f887dd00ca) (w 0x27c1c3828b0fea 0x472055c019038e 0xdc03b8083057a 0x1cc407f86551a22)) (q (w 0x1a1c055888f0c12 0x2a0c522875d17c6 0x222c4a8887b0b0e 0x1b6c444839f0e7e) (w 0x64006860d0602 0x356c2648728806f 0x155c447873101fe 0x1dd443d89430b52))) (q (q (w 0x13fc00680370f46 0x2f8a01bc0191112 0x2992041c1030b0e 0x1fec0898a45151e) (w 0xfc53d80830702 0x3439f84c10176 0x1dc0884083910a 0x17243b78ac91ab6)) (q (w 0x222c52184c91a12 0x223c02987310106 0x13fc01b889100e2 0xb8400687511112) (w 0x3e9431e40378032 0x1ac20081c7042a 0x40b44344053911e 0x148c29885fd0792)))) (q (q (q (w 0x2192035c09b0992 0x1c62fe86fb0ade 0x1ae2648ff500d5 0x1ac26a86cb00e1) (w 0x17442e5807e80d7 0x33ec37c85fe80e3 0x1ac16c82db078e 0x222c19387a300e2)) (q (w 0x127432a83910256 0xc04747887b00a6 0xdc006860d00ae 0x1af42f540538032) (w 0xbb4295857c80af 0x16ec39f876d0566 0x14b4192801a80d7 0x1a3c6fe86ef13f2))) (q (q (w 0x15c39f894100d6 0x1ae2f586c3092a 0x7d4389882d106d 0x13e410382e905ca) (w 0xe0400d86ef0eda 0x12542f586c300d6 0x15c447804b110a 0x26401b80531122)) (q (w 0x1cfc3a8860d00a2 0x6fc813401b801a 0x21201bc2f105da 0xdac23f404b8032) (w 0x16444040519592 0x1cd42eb805080a7 0x220a025c04b1102 0x343e0888b13fa))))) (q (q (q (q (w 0x6c444804b0032 0x14600d88808097 0xc0444887c10b4d 0x14c00687510c1a) (w 0x30ec4d940578032 0x29241248f6f079e 0x6402688170802 0x64019888f10a6)) (q (w 0x14c006805100ae 0x1f8a006c04b0036 0x1c7410b80191bba 0x291200dc6a11ace) (w 0xf8c025c1db0fca 0x221c1bc801b112a 0x111c0d7800d1102 0x604243401b8032))) (q (q (w 0x2244028c3791732 0x15e0068881110e 0x15a025c0190095 0x30dc018401b8036) (w 0x6040c68da5175a 0x11844a340318542 0x17bc2da8c8f112e 0x2a941ba88c70686)) (q (w 0x6041d68c370b02 0x2204443864906f2 0x15e00d800d0db6 0x220402b80110035) (w 0x6e00c8d808023 0x39ac4878aad1849 0x5247b58ca708d2 0x1e941a58a450452)))) (q (q (q (w 0x1b3402440578e7e 0x3fc5dd86a508ba 0x223a024c6090e62 0x6540da804900ae) (w 0x291419f86870fc6 0x1cfc44383e30f4a 0x1b6c006860d112a 0x512024c0190cd6)) (q (w 0x64024888306ca 0x31944878aac8093 0x29143ae85ad0c5a 0xf8c442832317a6) (w 0x183444a873f110e 0x1e0c1754057801a 0x179a035c70b1f66 0xbc44b087870866))) (q (q (w 0x1ebc3e5810104b2 0x7cc4ce806504be 0x2b1c5e981c7081e 0x6544d7888f0ade) (w 0xd941e287990d0a 0x15c44388851106 0x6c36d800d0092 0x154a024c0191102)) (q (w 0x97c00340578566 0x1afc7ca899d188a 0x1af440581c70552 0x4a003cbd30982) (w 0x3602009c51901ae 0x15c2038c0190022 0x144c00f8a3d0266 0x1d74347846905ba))))))) (q (q (q (q (q (q (w 0x5244fb8a45007e 0x183444a83e30e7e 0x21f200fc00d110e 0x97c3d74077801a) (w 0x103428a881f188a 0x18ec2da80430e1a 0x71c43682a91606 0x61c78a40438d7a)) (q (w 0x21ec1c8829d03ca 0x1aec25286d10952 0x152c5dd80af0e82 0x1824398865910e6) (w 0x7c03b8043111e 0x1244488883085a 0x3444388811112 0xacc2be401f8032))) (q (q (w 0x2f4c2d682dd1dc6 0x5c45228a7b000e 0x22541f1873f116e 0x221405d84c10c1a) (w 0x23a021c00d110e 0x1f345b587f300ae 0x1a1c3c087871072 0x18ac74a88271056)) (q (w 0x6dc00983c90796 0x16b4304887b161e 0x299444785a90b72 0x1d4403b800717a6) (w 0x7c44284c10086 0x124443889100e2 0x2224440800d0c1a 0x108a003c0190022)))) (q (q (q (w 0x1e4498007001a 0x4631488030c4d 0x10fc4448eb11121 0x2254006866f110e) (w 0x7e00688868027 0x415419f8d2b1105 0x224400c800d20a2 0x28140038013112a)) (q (w 0x220a009c019000e 0x1c44090550406 0x8a009c0190026 0x1c00983790246) (w 0x6482a40138302 0x12600c80ac8087 0x1a009c0070026 0x1e00c8013140a))) (q (q (w 0x91a009c43f1111 0x1e5c0488fd309aa 0x15e00c80071116 0xb7a038c0190365) (w 0x6407140778032 0x20e00c82d880ff 0xae2042c0190579 0x6415d408f8032)) (q (w 0x26600c81b68123 0x281204dc01906c9 0x6429740ab8032 0x2be00c8150815b) (w 0x124a05ac0190a65 0x6437a40b78032 0x28600c80a08173 0xca05dc0190e55))))) (q (q (q (q (w 0x6412b40338032 0x30e00c849c817b 0x1282062c01903d9 0x640d740c78032) (w 0x33600c85a48197 0x132068c019072d 0x640d3404d8032 0x36600c86b881ab)) (q (w 0x169a06dc0190fc5 0x15c44840198032 0xac4414057912a 0x3444580970412) (w 0x15e02b8895000e 0x15dc8048c651afd 0x1b141d0804b0b12 0x1cfc306899f0d8e))) (q (q (w 0x15c22380cb06f2 0x155a025c01b003e 0xacc18c40df9b12 0x1a047f283a10e22) (w 0x71c6028379141a 0x2f8c3c240e18e7e 0x29143ae8aeb050a 0x13b42b78869144a)) (q (w 0x2c6444285fb095a 0xc9c43d82050b9e 0x1e8c39f860d01be 0x183407088831116) (w 0x12c003801f00ae 0x333c45886d881bf 0x9fc0b78b3910d2 0xd5c26689ef04d2)))) (q (q (q (w 0x852070c4e707ca 0x21ec07088850802 0x1c5c441837916c2 0x19a4317873b0086) (w 0x222400188930f3a 0x1c025888b01be 0x12e4488057003e 0x2f202bc0071115)) (q (w 0x223c00680c320e2 0x1a843cb88890082 0x3092061c895087e 0x1aec22f899f070e) (w 0x26468880bd07e6 0x2914008875d0d0e 0x1cfc3d4860717c6 0x195444980031112))) (q (q (w 0x30c44780050c12 0x12c00f800d0c1a 0x3c4182401180ae 0x4600888908097) (w 0x2663a2854d0f19 0x1e341788c570429 0x49205ec1c700d6 0x30e2c485770f8a)) (q (w 0x223a008c0111101 0x37e008801b00da 0x283405682ab00ed 0x1aec32581bd03ae) (w 0x38cc1e4888305c6 0x1cc4033844d018e 0x1b6c00680df0c12 0x225400580cb0022)))))) (q (q (q (q (q (w 0x228a056c01f00ae 0x27e4770821b0d86 0x11e435b88d5148a 0x189c443801b0d0e) (w 0x37c304844d018e 0x3405687510e7e 0x2b606580110db6 0x220c056802b111d)) (q (w 0x31e02b88950016 0x20f428a801d00f5 0xd4c09981390fb6 0x767c383b10686) (w 0x15c033c0671109 0x221a03dc0110db6 0x1c006807b003a 0x441408379018e))) (q (q (w 0x1b046d5401d815a 0x1fcc7c1407b8962 0x20b4078895d05e2 0x13d408c855a818f) (w 0x32e3a285bd0af2 0x2e44a800b1105 0x1fe200ec01d00ae 0x223a06fc27904de)) (q (w 0x7400883891b16 0x173c1158ecc81c3 0x223c43d81c70d7a 0x250436087ce81c7) (w 0x38407140e5933e 0x3860088057015a 0x4436d805700ce 0x1b7436f88ba80af)))) (q (q (q (w 0x250443f86bb1f12 0x19e39f86ef133e 0x403283d317a1 0x16f44158821018e) (w 0x61c489430b8a 0x153403080650735 0xca4072887f00ce 0x19645b873f1282)) (q (w 0x19e1e980dd0a31 0x19c06283850f6d 0x1fec3fc882f0fe6 0xe1c2c6875917ca) (w 0x439f80650702 0x1cc4293862f116e 0x3843048057003e 0x7405680070c1a))) (q (q (w 0x340c940018022 0x3602380078002 0x3400f84270025 0x224a000c0010022) (w 0x22040008049000e 0xfba003c0590003 0x3de43748b0b0306 0x1343068ba3186e)) (q (w 0x1af400380010502 0x46324888a801b 0x2a9435d85b50ea5 0x9a443484eb0dfe) (w 0x149c1d8869b1f9a 0x4026801f186e 0x19ac350842d000e 0x79c01c840c8027))))) (q (q (q (q (w 0x1aec13085b50c7e 0x208c27586ff154a 0x9a413f8c6910d2 0xcc00f8527009a) (w 0x1a8421680070002 0x36a00ec1bd0cd6 0x7c419f81950b02 0x18840de801d0766)) (q (w 0x21ec009836f06e6 0x23c350866b1116 0x1c44a804d003e 0x4600888910002) (w 0x4444580311109 0x4019888f000e 0x4e39e8b808023 0xcfc43482ff09da))) (q (q (w 0x28445b2817704d2 0x1a843cb804d06fa 0x2ba00ec0070002 0x3f4c36784970e3e) (w 0x21a42768c490e02 0x173c3cb826904fe 0x3f4c38f8d4a8063 0xecc19f8dd105fe)) (q (w 0x74323887b0062 0x40038735009a 0x22543cb80410d42 0x223a008c0111122) (w 0x440008033001a 0x18341ab82b4801b 0x30dc61d88170e7e 0x1c000804d003e)))) (q (q (q (w 0x1d441cf82e10032 0x222400680070002 0x1c4bd801e800f 0x220a003c001008a) (w 0x4003800d80aa 0x1e324887a8003 0x3a008c88b1106 0x64200cc0b91342)) (q (w 0x1fc05d801903be 0xec200cc0251aea 0x6040c68dbf0fce 0x64442801d86f2) (w 0x2224443888113fe 0x4644580111106 0x30dc57280811109 0x221c02c89ff009a))) (q (q (w 0x222c4448011000e 0x194413840079106 0x21c2f783b10b6a 0x604695801d0686) (w 0x22341bc8b990b02 0x464408001000e 0x76328815f0129 0x1c244a588712015)) (q (w 0x162c04c8fad1eca 0x1f243ec401f86f2 0x13dc11380d50aa6 0x146452c86530e22) (w 0x21fa012c3d10a26 0x7c01240319816 0xc67b680308067 0x1c02880111115))))))))) (q (q (q (q (q (q (q (w 0x1c8c4d140119102 0x46008888a8083 0x220a024c18d06e9 0x742f740118022) (w 0x16d44468581118e 0x1342b88c37010e 0x4400380590002 0x6645c88092800f)) (q (w 0x46047821b04ea 0x1e44180071115 0x3c62e80850239 0x1a00ec4ff0176) (w 0x16dc4fa4051819a 0x15644428ead17e6 0x3bc0e381bf111e 0x2f0c4af8b991e5a))) (q (q (w 0x1562dc81750712 0x6ec2ea806f1099 0x36405b86a9216e 0x1e64004809b09fe) (w 0x271422e40098002 0x1c543a481e9216e 0x26c27f87990012 0x3b47238b4c8013)) (q (w 0x5bc757823d0786 0x117438e907b0d76 0x174c6b1814f0bda 0x138421290b70b52) (w 0x130444787310116 0x244488471172e 0x221404d84ff0216 0x223402a887b0032)))) (q (q (q (w 0x130c43440098002 0x15bc1c885ef18ea 0x26c06c80b70d52 0xd40dd40578f32) (w 0xd6000815b0a46 0x1c1438086cb1b75 0x42dc3b585ef095a 0x1dc64980350ade)) (q (w 0x26c02b87210e96 0xd60008799110a 0x167c62f8dbb009d 0x5bc7578997216e) (w 0x26c27f8799006a 0x104201ac0010032 0x15bc41085230792 0x288c2f785b51922))) (q (q (w 0x244a027c4c11b4a 0x2d439283c3014e 0x3c61e802f00ee 0x104440f87af0166) (w 0xfc02d806107f2 0xf2444d8b87152a 0x78405d809b0a46 0x223c44884c1111a)) (q (w 0x1c7406c402f8002 0x29c35a80890786 0x1dc014802d00e2 0x3bc08280a1001e) (w 0x42dc2cf808b083e 0x13c0b78eaf005e 0x11c45cb888f0e62 0x2405d80351122))))) (q (q (q (q (w 0x64442809b09fe 0x4446805510f6 0x181407487428013 0x5b42d4888f18ee) (w 0x2e400e80391342 0x1bfa007c4ff085a 0x27c35d87871afa 0x1a1c4478dbb1742)) (q (w 0x221439f87590d2e 0xe1c54440198002 0x201a00ec941131e 0x6fc5f482eb14ba) (w 0x323c4d98df1006e 0x3d43e6801d0b5a 0x21a415280190c5e 0x3c4428a8317a6))) (q (q (w 0x2f8c44886970d2a 0x1cfc2c3892d0eb2 0x15443d8009112a 0x1d40008007111a) (w 0x222c0288007110e 0x9b402e87b08013 0x7c40f98bcd0516 0x183c3f9822d046a)) (q (w 0xb7428983db0c26 0x302c5228ab70eba 0x143444a83e30e7e 0x3e000839f111a) (w 0x117c1eb8b091da9 0x28c57e40198a1a 0x2e843b086050ada 0x158c0684029838e)))) (q (q (q (w 0x1dac22e83910432 0x1c1436686a70d52 0x3abc2f784ad0e06 0x10646008c7d183a) (w 0x1e6404d87310cbe 0x16b4094855a805b 0x3dd428a80290ae2 0x1d84302806b1362)) (q (w 0x160456381c718ee 0xcf40bc80d88053 0x324c1db80910e96 0x197c20c8c7d005a) (w 0xb639887990136 0x2f4c5d5819917e1 0x22141e880b10ca6 0x64014888f005a))) (q (q (w 0x1d4428688910f32 0x2b1c43d800f0136 0x66000888d0b02 0xa61eb868b14b1) (w 0x1c24346803f1361 0x1604014851314b2 0x1dc19482fc805b 0xaac385870f0566)) (q (w 0xbe06980d70aa6 0x1eb441e87110aa5 0x1a2017c581005e 0x6640f881f7038a) (w 0xbc1c08df101be 0x115441387c30fa6 0xb41ed802902fe 0x4172017c581158e)))))) (q (q (q (q (q (w 0x4a428a40358b6a 0x15c427a85ad0ab6 0xba01bc5810e8a 0xb401a803707a2) (w 0x26c2c08ac70032 0x1d4000888d001e 0x402453e80c2801f 0x144007888a8033)) (q (w 0x1e44480070012 0x220c44a82031101 0x2a444484009808a 0x2644280070012) (w 0x220444181810091 0x240288007008a 0x2644580070086 0x44468b97111d))) (q (q (w 0xb60558005001f 0x2224004800700a2 0x260648892800f 0x27cc00d402f800e) (w 0xd60118007005e 0xde00380631129 0x10fc01b8acd11d9 0x1a01bc007006a)) (q (w 0x1dea01bc0370256 0x2bc438a808300f2 0x2ec44887910cea 0x282c05540398002) (w 0x1401a8007111e 0xba01ac883006e 0xd402180070256 0xbe000888c800f)))) (q (q (q (w 0x34a2003c0071115 0x1e5c27381610d56 0x10d201ac001024e 0x14da01bce590106) (w 0x19146f189450bae 0x1e5c27384190cbe 0x684378403f8002 0x22443cb8889086a)) (q (w 0x1c2ee80a48087 0x10c44a836906f2 0x2222021c00706f2 0xde44a8891006e) (w 0x1c2778bef10f5 0x10c01b88811112 0x5540604037800e 0xa2404e818f0f2e))) (q (q (w 0xd0c05487f10ffe 0x24ec5e6833f06a6 0x22441cf814706ee 0x2212021c007112a) (w 0x21ec2e780350066 0x177444888870086 0x225401b802f000e 0x12c3fa403386f2)) (q (w 0x3c9c1a9834304d6 0x53201ac3791276 0x3dd40cf861b0e0e 0x3c9c01a826907b6) (w 0xde40bb886909da 0x21a201ac0070f2e 0x223c22e8c5f11e2 0xde401581550cba))))) (q (q (q (q (w 0x21ec00385cf0f2e 0xcc4488887006a 0x222444a8037005e 0x1e5c00987788057) (w 0xfc4474013800e 0xf5c0588c17110a 0x120c19989b30ade 0x1e5c443815508ba)) (q (w 0x32c1a180130d0e 0x9d419f84ed0152 0x28445b2886904d2 0x221c003837d02ee) (w 0x2212009c04d186e 0x234278856f1482 0x221c2a0854306ce 0x4c43d86470b9e))) (q (q (w 0x14c44888810e6a 0x1c44a88890056 0x347a009c037005e 0x4e00980370c0e) (w 0x20a454280151c3d 0xbb405f863701e2 0x20ac159822d05d6 0x181408b89b90916)) (q (w 0x16f42e2899f0e7e 0x223a00ac3891282 0x12a015c157017a 0x8340df8be9117e) (w 0xe2401789f51056 0xac00a88848067 0x17142de86bb0066 0xe244a1899f0b52)))) (q (q (q (w 0x2244066851b0e7e 0x222400388830412 0x1d7200ac02f0026 0xe1c1c08df10032) (w 0xf440188f6d0aa2 0x1bc41028887110a 0x146c00a832710f6 0xbc44485dd019a)) (q (w 0x82439f88910f46 0x1d400380131106 0x3472009c0131106 0x2c3c52180bb060e) (w 0x5627f85cf09c2 0xcbc245812d1669 0x347c1ab858f075a 0xbc4a085bb0742))) (q (q (w 0x6c02c888106f2 0x224c00980c90e7e 0x177401d88948033 0x324009401b8a4e) (w 0xc61cf831e8057 0x1cc35d8c0d1109 0x9a4276898f111e 0x21a4753848b0d0e)) (q (w 0x163c2bd89f90766 0x30ec68f83570462 0x1c018804d186e 0x64015873f1d8a) (w 0x1a015c02f0026 0x6e01580130036 0x67c0f9801718e5 0x1fec3fc881b0f6e))))))) (q (q (q (q (q (w 0x71c4dc8e8317f6 0x396c7bb828d022e 0x4c01780030c0a 0x1e8c07540178e7e) (w 0x1eda018c31f110a 0x3a9c3eb801d004e 0x105200ec0130ff2 0xacc7d788a10696)) (q (w 0x146c39f801d0702 0x67c785401d805e 0xbc40f885bf0b76 0xe1c0df8be908f6) (w 0x5c39f8337003a 0x5e01780130a36 0x5c34b835f13f1 0x2204583887b0062))) (q (q (w 0x4c0178019000e 0x221c015800d0036 0xe44980130006 0xe45a8400d8046) (w 0x1cfc35d900a802f 0x384c00b889514ea 0x19d464480ab0e32 0x1c001879d09ce)) (q (w 0x396c44040178002 0xbc00b8885111e 0x3400180050026 0x39c35d86b0802f) (w 0xa7c39f84572016 0x2ac4438097087e 0x4c29384e70cea 0x1c001879d000a)))) (q (q (q (w 0x401e40198002 0x225456d88868037 0x5c00c88850036 0x4c293802f000e) (w 0x3e5c2168296802f 0x157c0e38013005e 0x5c440800d0006 0x340228002801b)) (q (w 0x17c44740039122 0x22045b9806d10d2 0x3600180071112 0x32009c1991d0d) (w 0x5cc1be839f063e 0x401e88fe801b 0x226c22f8040802f 0x3ccc79783c907ea))) (q (q (w 0x6600080070b36 0x6e289813b0a2d 0x6c73e87231295 0x1fec00c888707a2) (w 0xcfc1a9834304e6 0x22344428b651e4e 0xdf40018007002e 0x34440800102e6)) (q (w 0x6643d800d912a 0x1b4447831f0041 0xc1cf80071112 0x5040a5401b8032) (w 0x270459680f91ef2 0xde400385dd0d7a 0x1ec3e2401d8006 0x94638801316b6))))) (q (q (q (q (w 0xf4400f80290a26 0x744478015110e 0x6c00b888d110a 0xc00385dd06f2) (w 0x400c800d112a 0xd54789400d9102 0x250436186c1068a 0x291446a89f90a36)) (q (w 0x22041bc888d0d12 0x360008003001a 0x15041fc84191fb1 0x444688890006) (w 0x34c52e80ce8027 0x2b2403b8885110e 0x7c40ca819f0026 0x173c00881bd1f42))) (q (q (w 0xdbc323887b0c42 0x2e8c1d88a11067e 0x223439a80590502 0x23c00180071112) (w 0x6000800d009a 0xc440800f0045 0x40228001000a 0x1603e88828003)) (q (w 0x2204000800b000d 0x1c00288948017 0xa000c0010016 0x24000802f125a) (w 0xbc001892d0e72 0x224a002c0470003 0xb400140018002 0x50002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1029 92),Z1773,(R Z2487 u108 108)⟩,⟨⟨(R u14 Z264 14),(R (R Z3924 u12 12) u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1200,Z1957,Z2697⟩,⟨⟨(R Z534 u12 12),Z4105,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1393,(R u121 Z2096 121),Z2909⟩,⟨(R u14 Z793 14),(R u63 Z1566 63),(R u14 Z2342 14),(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),Z1809,Z2583⟩,⟨⟨Z371,Z3970,Z371,Z371⟩,Z1225,(R u101 Z1996 101),Z2790⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4134,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u92 (R Z1446 u76 76) 92),(R (R Z2167 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨Z900,Z1608,(R Z2377 u78 78),Z3309⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3754,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z1850,Z2626⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),Z2028,(R u63 Z2814 63)⟩,⟨(R (R u14 Z695 14) u142 142),Z1501,(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨Z942,(R u92 Z1649 92),Z2400,Z3352⟩⟩,⟨⟨⟨Z151,Z3825,Z151,Z151⟩,(R u85 Z1168 85),(R u37 Z1906 37),Z2680⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,Z1341,Z2051,Z2869⟩,⟨Z768,Z1530,(R u101 Z2310 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z981,(R Z1737 u33 33),Z2439,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1035 92),Z1783,(R u121 Z2516 121)⟩,⟨⟨(R Z326 u5 5),(R (R Z3930 u12 12) u76 76),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1205,(R u37 Z1961 37),Z2764⟩,⟨⟨Z555,Z4111,Z555,Z555⟩,(R u92 Z1425 92),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨Z812,(R u63 Z1572 63),Z2346,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R Z1814 u97 97),(R Z2591 u122 122)⟩,⟨⟨Z401,Z3974,Z401,Z401⟩,Z1230,(R u101 Z2000 101),Z2794⟩,⟨⟨(R u14 Z672 14),Z4141,(R u14 Z672 14),(R u14 Z672 14)⟩,(R u21 Z1462 21),Z2181,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z906 u17 17),(R (R Z1627 u28 28) u160 160),Z2382,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z1867,Z2641⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,Z2033,(R Z2829 u53 53)⟩,⟨Z727,Z1507,Z2222,(R u121 Z3137 121)⟩,⟨Z946,Z1712,Z2409,Z3422⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3895 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1182,(R u37 Z1911 37),Z2684⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4063,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1358,Z2055,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z774,Z1544,(R u101 Z2320 101),Z3188⟩,⟨Z989,Z1753,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3612,Z35,Z35⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1791 u33 33),Z2548⟩,⟨⟨Z335,(R (R Z3936 u12 12) u76 76),Z335,Z335⟩,Z1215,(R u37 Z1972 37),Z2768⟩,⟨⟨(R Z559 u76 76),Z4120,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 Z1433 92),Z2135,(R u57 Z2928 57)⟩,⟨(R (R Z825 u76 76) u78 78),Z1582,Z2350,Z3301⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),Z1822,Z2606⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,(R u57 Z1245 57),Z2017,Z2798⟩,⟨⟨(R u14 Z682 14),Z4150,(R u14 Z682 14),(R u14 Z682 14)⟩,(R u85 Z1481 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u63 Z2388 63),Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R u37 Z1873 37),Z2645⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2043,Z2851⟩,⟨Z734,Z1513,(R u37 Z2284 37),Z3158⟩,⟨(R Z959 u17 17),Z1726,Z2417,Z3428⟩⟩,⟨⟨⟨Z179,Z3903,Z179,Z179⟩,Z1190,(R u101 Z1932 101),Z2688⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2064,Z2888⟩,⟨(R u14 Z779 14),Z1554,Z2330,Z3199⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1758,Z2464,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1799,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z348 u69 69),Z3964,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1221,(R u101 Z1986 101),Z2773⟩,⟨⟨(R u14 Z622 14),Z4129,(R u14 Z622 14),(R u14 Z622 14)⟩,(R u92 Z1442 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z896,Z1591,Z2366,Z3305⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,(R u85 Z1108 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z415 1),Z4023,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1265 121),Z2023,(R Z2804 u117 117)⟩,⟨⟨(R u14 Z687 14),Z4163,(R u14 Z687 14),(R u14 Z687 14)⟩,(R u85 Z1490 85),Z2207,Z3052⟩,⟨(R Z930 u81 81),(R u92 Z1639 92),(R u63 Z2392 63),Z3326⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u85 Z1158 85),(R u101 Z1891 101),Z2676⟩,⟨⟨Z469,Z4050,Z469,Z469⟩,(R u92 Z1326 92),Z2047,(R (R Z2858 u117 117) u127 127)⟩,⟨Z752,(R u14 Z1517 14),(R u37 Z2296 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z971,Z1730,(R Z2432 u127 127),Z3488⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3914,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1195,(R u101 Z1937 101),Z2692⟩,⟨⟨Z530,Z4076,Z530,Z530⟩,(R u92 Z1373 92),(R u57 Z2076 57),Z2901⟩,⟨Z786,(R u63 Z1560 63),(R u14 Z2336 14),(R Z3206 u122 122)⟩,⟨(R u92 Z1017 92),Z1765,(R Z2483 u108 108),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1030 92),Z1774,Z2488⟩,⟨⟨(R Z270 u5 5),(R (R Z3925 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1201,Z1958,Z2698⟩,⟨⟨Z550,Z4106,Z550,Z550⟩,(R u92 Z1421 92),(R u121 Z2100 121),Z2910⟩,⟨Z797,(R u63 Z1569 63),Z2343,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3649,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1081 21),Z1810,Z2586⟩,⟨⟨(R Z376 u136 136),Z3971,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1226,(R u101 Z1997 101),Z2791⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4137,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R u21 Z1449 21),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨Z901,Z1609,(R Z2378 u78 78),Z3310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3755,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z1851,Z2630⟩,⟨⟨(R u65 Z437 65),Z4031,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1282 u81 81),Z2029,(R u63 Z2815 63)⟩,⟨(R (R u14 Z696 14) u142 142),(R u14 Z1503 14),(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨Z943,(R u92 Z1650 92),(R u63 Z2401 63),Z3359⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,(R u85 Z1170 85),(R u37 Z1907 37),Z2681⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,Z1352,Z2052,Z2875⟩,⟨Z771,Z1533,(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z982,Z1749,Z2444,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,Z1785,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z331,(R (R Z3931 u12 12) u76 76),Z331,Z331⟩,Z1206,(R u37 Z1969 37),Z2765⟩,⟨⟨Z556,Z4112,Z556,Z556⟩,(R u92 Z1427 92),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨Z813,(R u63 Z1573 63),(R u14 Z2347 14),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1086 21),(R Z1817 u97 97),(R Z2592 u122 122)⟩,⟨⟨Z402,Z3977,Z402,Z402⟩,Z1235,Z2009,Z2795⟩,⟨⟨(R u14 Z674 14),Z4144,(R u14 Z674 14),(R u14 Z674 14)⟩,(R u21 Z1467 21),Z2183,(R u121 Z3027 121)⟩,⟨(R Z908 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R Z1868 u108 108),Z2642⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2034,Z2838⟩,⟨Z728,(R u14 Z1510 14),Z2276,(R u121 Z3138 121)⟩,⟨Z954,Z1723,Z2412,Z3424⟩⟩,⟨⟨⟨Z173,Z3897,Z173,Z173⟩,Z1187,(R u37 Z1912 37),Z2685⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4067,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2056,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z775,(R Z1547 u78 78),(R u101 Z2322 101),Z3192⟩,⟨Z990,Z1754,(R (R Z2459 u64 64) u176 176),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z1796,Z2560⟩,⟨⟨Z336,(R (R Z3937 u12 12) u76 76),Z336,Z336⟩,Z1216,(R u37 Z1974 37),Z2769⟩,⟨⟨(R Z562 u76 76),Z4121,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u92 Z1435 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z826 u76 76) u78 78),Z1584,Z2356,Z3302⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1105 85),Z1825,Z2607⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,(R u57 Z1248 57),Z2019,Z2799⟩,⟨⟨(R u14 Z683 14),Z4151,(R u14 Z683 14),(R u14 Z683 14)⟩,(R u85 Z1482 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z926,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2389,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R u37 Z1879 37),Z2646⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,(R u92 Z1317 92),Z2044,(R (R Z2853 u117 117) u127 127)⟩,⟨Z736,(R u14 Z1514 14),(R u37 Z2287 37),Z3166⟩,⟨(R Z962 u17 17),Z1727,Z2421,Z3430⟩⟩,⟨⟨⟨Z180,Z3907,Z180,Z180⟩,Z1191,(R u101 Z1933 101),Z2689⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,(R u92 Z1369 92),(R u57 Z2067 57),Z2897⟩,⟨(R u14 Z780 14),(R u63 Z1557 63),Z2332,Z3200⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1760 u97 97),Z2465,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,Z1800,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z352 u69 69),Z3965,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,(R u101 Z1987 101),(R Z2776 u53 53)⟩,⟨⟨(R Z644 u5 5),Z4130,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 (R Z1443 u76 76) 92),Z2161,(R u121 Z2938 121)⟩,⟨Z897,Z1596,Z2367,Z3306⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),Z2024,Z2806⟩,⟨(R u14 Z690 14),(R u85 Z1493 85),Z2211,(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z932 u81 81),(R u92 Z1643 92),(R u63 Z2394 63),Z3327⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R u85 Z1159 85),(R u101 Z1895 101),Z2677⟩,⟨⟨(R u14 Z476 14),Z4053,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u92 Z1328 92),Z2048,Z2859⟩,⟨Z753,Z1518,(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z972,Z1732,(R Z2434 u127 127),Z3489⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z3919 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1196,(R u101 Z1938 101),Z2693⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u92 Z1374 92),(R u57 Z2080 57),Z2906⟩,⟨Z787,(R u63 Z1562 63),(R u14 Z2339 14),(R Z3207 u122 122)⟩,⟨(R u92 Z1023 92),Z1770,(R Z2484 u108 108),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1032 92),Z1775,(R u57 Z2490 57)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z3928 u12 12) u76 76),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1202,(R u37 Z1959 37),Z2699⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R u92 Z1422 92),(R u121 Z2102 121),Z2911⟩,⟨(R Z802 u12 12),Z1570,(R u14 Z2344 14),(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1082 21),Z1811,(R Z2588 u122 122)⟩,⟨⟨(R Z377 u136 136),Z3972,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1228,(R u101 Z1998 101),Z2792⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4138,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R u21 Z1452 21),(R (R Z2169 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨Z903,Z1614,(R Z2379 u78 78),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R Z1865 u108 108),Z2636⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2030,(R u63 Z2823 63)⟩,⟨(R (R u14 Z697 14) u142 142),Z1504,(R Z2220 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z944,(R u92 Z1651 92),(R u63 Z2402 63),Z3372⟩⟩,⟨⟨⟨Z157,Z3866,Z157,Z157⟩,(R u85 Z1171 85),(R u37 Z1908 37),Z2682⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,Z1353,Z2053,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z772,Z1539,(R u101 Z2313 101),Z3186⟩,⟨(R Z983 u81 81),Z1750,Z2450,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R Z1787 u33 33),Z2541⟩,⟨⟨Z333,(R (R Z3932 u12 12) u76 76),Z333,Z333⟩,Z1213,(R u37 Z1970 37),Z2766⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,(R u92 Z1429 92),Z2117,(R u57 Z2926 57)⟩,⟨Z823,Z1574,(R u14 Z2348 14),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1102 u150 150),Z1818,(R Z2593 u122 122)⟩,⟨⟨Z403,Z3978,Z403,Z403⟩,(R u57 Z1239 57),Z2011,Z2796⟩,⟨⟨(R u14 Z675 14),Z4145,(R u14 Z675 14),(R u14 Z675 14)⟩,(R Z1470 u157 157),Z2188,(R u121 Z3028 121)⟩,⟨Z922,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u63 Z2385 63),Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R Z1869 u108 108),Z2643⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2035,Z2839⟩,⟨Z730,Z1511,(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z956,Z1724,Z2413,Z3425⟩⟩,⟨⟨⟨Z174,Z3900,Z174,Z174⟩,Z1188,(R u37 Z1913 37),Z2686⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4068,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2057,Z2886⟩,⟨Z776,(R Z1550 u78 78),Z2325,Z3193⟩,⟨Z992,Z1755,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),Z1797,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z343,(R (R Z3938 u12 12) u76 76),Z343,Z343⟩,Z1217,(R Z1983 u167 167),Z2770⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R u92 Z1438 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z883,Z1585,Z2358,Z3303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z1831,Z2610⟩,⟨⟨(R u1 Z408 1),Z4019,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),Z2020,(R Z2802 u117 117)⟩,⟨⟨(R u14 Z684 14),Z4152,(R u14 Z684 14),(R u14 Z684 14)⟩,(R u85 Z1487 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z927,(R u92 Z1633 92),(R u63 Z2390 63),Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2674⟩,⟨⟨(R u14 Z465 14),Z4047,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1319,Z2045,(R (R Z2854 u117 117) u127 127)⟩,⟨(R Z747 u143 143),Z1515,(R u37 Z2290 37),Z3168⟩,⟨Z968,Z1728,Z2426,Z3446⟩⟩,⟨⟨⟨Z183,Z3908,Z183,Z183⟩,Z1193,(R u101 Z1934 101),Z2690⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,(R u92 Z1370 92),(R u57 Z2070 57),Z2898⟩,⟨(R u14 Z781 14),Z1558,(R u14 Z2333 14),Z3204⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1761 u97 97),Z2477,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z1801,Z2579⟩,⟨⟨Z353,Z3966,Z353,Z353⟩,Z1223,(R u101 Z1988 101),(R Z2777 u53 53)⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,(R u92 (R Z1444 u76 76) 92),(R (R Z2164 u108 108) u122 122),(R u121 Z2939 121)⟩,⟨Z898,(R Z1603 u127 127),Z2369,Z3307⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z420 1),Z4025,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1271 121),Z2025,(R u63 Z2811 63)⟩,⟨(R (R u14 Z692 14) u142 142),Z1496,Z2215,Z3105⟩,⟨Z936,(R u92 Z1644 92),(R u63 Z2398 63),Z3328⟩⟩,⟨⟨⟨Z147,Z3823,Z147,Z147⟩,(R u85 Z1166 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2678⟩,⟨⟨(R u14 Z477 14),Z4054,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1331,Z2049,Z2862⟩,⟨Z755,(R u14 Z1519 14),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z979,(R Z1734 u33 33),Z2435,Z3491⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z3922 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1197,(R u101 Z1939 101),Z2695⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,(R u92 Z1375 92),(R Z2086 u33 33),Z2907⟩,⟨(R u14 Z791 14),(R u63 Z1563 63),Z2340,(R Z3209 u122 122)⟩,⟨(R u92 Z1024 92),Z1771,Z2485,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3560,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u92 Z1033 92),Z1782,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z3929 u12 12) u76 76),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1203,(R u37 Z1960 37),Z2753⟩,⟨⟨Z554,Z4110,Z554,Z554⟩,(R u92 Z1424 92),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨Z811,(R u63 Z1571 63),(R u14 Z2345 14),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R Z1813 u97 97),(R Z2589 u122 122)⟩,⟨⟨Z400,Z3973,Z400,Z400⟩,Z1229,(R u101 Z1999 101),Z2793⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4139,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u21 Z1458 21),Z2170,(R u121 Z2944 121)⟩,⟨(R Z904 u17 17),Z1620,(R Z2381 u78 78),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R Z1866 u108 108),Z2639⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,Z2031,(R u63 Z2824 63)⟩,⟨Z724,(R u14 Z1506 14),(R Z2221 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z945,Z1656,Z2404,Z3384⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,Z1180,(R u37 Z1910 37),Z2683⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4061,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1355,Z2054,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z773,Z1541,(R u101 Z2316 101),Z3187⟩,⟨(R Z985 u81 81),Z1752,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3611,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1046 21),(R Z1788 u33 33),Z2547⟩,⟨⟨Z334,(R (R Z3933 u12 12) u76 76),Z334,Z334⟩,Z1214,(R u37 Z1971 37),Z2767⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,(R u92 Z1431 92),Z2124,(R u57 Z2927 57)⟩,⟨(R (R Z824 u76 76) u78 78),Z1580,(R u14 Z2349 14),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),Z1819,Z2594⟩,⟨⟨Z404,Z3979,Z404,Z404⟩,(R u57 Z1242 57),Z2016,Z2797⟩,⟨⟨(R u14 Z678 14),Z4146,(R u14 Z678 14),(R u14 Z678 14)⟩,(R u85 Z1475 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3029 121)⟩,⟨Z924,(R (R Z1630 u64 64) u160 160),Z2387,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R Z1870 u108 108),Z2644⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2042,Z2842⟩,⟨Z731,(R u14 Z1512 14),(R u37 Z2281 37),(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z957 u17 17),Z1725,Z2415,Z3427⟩⟩,⟨⟨⟨Z177,Z3901,Z177,Z177⟩,Z1189,(R Z1931 u166 166),Z2687⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2060,Z2887⟩,⟨Z777,Z1553,Z2329,Z3198⟩,⟨Z995,Z1757,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),Z1798,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z346,Z3963,Z346,Z346⟩,Z1218,(R u101 Z1985 101),Z2771⟩,⟨⟨(R u14 Z621 14),Z4124,(R u14 Z621 14),(R u14 Z621 14)⟩,(R u92 (R Z1441 u76 76) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z894,Z1587,Z2361,Z3304⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,(R u85 Z1107 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨(R u1 Z414 1),Z4022,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1256 u17 17),Z2022,(R Z2803 u117 117)⟩,⟨⟨(R u14 Z685 14),Z4162,(R u14 Z685 14),(R u14 Z685 14)⟩,(R u85 Z1488 85),(R (R Z2196 u59 59) u171 171),(R Z3050 u127 127)⟩,⟨Z929,(R u92 Z1637 92),Z2391,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u101 Z1889 101),Z2675⟩,⟨⟨(R u14 Z466 14),Z4048,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u92 Z1325 92),Z2046,(R (R Z2856 u117 117) u127 127)⟩,⟨Z751,(R u14 Z1516 14),(R u37 Z2291 37),Z3178⟩,⟨Z969,Z1729,(R Z2429 u127 127),Z3470⟩⟩,⟨⟨⟨Z186,Z3910,Z186,Z186⟩,Z1194,(R u101 Z1936 101),Z2691⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,(R u92 Z1372 92),(R u57 Z2074 57),Z2899⟩,⟨Z785,Z1559,Z2335,(R Z3205 u122 122)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1763 u97 97),(R Z2482 u108 108),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),Z1808,Z2580⟩,⟨⟨Z370,Z3969,Z370,Z370⟩,Z1224,(R u101 Z1995 101),(R Z2778 u53 53)⟩,⟨⟨Z660,Z4133,Z660,Z660⟩,(R u92 (R Z1445 u76 76) 92),(R (R Z2166 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨Z899,Z1606,Z2372,Z3308⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z1845,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z421 1),Z4027,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1274 121),Z2026,Z2812⟩,⟨(R (R u14 Z694 14) u142 142),Z1500,(R Z2217 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z941,Z1646,(R u63 Z2399 63),Z3351⟩⟩,⟨⟨⟨Z148,Z3824,Z148,Z148⟩,(R u85 Z1167 85),Z1905,Z2679⟩,⟨⟨(R u14 Z478 14),Z4055,(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1339 u122 122),Z2050,Z2863⟩,⟨Z757,(R u14 Z1520 14),(R u101 Z2307 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z980,(R Z1735 u33 33),Z2437,Z3493⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z3923 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1199,(R u101 Z1941 101),Z2696⟩,⟨⟨(R Z533 u12 12),Z4104,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1384,(R u121 Z2093 121),Z2908⟩,⟨(R u14 Z792 14),Z1565,Z2341,(R Z3210 u122 122)⟩,⟨(R u92 Z1026 92),Z1772,(R Z2486 u108 108),Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
