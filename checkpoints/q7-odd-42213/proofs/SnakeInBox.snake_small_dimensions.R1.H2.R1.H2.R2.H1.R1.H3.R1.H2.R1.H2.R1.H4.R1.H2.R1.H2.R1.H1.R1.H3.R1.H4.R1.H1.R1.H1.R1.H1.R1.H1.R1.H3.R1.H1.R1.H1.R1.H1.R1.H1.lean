import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2652493 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218149) (lf 977398781112287384) (lf 3244363)) (node (lf 9961593105864873598982) (lf 1396149973036711974) (lf 13208364209916567371846) (lf 1245208)) (node (lf 118209782145159) (lf 47833655336967) (lf 1007667) (lf 118209782145159)) (node (lf 55528894275589) (lf 7449862223) (lf 3293443) (lf 55528894275589))) (node (node (lf 13221568645) (lf 26941189333009) (lf 68725718556701) (lf 3539287)) (node (lf 10403094675) (lf 1564735) (lf 57731273269289) (lf 100066832859176)) (node (lf 972865490711134356) (lf 1035941177416278150) (lf 16712130791) (lf 972865490711134356)) (node (lf 56628003282983) (lf 14027399313) (lf 3375385) (lf 56628003282983))) (node (node (lf 7305658333200028598407) (lf 11879653521) (lf 52232641437727) (lf 3457383)) (node (lf 46732801187861) (lf 4362592317) (lf 136904835899593) (lf 1490998)) (node (lf 1302559) (lf 119311039013001) (lf 8389615675) (lf 1302559)) (node (lf 1384489) (lf 1531274456545771540) (lf 3522857) (lf 1384489))) (node (node (lf 92919001325703) (lf 1387141674136125476) (lf 55531981545509) (lf 3539321)) (node (lf 117110136283269) (lf 11953868503918762827780) (lf 1135037413527748780) (lf 126458199326806)) (node (lf 10625612834976808796184) (lf 6241755205) (lf 1007711) (lf 10625612834976808796184)) (node (lf 163831125229612) (lf 9076798002144061571270) (lf 3350935) (lf 163831125229612)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 6376104027) (lf 3178833)) (node (lf 113810124972175) (lf 1107986125593821334) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 1261025489527668744) (lf 12027736546106405347334) (lf 1666398938913718322) (lf 1261025489527668744)) (node (lf 99517145063557) (lf 14966972615) (lf 3547567) (lf 99517145063557))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 121510733455517) (lf 3318163)) (node (lf 15944596496403) (lf 4228309039) (lf 66527500509225) (lf 1376296)) (node (lf 17044376608787) (lf 57729259987013) (lf 16577781943) (lf 17044376608787)) (node (lf 56628540137479) (lf 6107603027) (lf 3522841) (lf 56628540137479))) (node (node (lf 40133852209159) (lf 3959857203) (lf 122610177982622) (lf 3342701)) (node (lf 117108257235091) (lf 12953567408) (lf 16712016041) (lf 109964048269376)) (node (lf 122608365592719) (lf 8560262138234951729288) (lf 16980598971) (lf 122608365592719)) (node (lf 10920940892388331929636) (lf 121510599237781) (lf 3326251) (lf 10920940892388331929636))) (node (node (lf 110511187370117) (lf 1387141674136010772) (lf 13134550210374361710628) (lf 3441021)) (node (lf 118207768879251) (lf 125908377215173) (lf 16040911023) (lf 2064508)) (node (lf 106113677910169) (lf 14832771277) (lf 8255168575) (lf 106113677910169)) (node (lf 12483674284) (lf 9076798002144061472918) (lf 3260741) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 14967070931) (lf 3424597)) (node (lf 6493974569610265067656) (lf 16845889723) (lf 9076870068535266164902) (lf 126454307012636)) (node (lf 1261025489527668744) (lf 127008023060679) (lf 2023603) (lf 1261025489527668744)) (node (lf 125906229502117) (lf 16040714383) (lf 3326217) (lf 125906229502117))) (node (node (lf 4764803079) (lf 12953460911) (lf 139103053717661) (lf 3375461)) (node (lf 46732801122323) (lf 106115691372719) (lf 16712016103) (lf 1474612)) (node (lf 837756402579759250) (lf 12101532530700077023300) (lf 136905708339416) (lf 837756402579759250)) (node (lf 100616656707719) (lf 14430150867) (lf 3326241) (lf 100616656707719))) (node (node (lf 40133852274697) (lf 12282405043) (lf 6913040483) (lf 3391859)) (node (lf 99516339658901) (lf 1613893) (lf 1639378441399271468) (lf 1638472)) (node (lf 35736342749213) (lf 1695949) (lf 8389501021) (lf 35736342749213)) (node (lf 92919941079177) (lf 972894631594852500) (lf 3473717) (lf 92919941079177))) (node (node (lf 9887797121271134789636) (lf 99517749035156) (lf 130307497435301) (lf 3506559)) (node (lf 100615582834823) (lf 125908377182341) (lf 16040960177) (lf 100615582834823)) (node (lf 106113677861009) (lf 15906611405) (lf 1024065) (lf 106113677861009)) (node (lf 4094009381) (lf 119311441764505) (lf 3293511) (lf 4094009381)))) (node (node (node (lf 4630814725) (lf 12819226767) (lf 1810525) (lf 3359063)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 57731273498697) (lf 126454441230366)) (node (lf 119307817394327) (lf 118211393151111) (lf 1859795) (lf 119307817394327)) (node (lf 1026919682362613892) (lf 14027448521) (lf 3522833) (lf 1026919682362613892))) (node (node (lf 11208351879) (lf 106114751766673) (lf 1826911) (lf 3539301)) (node (lf 46730922074117) (lf 105015642808479) (lf 128108608430249) (lf 138550545711156)) (node (lf 33537319477269) (lf 114912455614601) (lf 16712007896) (lf 33537319477269)) (node (lf 127005875298439) (lf 14430134419) (lf 3326245) (lf 127005875298439))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 1876069) (lf 3408249)) (node (lf 117110136316053) (lf 46734143692805) (lf 16980484301) (lf 117661971955796)) (node (lf 18143888220177) (lf 1679437) (lf 16980590828) (lf 18143888220177)) (node (lf 8560081976655523119240) (lf 1540282755446358086) (lf 3408183) (lf 8560081976655523119240))) (node (node (lf 918820095555379332) (lf 1396149973036711974) (lf 1062975421309026468) (lf 1179664)) (node (lf 118208171532435) (lf 1630279) (lf 130857723101360) (lf 118208171532435)) (node (lf 55528357437477) (lf 6376005711) (lf 3187075) (lf 55528357437477)) (node (lf 7315234829) (lf 136903762026697) (lf 3457353) (lf 7315234829))))) (node (node (node (node (lf 155653) (lf 1062946280693858444) (lf 1117012018962530456) (lf 3260747)) (node (lf 87420906365063) (lf 855784546461073558) (lf 13208364209916567371814) (lf 125354526933016)) (node (lf 7895918115861830975622) (lf 56629748359175) (lf 811091) (lf 7895918115861830975622)) (node (lf 10773348923201055662084) (lf 6375989263) (lf 3326211) (lf 10773348923201055662084))) (node (node (lf 10000375941) (lf 35737416605737) (lf 12839492372788972978204) (lf 3178845)) (node (lf 10403111059) (lf 35738356211743) (lf 66527500738633) (lf 109962437656616)) (node (lf 972861642219094152) (lf 1035945575462789254) (lf 16712130775) (lf 972861642219094152)) (node (lf 30239321546759) (lf 941365585509941392) (lf 3408153) (lf 30239321546759))) (node (node (lf 1122313) (lf 12953460881) (lf 6376054815) (lf 3506535)) (node (lf 46732801122309) (lf 4362592305) (lf 136904835899561) (lf 125356540198966)) (node (lf 10551960982613844549658) (lf 8560262142083443769540) (lf 1007675) (lf 10551960982613844549658)) (node (lf 22542605918217) (lf 1531270608053633044) (lf 3162411) (lf 22542605918217))) (node (node (lf 110511187370119) (lf 1387141674136125460) (lf 57731139018789) (lf 3187075)) (node (lf 6641530511650192507012) (lf 11953940561512800755716) (lf 1957999) (lf 1867876)) (node (lf 88521357631633) (lf 7315497029) (lf 909407) (lf 88521357631633)) (node (lf 1433773) (lf 8191327264458147414166) (lf 3547567) (lf 1433773)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 6376087635) (lf 3342673)) (node (lf 927837191354318991) (lf 1107989974220062870) (lf 9076870068535266394278) (lf 100066027552796)) (node (lf 153933775577108) (lf 118211393167559) (lf 2056439) (lf 153933775577108)) (node (lf 125906229469349) (lf 16040714439) (lf 3383707) (lf 125906229469349))) (node (node (lf 13221798021) (lf 106114751783081) (lf 139103053766813) (lf 3514795)) (node (lf 46730922074131) (lf 4228309023) (lf 15638257893) (lf 125355600674856)) (node (lf 50029859676187) (lf 40136939708425) (lf 16577650871) (lf 50029859676187)) (node (lf 100617059377319) (lf 5704933395) (lf 3490079) (lf 100617059377319))) (node (node (lf 22541666164741) (lf 3557187603) (lf 122610177917086) (lf 3285391)) (node (lf 99516339626131) (lf 12953567392) (lf 15638012073) (lf 1572928)) (node (lf 8191075032088930599054) (lf 8560262142083443769480) (lf 138555311210682) (lf 8191075032088930599054)) (node (lf 10920940888539839889416) (lf 121510330671253) (lf 3178801) (lf 10920940888539839889416))) (node (node (lf 110512261111941) (lf 99517816152213) (lf 13134568226422339960868) (lf 3359103)) (node (lf 87421443301511) (lf 117111478853765) (lf 16040714415) (lf 126459138850916)) (node (lf 106113677910161) (lf 15906513101) (lf 7449862207) (lf 106113677910161)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 3293509) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 16846151899) (lf 3473749)) (node (lf 7674638247921714299016) (lf 1126004372998078618) (lf 9076870067985174806694) (lf 109961766567966)) (node (lf 88520954929301) (lf 118210990497927) (lf 2056419) (lf 88520954929301)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 3178765) (lf 125906229436549))) (node (node (lf 4765048839) (lf 11879702673) (lf 139103053652125) (lf 3391845)) (node (lf 29139004497941) (lf 106115691372703) (lf 15638257865) (lf 125356405981236)) (node (lf 1286173) (lf 12101532526851584983048) (lf 16712122600) (lf 1286173)) (node (lf 127005875314855) (lf 14698586323) (lf 3178789) (lf 127005875314855))) (node (node (lf 40134926016521) (lf 12550840499) (lf 194620404039779) (lf 3539315)) (node (lf 117108525703317) (lf 46734412161093) (lf 16980484325) (lf 125357748158536)) (node (lf 18144022437905) (lf 1794253) (lf 68726792364093) (lf 18144022437905)) (node (lf 128104447402149) (lf 990909030104334484) (lf 3506485) (lf 128104447402149))) (node (node (lf 95117487743109) (lf 99517749035156) (lf 1062977070778040516) (lf 3539327)) (node (lf 118207768879239) (lf 954875284611965060) (lf 15906709713) (lf 118207768879239)) (node (lf 725166411895472272) (lf 14832738445) (lf 991297) (lf 725166411895472272)) (node (lf 7315234853) (lf 136903762043081) (lf 3342663) (lf 7315234853)))) (node (node (node (lf 9463472261) (lf 16040452239) (lf 68725718605909) (lf 3408215)) (node (lf 1204243) (lf 35738221977629) (lf 57731273498665) (lf 136350046027806)) (node (lf 119307817394325) (lf 127007486173319) (lf 1859763) (lf 119307817394325)) (node (lf 1026919682631049348) (lf 14027448465) (lf 3490067) (lf 1026919682631049348))) (node (node (lf 11208417415) (lf 12953460909) (lf 6376087639) (lf 3359079)) (node (lf 46732801155093) (lf 860289795624386718) (lf 16712016101) (lf 109963377180726)) (node (lf 121506840682651) (lf 119311039013061) (lf 2056315) (lf 121506840682651)) (node (lf 819750800968704134) (lf 1744981) (lf 3375401) (lf 819750800968704134))) (node (node (lf 84122371432583) (lf 12550824083) (lf 57731139264581) (lf 3449251)) (node (lf 99516339626117) (lf 55530236715013) (lf 16980484269) (lf 1736788)) (node (lf 35736342732825) (lf 5436448837) (lf 16980590812) (lf 35736342732825)) (node (lf 1044928033423917192) (lf 188022797295698) (lf 3473719) (lf 1044928033423917192))) (node (node (lf 918828892453707908) (lf 170428463505458) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 118209782145171) (lf 47834058006599) (lf 130857454665904) (lf 118209782145171)) (node (lf 29139809902597) (lf 7449747535) (lf 3195139) (lf 29139809902597)) (node (lf 11879686309) (lf 119311307448473) (lf 3490121) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 1117012018962432152) (lf 3293515)) (node (lf 113809185431687) (lf 1107989974220161190) (lf 13208337187768711561254) (lf 126454038577176)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 811059) (lf 7896026205551422750854)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 3350935) (lf 10773348927599370608644))) (node (node (lf 11074117765) (lf 26941055115281) (lf 105181121517887267174711324) (lf 3277149)) (node (lf 7748434236364146507923) (lf 4362592311) (lf 66527500738601) (lf 116559507521576)) (node (lf 972865490711134344) (lf 1035945575865442438) (lf 16712130743) (lf 972865490711134344)) (node (lf 56628540153895) (lf 1728595) (lf 3473689) (lf 56628540153895))) (node (node (lf 22541129293831) (lf 1466419) (lf 122610245099679) (lf 3539303)) (node (lf 83417800140907063963435012) (lf 106115691323553) (lf 128108474212521) (lf 126456051843126)) (node (lf 10551960982613844549646) (lf 7969930299079227113608) (lf 8255135803) (lf 10551960982613844549646)) (node (lf 57727112241189) (lf 1531274456545656852) (lf 3244331) (lf 57727112241189))) (node (node (lf 110512261111943) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3219847)) (node (lf 7822122132367603810436) (lf 117111747322053) (lf 7449927759) (lf 1884262)) (node (lf 106113677910173) (lf 7315628109) (lf 778303) (lf 106113677910173)) (node (lf 1532077) (lf 9076798002144061571222) (lf 3178821) (lf 1532077)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 14967087323) (lf 3375445)) (node (lf 82209907356971112272592904) (lf 4228358203) (lf 8781695141208057757862) (lf 1277980)) (node (lf 153933305774088) (lf 127007486189767) (lf 2023651) (lf 153933305774088)) (node (lf 125905424130181) (lf 16040845519) (lf 3178761) (lf 125905424130181))) (node (node (lf 1105927) (lf 11879702697) (lf 139103053717709) (lf 3309923)) (node (lf 29139004465171) (lf 106115691405495) (lf 128108608659657) (lf 126455112319016)) (node (lf 120407194837147) (lf 57729259986953) (lf 2039929) (lf 120407194837147)) (node (lf 96218610196615) (lf 6107619411) (lf 3522847) (lf 96218610196615))) (node (node (lf 40133852209157) (lf 3959873587) (lf 122609909481630) (lf 3482023)) (node (lf 117108525670547) (lf 106115624206496) (lf 136904835670185) (lf 125357211287616)) (node (lf 1318945) (lf 8560262142083443753096) (lf 2072701) (lf 1318945)) (node (lf 10920940892388331929608) (lf 990910679573217476) (lf 3375413) (lf 10920940892388331929608))) (node (node (lf 110512261177481) (lf 12148162724) (lf 130307766132901) (lf 3383707)) (node (lf 100615985504407) (lf 125907571875973) (lf 131407076245678) (lf 138553901154406)) (node (lf 106113677893785) (lf 14832738501) (lf 1720442135247568958) (lf 106113677893785)) (node (lf 4094042157) (lf 119311441764553) (lf 3211591) (lf 4094042157)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 14698569883) (lf 3490133)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 1908841) (lf 1294366)) (node (lf 119307280507029) (lf 127007083520135) (lf 2056403) (lf 119307280507029)) (node (lf 810742502202318980) (lf 1712209) (lf 3211535) (lf 810742502202318980))) (node (node (lf 11208302727) (lf 106114751766697) (lf 995415378645057692) (lf 3457381)) (node (lf 46731190542357) (lf 106115691307167) (lf 15638257833) (lf 126455917625396)) (node (lf 33537051025429) (lf 12101532530700077023240) (lf 16712122584) (lf 33537051025429)) (node (lf 127004935774343) (lf 14295916691) (lf 3195173) (lf 127004935774343))) (node (node (lf 40134926082057) (lf 12148170899) (lf 15504023779) (lf 3252619)) (node (lf 99516071190661) (lf 55530505183301) (lf 15906676941) (lf 126457259802696)) (node (lf 35736342749209) (lf 1794255) (lf 14020088513050138345532) (lf 35736342749209)) (node (lf 792726454291169416) (lf 990910679573102740) (lf 3522869) (lf 792726454291169416))) (node (node (lf 95118293082253) (lf 12148048020) (lf 1062977070778040484) (lf 3211649)) (node (lf 118209782161559) (lf 1026932878649892996) (lf 130857723298000) (lf 118209782161559)) (node (lf 1351717) (lf 1695823) (lf 211114555015232) (lf 1351717)) (node (lf 4094009357) (lf 119311441666201) (lf 3375433) (lf 4094009357)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 51133398294557) (lf 3473751)) (node (lf 3422724115) (lf 33538661785629) (lf 66527500755017) (lf 138549069316126)) (node (lf 119307817394313) (lf 127008023044231) (lf 1728691) (lf 119307817394313)) (node (lf 1368103) (lf 14027432137) (lf 3522835) (lf 1368103))) (node (node (lf 13355901063) (lf 11879686289) (lf 52232909938719) (lf 3408231)) (node (lf 29139004465157) (lf 1581121) (lf 15638241481) (lf 116560447045686)) (node (lf 121506572230797) (lf 128107668906181) (lf 1024123) (lf 121506572230797)) (node (lf 1035923583082487942) (lf 51132995510293) (lf 3408169) (lf 1035923583082487942))) (node (node (lf 92918464454791) (lf 1482805) (lf 57731139264549) (lf 3473785)) (node (lf 117108525670533) (lf 55531042086981) (lf 15906480301) (lf 1753174)) (node (lf 35736342732817) (lf 6241787981) (lf 139105000063196) (lf 35736342732817)) (node (lf 1044931881915957384) (lf 188022327492678) (lf 3506487) (lf 1044931881915957384))) (node (node (lf 17043571204103) (lf 170427993702438) (lf 1892455) (lf 100065759117336)) (node (lf 100615985488007) (lf 56630151028807) (lf 129757943038128) (lf 100615985488007)) (node (lf 55528894308389) (lf 6375989319) (lf 3227907) (lf 55528894308389)) (node (lf 15906250925) (lf 136903762026649) (lf 3162443) (lf 15906250925))))) (node (node (node (node (lf 141838207991812) (lf 3288719399) (lf 1117012018828214424) (lf 3342667)) (node (lf 96217938927759) (lf 1107989974220161174) (lf 13208364209916567142438) (lf 136349643374616)) (node (lf 1253401) (lf 56630687883271) (lf 679987) (lf 1253401)) (node (lf 99517413531813) (lf 16040730831) (lf 3416479) (lf 99517413531813))) (node (node (lf 11074183301) (lf 35737416572945) (lf 139103053766869) (lf 3342685)) (node (lf 1220629) (lf 4228341815) (lf 57731139051561) (lf 117659019165736)) (node (lf 972865490711117960) (lf 1646665) (lf 16577781975) (lf 972865490711117960)) (node (lf 56627600613383) (lf 5839167571) (lf 3490073) (lf 56627600613383))) (node (node (lf 22541666164743) (lf 3691421747) (lf 122609976598687) (lf 3178861)) (node (lf 99516071190675) (lf 106115624206496) (lf 16712016073) (lf 138550679928886)) (node (lf 88521357615255) (lf 8560226109437932765320) (lf 16980599003) (lf 88521357615255)) (node (lf 26940786663433) (lf 121510599237829) (lf 3309867) (lf 26940786663433))) (node (node (lf 84122371432581) (lf 11363464594523139899412) (lf 13134568226422340206628) (lf 3416479)) (node (lf 100615582834835) (lf 125907840344261) (lf 16040911055) (lf 2031736)) (node (lf 88521357598865) (lf 14027432133) (lf 8255299679) (lf 88521357598865)) (node (lf 1532079) (lf 9076770979996205891734) (lf 3227973) (lf 1532079)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 14832853147) (lf 3391829)) (node (lf 82209907429036952849072140) (lf 4094124083) (lf 9076843046387410583718) (lf 125354795368476)) (node (lf 153933775577096) (lf 113812943986823) (lf 2023635) (lf 153933775577096)) (node (lf 99517413499013) (lf 14966972559) (lf 3227913) (lf 99517413499013))) (node (node (lf 2617319431) (lf 106114751783057) (lf 121510330736797) (lf 3342691)) (node (lf 46731190509587) (lf 106115691405471) (lf 128108608659625) (lf 109963242962996)) (node (lf 102815008776339) (lf 57729259970569) (lf 25233924200) (lf 102815008776339)) (node (lf 127005338443943) (lf 6107586579) (lf 3178785) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 3691405331) (lf 1859683) (lf 3359091)) (node (lf 117110136283283) (lf 12953452704) (lf 1941613) (lf 138551351017536)) (node (lf 18144022470681) (lf 181425459019852) (lf 68727732019293) (lf 18144022470681)) (node (lf 10920940892388331913224) (lf 990910679573217428) (lf 3391797) (lf 10920940892388331913224))) (node (node (lf 110512261243017) (lf 12148162708) (lf 128108474179749) (lf 3441023)) (node (lf 118208171548823) (lf 125908377247941) (lf 16040960209) (lf 118208171548823)) (node (lf 106113677893777) (lf 15906480325) (lf 1024121) (lf 106113677893777)) (node (lf 7315267629) (lf 136903762043093) (lf 3227975) (lf 7315267629)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 9224371956933029675162) (lf 3539285)) (node (lf 7674638256168252850312) (lf 33539064504349) (lf 66527500755045) (lf 125354929586206)) (node (lf 88520954929289) (lf 127008023109831) (lf 2056371) (lf 88520954929289)) (node (lf 1026915284316102788) (lf 1513254010252525640) (lf 3326223) (lf 1026915284316102788))) (node (node (lf 13355786375) (lf 11879686313) (lf 1135028616763637916) (lf 3506533)) (node (lf 29138736029701) (lf 105015911309471) (lf 136904835915945) (lf 136351522422836)) (node (lf 51131384569883) (lf 12101532530700077006856) (lf 136905708339416) (lf 51131384569883)) (node (lf 127005875364007) (lf 14698602707) (lf 3227941) (lf 127005875364007))) (node (node (lf 79791760533807327459983364) (lf 12550856883) (lf 15436906723) (lf 3375481)) (node (lf 117108257235077) (lf 55531042054213) (lf 15906676909) (lf 136352864600136)) (node (lf 35736342749201) (lf 14631420108) (lf 139105000063196) (lf 35736342749201)) (node (lf 1044931881915957412) (lf 1761367) (lf 3359031) (lf 1044931881915957412))) (node (node (lf 112710479126669) (lf 1499191) (lf 1044961022799544484) (lf 3342721)) (node (lf 100615985488019) (lf 1026937276964839556) (lf 130857723297968) (lf 100615985488019)) (node (lf 29140078370853) (lf 5436465223) (lf 3162371) (lf 29140078370853)) (node (lf 7315365933) (lf 136903762043033) (lf 3408201) (lf 7315365933)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 51132995575837) (lf 3490135)) (node (lf 10109185075051814354963) (lf 68723570810909) (lf 66527500754985) (lf 98967321215016)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 1126035161941164210) (lf 720660063086346376)) (node (lf 30239724216359) (lf 14027432081) (lf 3178773) (lf 30239724216359))) (node (node (lf 13356032135) (lf 12953460905) (lf 6376054863) (lf 3424615)) (node (lf 46731190509573) (lf 35738356260897) (lf 15638241449) (lf 117659958689846)) (node (lf 121506840682645) (lf 119310502109321) (lf 8389615707) (lf 121506840682645)) (node (lf 1035927981531652230) (lf 1531274456545771588) (lf 3457321) (lf 1035927981531652230))) (node (node (lf 110510650499207) (lf 29140480991253) (lf 59930162520133) (lf 3506553)) (node (lf 117110136348821) (lf 55531042021381) (lf 139104127590573) (lf 125358687682646)) (node (lf 35736342700049) (lf 7315529805) (lf 16980476124) (lf 35736342700049)) (node (lf 1044931881915941000) (lf 188022797295686) (lf 3522871) (lf 1044931881915941000))) (node (node (lf 43432789811215) (lf 170428463505446) (lf 57731273252903) (lf 109961363914776)) (node (lf 118208171532423) (lf 56630687899719) (lf 1007715) (lf 118208171532423)) (node (lf 55528088969221) (lf 7449731143) (lf 3252619) (lf 55528088969221)) (node (lf 11611185293) (lf 136903761928345) (lf 3195211) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2a377c2ff07b1 0xa1a141c2830a22 0x62413a428b84a2 0xf6a379c0db0de3) (w 0x199c31946f5874e 0x162c30c83de8def 0x1bee08785a10df3 0x1bf612380bb04c5)) (q (w 0x17d437fc66d0c31 0x1c0e33685d68e03 0x42c13d87058b42 0x1c2605d8707848e) (w 0x784154819f04f1 0x15fc2d985c50306 0x1c2bb857d0af2 0x144428d848a8307))) (q (q (w 0x1ec04280928e17 0x284098407b86ae 0x28637f85a0810b 0xf3a098c50707b5) (w 0x9ea386c5570a2a 0xe9c1e0470f848e 0x19ae336866a8e23 0xfa2389c3a707b9)) (q (w 0xf421f1c3e30a1e 0x98a1f4c0e105d6 0x1c56283829b0166 0x1ae635c84d30d65) (w 0x7a238bc50b0aad 0x49238cc2af056a 0x1144240471b82d2 0x1c7e1ff86d08e3b)))) (q (q (q (w 0x1c8e34087218dce 0x1c9630c866d0c19 0xf0a393c1690d29 0x1ca61d383d90e4a) (w 0x193e2c5864f0a11 0x1cae36883fb0db5 0x1cb636883f50db9 0x1cbe320864d0c39)) (q (w 0x14e2398c7030b99 0x140c2344733899a 0x1cde333860e8e6b 0x19fc34184c10d0d) (w 0x1ce626984728d0f 0xf9a39dc4c508e5 0x196c308473d8622 0x1cfe17283cc8c23))) (q (q (w 0x1b8a3a0c31307c5 0x131c29c4743892e 0x1d1e288826e8e8b 0x1ada3a4c23503d1) (w 0xf5235bc6af07fe 0x8fc167474b85ca 0x1d3e2eb82788e9b 0x15723a8c24704c9)) (q (w 0x157a3a9c419099e 0x145c2ac475589a6 0x171c31486048eaf 0xa223acc1e1069e) (w 0x149429a475b8362 0x1d7e12a826e8ebb 0x8fc1644761819e 0x1d96189800e8ec7))))) (q (q (q (q (w 0x17260f085850b91 0x7a23b3c50508d1 0x10c41e747698a92 0xd241b3834a8ed7) (w 0x1dbe0fd81e88edb 0x157a3b8c6670b9d 0x10ce219877389b2 0x1dd630a862b0ba5)) (q (w 0x1de61e1877784ca 0x1dee31a864d0c25 0x18523bec4690786 0x8fc0ef46158c56) (w 0x1e060b686ca8eff 0x19623c1c4cf0abd 0x1e1e1e187858e6e 0x18c43c4c66d0c75))) (q (q (w 0x1e3626984f48f17 0x1e3e287851d0511 0x156a3c5c78b0909 0x171c0f047918832) (w 0x12e40da81dc8b8f 0x1e4e1c584ec8973 0x173c13d85870bb1 0x9ba3cac751048e)) (q (w 0x8fc0ee479784a2 0x5b416747998996 0x1d2e217874a8f37 0x14da3cec2e908ed) (w 0x19542be453787f2 0x1e8600385c50f3f 0xd3c003879f0c01 0x1e8e12382608f3f)))) (q (q (q (w 0x9c23d2c6550c01 0x148429947a784a2 0x183c33385f68f53 0x1eb612382788f57) (w 0x160a3d7c17d08d1 0x140c23245838b0a 0x183c31983bf0b0b 0x18ac30f45878b0e)) (q (w 0x1d7a3d8c5dd0c67 0x5f40e4475f8196 0x1ed612b81e88f67 0xb2a3dbc2a50f59) (w 0xb5c36447b9855a 0xfbc29846cd8d9a 0x1ef63d883de8f77 0x17ea3dfc7b104f9))) (q (q (w 0x16242d445fb8c56 0x1f060b282ce8b53 0x19a23e1c2d7077d 0x15f400346118c22) (w 0x162c3a7457d8afe 0x85410782c88aff 0x99428383c08cd3 0x1f161ca84f48e9f)) (q (w 0x13dc27d836b09c1 0x15425383328f8f 0x1abc16b86b28f93 0x6dc3da82868f97) (w 0x1f36128826c8f6b 0x177a2e0c5890b81 0x6bc0f445df8b12 0x1f4605d87508f9f)))))) (q (q (q (q (q (w 0x7822c4c5890ba9 0x6443e645d58f42 0x17162e281e08f43 0xd3a3e9c14d0221) (w 0x4b420b46018c02 0x173c33385a2825b 0x1f5637b85f68b9f 0x9ba3ebc6f70b79)) (q (w 0x2ec13247d9804e 0x1f7615587088fb7 0x16942fcc64d0bf1 0x1eae3d583c28fbf) (w 0x11d23f0c24504e5 0x1c1408747e389be 0x1f9e39b85a28fcb 0x15de2bc8577000d))) (q (q (w 0x16fa2bcc2ab04fd 0x1fa62d285bf8c9a 0xe9c08580a107b9 0x1fb63df83dc8fd7) (w 0x1f6a3f7c2b30595 0x1f9c08547f18b12 0xf023fac3c10fe7 0x5ac16347f78fce)) (q (w 0x1fe612b8292858f 0x9923fdc3a70fe9 0x1ffe08887fd8b9e 0x72a400c2f108ed) (w 0x9f2401c17d094e 0x43a2c5c58b0bae 0xbc41ea47df8fbe 0x201e02a8802900b)))) (q (q (q (w 0x16ea404c3fd0a61 0x175e2eb880b8cda 0x2036233877b0781 0xf72407c3b107c9) (w 0x98a3d8c2810f62 0x19b431848118e62 0x99428284668cdb 0x205615587b09027)) (q (w 0x15b240bc1fb032d 0xf7a27fc48109fe 0x120240cc2ff0886 0x1c4240dc3dd0a06) (w 0x11b4136481d8842 0x14d428585110ab2 0x12ec299446d8a72 0x145c0fd826c903f))) (q (q (w 0xf02410c1fd0ab2 0x196c33748238842 0x14842588532904b 0x2c0048102904f) (w 0x9443ec87cc8017 0xb5c39a83c28fb3 0x1bd439283c09053 0x20b616884789057)) (q (w 0x422417c23b059d 0x1b341e147f78fee 0x94c0cb826c8d9b 0x199c31e483183ca) (w 0xf401f82889067 0x1f563ea8332906b 0x14e241bc5030909 0x1c0419948398962))))) (q (q (q (q (w 0x1c4439283dc8e03 0xa02388c3a705fe 0x19bc2ed856d0a02 0x18fc320865b0c9a) (w 0x18ac32184848503 0x7a2280c61f0a0a 0xb3c11d82310f72 0xf7428087b08c3f)) (q (w 0xa0614084828a03 0x18da2aac6110aa9 0x1dec23246118c56 0x19be26785588cb7) (w 0x18fe2b688250c7d 0xb2c167823b0e31 0x190632686408f63 0x18ea307c8330c1d))) (q (q (w 0x193431a463b9016 0xb3c11c87188c6b 0x145c137464d8596 0x106405387b98ab6) (w 0x11aa405c3bf0786 0x9bc0ba85170cde 0x6dc142466f84ea 0x20ce41b83dc904b)) (q (w 0x9d241bc2ad03d1 0x1b5241dc01d003e 0x156241ec4a9093e 0x19b430c483f89a6) (w 0xbfc16b83dd08d2 0x8443b7461988a2 0x9bc13a82530cdb 0x3641e8476f859e)))) (q (q (q (w 0x210e28d826c9083 0x2102422c51b04e1 0x160c00348478762 0x21260c982708b07) (w 0x2092425c4510905 0x1eac19948258a52 0x213622884848f57 0x8042af484f85fe)) (q (w 0x184630885a690a3 0xe601a80390121 0x1222048c0c11045 0xe9c415485388aa) (w 0x49c01083d09057 0x16b242ac50f01ae 0x1e942f345ad8bc6 0xb2a3d2c2e3069e))) (q (q (w 0x954082476f8ede 0x7fc0cb410584a2 0x14941454025804a 0x1eee29187ba83ff) (w 0x211a42bc5250a65 0x344137484787e2 0x12e603284b890b3 0x1ed2427c499109d)) (q (w 0x5ac32647b58a52 0x16062c080068c9b 0x27a003c57b000d 0x167404f457b8b36) (w 0x7862e181e0813f 0xd3a2cdc5fd069d 0x180c1a7459d8bfe 0x17f6302834e8b87))))))) (q (q (q (q (q (q (w 0x114a1a7c607069d 0x18b422945ff8c5e 0x180e328850888a7 0x180a284c6530a11) (w 0x18ac2d346038cce 0x16ae31585aa8b4f 0x16622bdc62b0af5 0x178c04f45998bc6)) (q (w 0x78633181e0813f 0x16d22cdc6630b35 0x199400345b58cca 0x1676332859c800f) (w 0x16da2c7c6550b1d 0x19542f345b78caa 0x179e32a85ee8bc7 0x170a2f4c64b0bd1))) (q (q (w 0x18a42f545c38c96 0x17be31485f08bd7 0x17f22c0c6290b01 0x17842cb45f18c52) (w 0x16e62f085b88b2f 0x16c22c8c5e10b21 0x1ed414145b18bc2 0x1ee004807a8bc3)) (q (w 0x204a2fec4990c31 0x5f4235460582fa 0x12a425286d28c0f 0x12f4174834c8c33) (w 0x18ae294848e8c53 0x177c13d462d8366 0x192e155870e8c5f 0x1d62328c7870a5d)))) (q (q (q (w 0x119c23481ef06c6 0x1abc25186b28ca7 0x8bc11c88368cab 0x9b2117c2cf0596) (w 0x20c41298239804e 0x208410881e90cc7 0x19963b782cf0596 0x1e7a333c5e505c1)) (q (w 0xf123c3c3ab0752 0x1f9c1e247b5816a 0x5d423447e78222 0xefc053850304ea) (w 0x204e39b86f7078a 0x157c2ad81fd0ed1 0x148c1f7853483fb 0x6840d385d48ed3))) (q (q (w 0x9c10081969043 0x156c28b826d04de 0x198c13748318abe 0x14541f3466384a6) (w 0x21760d2884a90b7 0x2961dc80f90149 0x1e0a42fc24f04f5 0x141c13d48618832)) (q (w 0x168439b87030782 0x156a431c10b0b46 0x29c08548658a92 0x21a60d2848490cf) (w 0x21ae21880df079d 0xcda39fc42d0e7d 0x9f2436c05505ae 0x3fc3a0486f8346))))) (q (q (q (q (w 0x21c615082cc8e83 0x1342439c44707c5 0xb3243ac59b0c8e 0x7842e548778e32) (w 0xa9c13c48798452 0x149c18883e090f7 0x21fe0f784d090fb 0xf9243dc24d10f5)) (q (w 0x1f82440c3b107da 0x141424247e182ea 0x824103827e9107 0x221e1048278910b) (w 0x82e10582071095 0x119c444c6350cb9 0x9d2445c4510a5e 0xe04240488d82ea))) (q (q (w 0x9b401381968703 0x14ba447c2510f2e 0x16a433048918cb2 0x225622884649127) (w 0x225e0e5819d0511 0x72c2df865d0a5d 0xd841b2846a8cbb 0x2ac05484249133)) (q (w 0x18042e1857d0c4a 0x109626d87188153 0x226e13985170ab5 0x119244ec78308c9) (w 0xc44244436586ca 0x22861d08346913f 0x65a451c02b001d 0x540e548a589b6)))) (q (q (q (w 0x229e2d3810a802b 0x73a145c52b0515 0x7a2454c1110fd2 0x16a408548ab8462) (w 0x29c456c52f0cc2 0xd6c1af8586915f 0xd7e053888c86b7 0xe6c0a5813d0129)) (q (w 0x3fc0418357088e 0xb3421284fc8107 0x87c11185c6827b 0x13a40db848a8297) (w 0x87e15882c8836f 0xefa446c2b30591 0x1f5c0e548b18752 0x1f5e22881a508d2))) (q (q (w 0xb1a3f2c7e504fd 0x5ac09e42c78486 0x121209ec2430742 0x114424d885d06fe) (w 0xec443e437f834a 0x1c142bc48b387da 0x85c0f44579821e 0x144c2a4848f0912)) (q (w 0x123e2af855b09b6 0x15b2382c2a110c5 0xe741ab48b589c6 0xdb417a48b78732) (w 0x156245cc3cf07a2 0x184408848bb8a92 0x16fc16181cc8c23 0x1fa40e542c38b4a)))))) (q (q (q (q (q (w 0x136c2ac48bd8222 0x10b43b948bf83d2 0x23062ef86448ee7 0x1f922bfc57f0b75) (w 0x1fa408742a38546 0x8ec45547e9839a 0x230e09f80e49157 0x1192462c16f059d)) (q (w 0x90c16748c78dee 0x232e18583569193 0xfa2466c0cf001d 0x841a148cf8762) (w 0xbdc1a140218696 0x234e06783d091a3 0x14c211cc23904dd 0x23561f98523098e))) (q (q (w 0x14da46bc3b9001d 0xfe429c4537898e 0x236e1e5827291b3 0x9b246ec4c70801) (w 0x14442ac8239114a 0x175c0e548a58a16 0xdec1bb84808baf 0x25c00d809486f7)) (q (w 0x148c1fb85348037 0x237e1fc8744812b 0xcca470c4d30aad 0x136c2af48e385ae) (w 0x239e033812691cb 0x1e3e07a878f07cd 0xc82474c063001d 0x3ac09248eb8712)))) (q (q (q (w 0x1ab2075c05b02ce 0xb8a0b3c6a3093a 0x11d22f2c5770bca 0xec41f346ad88aa) (w 0x23be3c4884e91db 0x6f23dac2d70f69 0x7cc43a48f18076 0xf7c397848083e7)) (q (w 0x134c38b881e91e7 0x23d639784848e2f 0x8640cb883b0125 0x23de17f83348127) (w 0x126447cc2d70ef9 0x1e2440d48fb88a2 0x196c1e1481b8dfe 0x23fe08088ec91fb))) (q (q (w 0x102e204840b0781 0x98a480c7030cad 0x229c2e94903848e 0xf3401483ce914f) (w 0x241e2008534920b 0x9d413782551145 0x2426059810a9147 0x98a485c4950a65)) (q (w 0x195c29747758eea 0x1222487c6ff121b 0x62c13a4911861a 0x227e293889e9227) (w 0x11a248ac0c104c5 0xf9a444c52f1112 0x1bdc44849178a4e 0x246e10081949233))))) (q (q (q (q (w 0x48248ec23f0f35 0x149c39e412182d2 0x247e17483d08e7b 0x1882468c02111a1) (w 0x162431c462f8c5e 0xf941c483e69243 0x248e05a87ea8713 0x24961e7836d07a1)) (q (w 0x1f22493c3fd0a69 0xf92321c6430bf6 0x177201ec3e1007a 0xec1f345ab8b56) (w 0x24ae028810e9253 0x1cfe1d883ed0e7d 0x1daa496c31907d5 0x24be1d883f101a6))) (q (q (w 0x156a498c3990699 0x103c1e749338a2a 0xc541a44415882a 0x142c28a803c926b) (w 0x50c2d5827a926f 0x36417483d48b57 0x24ee252852e9273 0x22ea49ec3b5079d)) (q (w 0xed448f48bb89a6 0x1e163c2852e927f 0x9ea4a0c4c90a71 0x14f43274943854a) (w 0xee61dc873c928b 0x14ca4a3c4c70a65 0x100429c49498992 0xe7c03b80989297)))) (q (q (q (w 0x13f41c384f680ef 0x12f417483428133 0x24e24a6c30b0732 0x1464239493987f6) (w 0x11dc48d8472929f 0x32449f491b8a32 0x18e0318124927f 0x11924a8c525103d)) (q (w 0x97c30149538ea6 0x255e1ff873292ab 0x1e3a4acc1b30511 0x1e3e2958035006e) (w 0x203a1a9c3530895 0x1494493480f8a56 0x257606c879692b7 0xa4a4afc4bb0a61))) (q (q (w 0xdbc17b412f825e 0x42a4b0c3430042 0x4c413e49638176 0xf9418e88d692cb) (w 0x9b21f2c52707c6 0x1d2246bc18b04a6 0x8b40ee47498456 0x14a41424967835e)) (q (w 0xa41e582f692d3 0xbfc0e183328797 0xaa43ac496b909e 0x1154316496d854e) (w 0x2c4061858292df 0x1c0c098827a92e3 0x53c48449738dfe 0x25be257896e9213)))))))) (q (q (q (q (q (q (q (w 0xf724bac5130ab1 0x177c37f827d0066 0x17f24bbc6610cae 0x1cbc1ef45fd874e) (w 0x21224bcc2ff109e 0x14944a4484981aa 0x25f6080875a92f7 0x442467c3ed119d)) (q (w 0x1e141e048939126 0x25fe381890c8f0b 0xf6a4c0c50b107d 0x6443f147bf8f7e) (w 0x260e0b482ca8fc7 0x21da4c2c36f05e5 0x564088487782d2 0x8fc25a81dc930f))) (q (q (w 0x262e1fe85389313 0x156a4c6c5df04f9 0x3a41dc498f8862 0x13f41c384ec8773) (w 0xac179499189ee 0x1f4e02187d29327 0xf2a39ec3f50e79 0xfec49f43cb86da)) (q (w 0xee61fa83b8927f 0x23fa426c4971099 0x14ac4be48ff8a56 0x259e25a896692fb) (w 0x222a4a6c3ed1299 0x129c436488b892e 0x1f5e24d87d690db 0x1132041c1630105)))) (q (q (q (w 0x1242224c44906aa 0x2172226c48d0a1a 0xd741ad448d8936 0x12460c387cc86b7) (w 0x2176004800d1185 0x1ee23d7c4510f5d 0x59a461c43101be 0x25541e14167907a)) (q (w 0x694123898c907b 0x8342bf81c892ab 0x12340d2849b0416 0x91c2c585ba8417) (w 0xeac284420d834a 0x21fc2c082e10a7e 0x194c009832b06c6 0x255431c846908ce))) (q (q (w 0x8340e581c90062 0x171c0f085eb0c8e 0x69424d848506fe 0x5f4123820b08a2) (w 0x15141d7850883c3 0xb843c385088417 0x180443a85e30a82 0xea4333420d86c6)) (q (w 0x151410585090aee 0xd8c0f781e1041a 0x18e423484670656 0xc40e4837f12aa) (w 0x69424d84850396 0x17fc327420b88a2 0xb860c08264841b 0xd8e26d823d09f9))))) (q (q (q (q (w 0xdfe2a3842b0ab5 0x10d21d7c60f109d 0x11a2284c35106aa 0x1e242fc863512d6) (w 0xe9c3e1860d0c26 0xdbc2af453f88a2 0x3643a385348a83 0x1bfc4b2454587fa)) (q (w 0xdb44c9457f8e06 0x1c5c23984750b17 0x248423445e389a6 0x28437a45eb84ca) (w 0xa3c13c40a18216 0x11bc17a428d851a 0xbfc240428f8056 0x1b9424686a888df))) (q (q (w 0x114423744818d82 0x14bc480827a88df 0x183e17f83dc8bff 0x191e42788c104f9) (w 0x9f2333c0e11199 0x167c062487f849e 0x7ac0c240c58aee 0x167e06a88e6830b)) (q (w 0x15fe49d857f0cad 0x9ba466c90f0de9 0x36437848e781b2 0x119c22886e48de3) (w 0x186c26786f712ce 0xbe437483df0ab2 0x86402084430ade 0xb3c08c81ad0dc6)))) (q (q (q (w 0x18443b86950592 0x128c007874903d2 0x9541298175030e 0x9bc13a86e30a2e) (w 0x1b4437880d91226 0x1b9c1f886dd07f6 0x464141487787fa 0x1ba2480c2b10356)) (q (w 0x36413a490f8ade 0x228c42381049243 0x48c0b4803b04de 0x21dc06c81d1024e) (w 0x1843cc403b9242 0x24941e8800f05ea 0x364137851d04aa 0x24840c588770de2))) (q (q (w 0x1bdc302403b8076 0x14bc33086590b12 0x17cc18441058176 0x10fc3ac41d18b06) (w 0x103422546f18876 0x16362bb858c90ef 0x120a47cc45111f1 0xdb42a044838a0a)) (q (w 0x157c2a3843486db 0x5f413245418ab2 0x77400f81d69243 0x1f563ea846492ab) (w 0x2452407c0f5101d 0xb4c3cf49158536 0x2566294895892cb 0xa4e289851b0525)))))) (q (q (q (q (q (w 0x19642c487370e9d 0xdc18f474f8cc2 0x25ae4bf870e863f 0x9b24bfc33b08e5) (w 0x179c184498d82ea 0x6943d649938c02 0x265e0d2827e932b 0x4324ccc153021d)) (q (w 0x6942bf499b8b52 0xa9c0fb81e08aff 0x1dc4123899504c2 0x119c2dd87890e06) (w 0x11440be85bd0dee 0x23c414341e18936 0x7840e445bb850a 0x9f428383dc8b7b))) (q (q (w 0x3a4064812291e3 0x7c40fb8466933b 0x6940be85bc83e3 0x92c41045bd8936) (w 0x163402b48218492 0x20ce18388328b1b 0x265a441c88304f1 0x9b24cfc6610bbe)) (q (w 0xfc49449a18a22 0xfe01f83209253 0x492190c4a10a7d 0x5f4130405b80b6) (w 0x269616b83c29347 0x106e16b841b1161 0x88e0bc8223039d 0x22c60bf82df08d1)))) (q (q (q (w 0x21360d383071099 0x15f24d3c055066d 0x23c24d4c5c50346 0x2012017c031005e) (w 0xb5c39a480581ba 0x7660cd81d88e6b 0x732478c0470219 0xc2401889ab8066)) (q (w 0x160c18383dc935b 0xb741b283be935f 0x1bd4182838086cb 0x26c60af80588703) (w 0x1bfc2be83810c01 0x189421143818f12 0x1bfc1ee45c38b86 0xd224d9c3a70cae))) (q (q (w 0x11c4d544038806 0x2a24d5c58307ba 0x1f0c180835b0812 0x196439b83a710da) (w 0xdf405c865f0bf6 0xd3c20d83088153 0xefa20dc5830be6 0x21fc3cf45f385ba)) (q (w 0xb7c0178993034a 0x434205836105ae 0x16a42ef83c10786 0xdf432c87370cc2) (w 0x1bfc37a83a707ba 0x106a017c52f0cae 0x74443680a906b6 0x197c2fd86590e6e))))) (q (q (q (q (w 0x2a605580b906fa 0x3921adc98d1115 0x1b043cb87cd004e 0xeec2a684230266) (w 0x106e2b784228267 0x4cc20d88230dd1 0xf741be859b0c46 0xf0420583810136)) (q (w 0x213446686ff020e 0xd9445886570f12 0x196439b86f708a2 0xe0204dc3a70a5e) (w 0xd9404d80ab0876 0xe9c228884d1162 0x1e2432c86f70e6e 0x26e466852f0cae))) (q (q (w 0x26cc311837d0b35 0xf0c1b0840b0846 0x196439b83a70782 0xe0647885828267) (w 0x17b41ee80050611 0x21361a7859d0702 0x2134436c37d07b9 0x195c37f86610b52)) (q (w 0xb5c1e083610816 0x1cdc1d383c305be 0x72a426c52f0cb2 0x11c1ee88f18066) (w 0x263405483dc931b 0x1bfc33085c1074e 0x26c426835f0cae 0x123204dc52f119a)))) (q (q (q (w 0x1bd43c4899f0ad6 0xd7e29786570dfe 0x5e410483650de1 0x9fc282824d039a) (w 0x68c4bb8047131a 0x17042ef835f0152 0x196437b87370cc2 0x1bd41d383dd005e)) (q (w 0x26c29786570dfe 0x874167402f8d52 0x5341674047839e 0x15402587a48137) (w 0xd841ee810d06fa 0xe9c1e083c30816 0x1cdc33085a9005e 0x14bc32b86ff0cb2))) (q (q (w 0x15cc36540a9919a 0xd7e0b286948413 0x26ac2c181851319 0x1d5437445b98b72) (w 0x267e3cb86c0909b 0x263220dc6270835 0x19842e089770fc2 0x120a3f0c6570dfe)) (q (w 0x69413f827d0ad6 0x177c4cf87e103a2 0x1bfc1ee837d0f12 0xe9c29786610cae) (w 0x269c1ae841a8907 0x17ec1de84090906 0x16e405a80a70cbe 0x195c37f80b90156))))))) (q (q (q (q (q (q (w 0x97429786610b82 0x10ec1a7435d874e 0xd741df848305a6 0xdf405386590e6e) (w 0x2e405585b907ba 0x19842e086570dfe 0xd761d3825d0a5e 0x6160e581850399)) (q (w 0x2a220dc7970d85 0xbe01788cd06ba 0xdf4009832b0f49 0x102c054c3dd021a) (w 0xf041e183610dea 0xbc354432b874e 0x5f42a98268805f 0x7dc268435d820a))) (q (q (w 0x2ec35841f784d2 0x102c37f80a88907 0xe9c1e083c306c2 0xe0432484d08153) (w 0x1f6c134824b03e2 0x1ac4082817d08be 0xf0c1b086f70b12 0x1cdc05483a70782)) (q (w 0x195c33085a90cb2 0xd7435841058a5e 0xe9c1e080a9020a 0x1cdc33085890b52) (w 0xbc29786570cb2 0xbe0178483119a 0xbc05c804b0219 0xbe29786610b52)))) (q (q (q (w 0x4ca025c0311361 0x5641258451128a 0xc402c85830612 0x179c1ee810d115a) (w 0x10fc1a786010b22 0x195c37f86610b52 0xb7c20583c106c2 0xe9c05d83c305ae)) (q (w 0x16629786590e6e 0x1e5a054c02f0d51 0xbec3cf410581a2 0x2134371413385b2) (w 0x6843ac41f18832 0x107c3cf435d860a 0x5205fc0bf083a 0x23c02b40158022))) (q (q (w 0x88611085c480af 0xe060bb829904d1 0x7de0be81f70c09 0x23e0e7808f0b19) (w 0x60a0fac1ed03ea 0x1b8a0c1c24702ee 0x5f40c1445f8eaa 0x17a417d82e28307)) (q (w 0x108c31186250b36 0x89411042e386c2 0x134c25e847a8443 0x81c2c681ca844b) (w 0x81e2be85c50442 0x8a217dc99f0d61 0x8a61cb808d811a 0x11ee0e4819f0b89))))) (q (q (q (q (w 0xf041e183610bc9 0x30c0bd875089a3 0xa540a5847a82f7 0x52e12382610532) (w 0x81a114c0710451 0x232103c1ed051a 0x7da046c08f038e 0x92c2c181f78c92)) (q (w 0xc04099429585be 0xe9c1ee813385a6 0x23c214cc43d0162 0x225a21ec3dd0062) (w 0xd5c1cc83470086 0xf7417c855d0856 0x5d428685130a36 0x134c25e822508e6))) (q (q (w 0x1a3434a86d101da 0xb4c34086c10dc6 0x89616883a706b2 0xd661a788990be5) (w 0x11e20f8c1f10781 0x10f40ba847b92ea 0x1b8c269834f12e2 0xefc11282d1074e)) (q (w 0x3041d3845f0832 0x10ec21f81f10dd2 0x89637f83a70886 0xf0c13288990529) (w 0xd6214ac17d0782 0xa544b8843b087e 0xe9c112817d087a 0x16242e088cd0152)))) (q (q (q (w 0x196437b87370cc2 0x89629786570dfe 0x60a14ac2e307b9 0x197c14b81370af6) (w 0x98c4bb817b0bbe 0x1cdc1d383c1048e 0x19842c487510cb2 0xf0c20582950a5e)) (q (w 0x1bfc32c87370782 0x195c330858902f6 0x74209bc3a70a5e 0xf740c1c27d034a) (w 0x91c1d384410532 0x15a410642638162 0x83613e827b034a 0x4dc4b886570bbe))) (q (q (w 0x91c4bb8661119a 0x4de11283a70a5e 0x1c404781c70451 0x172c2c9839703ea) (w 0x5f40cf80810aee 0xb5c16e80070b2a 0x23e2bb85af02c2 0x81e0be82070f65)) (q (w 0xb5c103860b011d 0x7d4038808c811f 0x67c04783790706 0xb741318161040e) (w 0x3040be86ff05ae 0x172c2d7859312e2 0x108a038c0b10aee 0xefa046c8990812)))))) (q (q (q (q (q (w 0x5f41d3808d00e2 0x52c4b886270182 0x98405885810afa 0x25dc09b817d0ea2) (w 0xe9c112824702f6 0x177c32b88cd0152 0x19842cc85890b82 0x14bc32c86f70e6e)) (q (w 0x69424340718ade 0x196439b81f0811b 0x1ac2047c3a70a5e 0x4de36080a98f9a) (w 0x21b43d2830107b9 0x144c23940018002 0x2fe05780be8297 0x23c03880a705f5))) (q (q (w 0x5ee2b4864e811f 0x217a0f8c4ab08e5 0xf720bdc24f02f6 0x5ec2c182d90612) (w 0x10fc37f83a708a6 0x6400981ca83eb 0x7d2103c87f0b06 0xd3c2f68207034a)) (q (w 0xe9c00085f10b3a 0x17042ef843f0dfe 0xd8420586570cc2 0x1cdc1d383c10786) (w 0x742000c52f0cb2 0x6120fac0170266 0x8a60d182258062 0x1c0d1822507b9)))) (q (q (q (w 0xb4c18442258b6a 0x7c622a81f0849f 0x221411081eb10f1 0x8a44d6824d0b6e) (w 0x7d40998977087a 0x177c1d382250bda 0x195c37f86610b82 0x93c2f84133802e)) (q (w 0x140bd84530bde 0x177c32b83a70266 0x421f843b0cc2 0x106422f41338a5e) (w 0x14bc32c8737077e 0x21ec11041eb874e 0x71e2be858d038e 0xe9c0f5813307b9))) (q (q (w 0x23c29786570dfe 0x23342a6857300e2 0x15ac04641338382 0x9cc122818304f2) (w 0xb4c0e381c902ea 0x10fc21d80a7069e 0x15dc2d98185040e 0x195c37f87891066)) (q (w 0x4cc0d285df10fe 0x23340388001002e 0x14bc33085c1005e 0x1ac40e0854d011e) (w 0x3120c1c1c100e2 0x60c1df8015017e 0x4cc0d2887f1066 0x23341d38001087e))))) (q (q (q (q (w 0x17042ef802f00e2 0x1bfc32c87370cc2 0x23c29786570f12 0x1a02000c1c10a9a) (w 0x5b4346408f8e4e 0x6000890e818b 0x7e41cb8057039d 0x2040bc888b0ca6)) (q (w 0x150c42581a106ba 0x11440b086030ace 0x163c2cb85b10c12 0x18041a7859b1326) (w 0xf741be84430876 0x1e241e080af013a 0x166439b86f70dfe 0x198432c86570b82))) (q (q (w 0xbc1d380050a5e 0xb5c16f81c1119a 0x4da017c00105ba 0x18042be843d02ea) (w 0xb74017843b087e 0x70403888cd05be 0x1bfc33085c10002 0xefc1d3852f0cae)) (q (w 0xe9c29786590e6e 0xdf421d8992805f 0x1443f83dd034a 0xaa43784005874e) (w 0x10f4126827f02f2 0x18042be89770346 0xb74002843b087e 0x1bfc3e183bf05be)))) (q (q (q (w 0x195c2ef85c10e6e 0xbc49d86610cb2 0x1600088cd074e 0x422c8831121d) (w 0x1ac40e080050832 0x62b981c100e2 0x1e12002c129013d 0x1c94307402f8176)) (q (w 0x1c61af868c80af 0x1ac4040c0c10189 0xb2c1568748813b 0x1144233409f859e) (w 0xc601883dc818b 0x11a2094c4830d01 0x8dc0f4413388a2 0x53c4564137845a))) (q (q (w 0xae415b81e882c3 0x61626c85588307 0x1b8a0d0c065068d 0x120d1c6e512de) (w 0x87c41b40058496 0x124411f81eb8592 0x146c25a862c83eb 0x435441f992b2)) (q (w 0x896038876e8443 0x89405a808f0edd 0x23a112c6cb014e 0x8943a6814d115a) (w 0x1ac436582210886 0x133c4064221919a 0x1d240ef42258832 0x8a60c588d7098a))))))))) (q (q (q (q (q (q (q (q (w 0x110c39387b10d29 0xb3c11a8718845b 0xac441b42359306 0x6b403081d4846f) (w 0x93616c896483ab 0x3de07b80fd001d 0x1bdc39b845106c9 0x8862b9822081fb)) (q (w 0x15cc36587270c3d 0x974094424f8886 0xe9c139c65104c7 0x93c36042958442) (w 0x1f0214ac295049f 0x1641954299847e 0x16a41de82210002 0x1bfc32c87370cc2))) (q (q (w 0xa54340852f0cae 0xbc3404059849e 0x93c1d3822100b2 0xbfc38083d880b3) (w 0x183437f86f4849f 0x1b2c30f809d0786 0x88412e83a70ae6 0xe9c13986c100b2)) (q (w 0x134c0a542738442 0x187a0a5c8e1097e 0x8040f4429582da 0x6ac164855f055a) (w 0x1bc265879903be 0x52c37182d70da2 0x15cc37486cb047e 0x9cc16884190ade)))) (q (q (q (w 0xbe417f81a28357 0x68e16b83a707b2 0x132c20187d30c3d 0x15cc34086cb0da2) (w 0x1bfc1ec82f90346 0x14bc33086570b52 0xe9c1eb83bb0356 0xef416880590a5a)) (q (w 0x13b20d1c6c104e6 0x27441541ab8732 0x9742b986cb0c3e 0x1a040d180590442) (w 0xe9c11081a3005e 0x600086a90d82 0x177c123856504f5 0x4110852f0cc2))) (q (q (w 0xbe45582cc8003 0x1552000c0011199 0x1660488421053e 0x68e307872f109d) (w 0x88634680b50d01 0x772139c24d0785 0x1cdc13942b9863e 0xb4e25b87a884e7)) (q (w 0xf0a16cc4e90915 0xf72180c3a70fe6 0xb742e1430991ea 0xe9c02b87c2863f) (w 0x169c319832a80af 0xd662ec85dd0e6e 0xd7626984bf08e9 0x202a1b2c0d104e9))))) (q (q (q (q (w 0x1f121bcc66f0ef6 0xbfc237833109c6 0xe5e2ec827a8707 0x42c086804b07b9) (w 0x1882025c5a70c66 0x56c18044039336 0x5ec2c1440b816a 0x1684183834f0e06)) (q (w 0x1fac3fa8409087e 0xe9c0ad80a10216 0x11d401489848847 0x1444138802988ee) (w 0x6a4280443d8a1a 0xe640d04441860e 0x177442f41a1861e 0xf72229c5830096))) (q (q (w 0x29c112445f85f2 0x11442ac855b02ea 0x89628589a10e8e 0x1b8c16985330dca) (w 0x156c2858532890f 0x144426685328917 0x1fda25bc18b04e2 0x32c346842102b2)) (q (w 0x1ac036800f0cf2 0x1b2c114804300ca 0x8a605383a70dd2 0xefa2a1c65b077d) (w 0x177413f455392a6 0x248c02584530066 0xd3c2e1859102b6 0xe9c16e82df077a)))) (q (q (q (w 0xce019827e8097 0x18cc320867109fd 0x10fc27283d90c3a 0x25ec360434f860a) (w 0xf6600086e7077b 0x14ca229c0010dcd 0x10f6261818b087a 0x150a272c551118d)) (q (w 0xb5c2288383099e 0x184c2fc860d0f12 0x10d227fc3a70f86 0x210c0144543881a) (w 0x15c437445519226 0x1396272861a8aab 0x1b8a025c43b0095 0xb4c1d386e5044a))) (q (q (w 0x62c1ae42259292 0x252428682250abb 0x1002112c4530aaa 0x10843464567899a) (w 0x10f442c86e309fe 0x1c7c1ff86e50dd2 0x14cc28882d30776 0x1fd227fc4c90a72)) (q (w 0x674140456982b2 0x1f1c03284e30f32 0x61c00782a10886 0x26843af82c90d2a) (w 0x14cc28887c10472 0x114422c823f0992 0x19e2140c2d30dca 0x1a542b4c64d0ad2)))))) (q (q (q (q (q (w 0x884210882b0886 0x10041d382810d1a 0x1ba429c83bb07ae 0x12da140c6810992) (w 0x100414086e30452 0x14e427f86810d96 0xf641eb83bb0992 0x121a114c22508a6)) (q (w 0x13244a4850b107e 0x8a622983a70452 0x5cc192806d1141 0xf2c21a871906aa) (w 0x4fc1b884db10ba 0xb242ac8747107e 0x122c200850b059e 0x25044a486cb047e))) (q (q (w 0x1ac2140c2d30992 0x139430742298452 0xdc61d3845100ae 0x13f20dfc669037d) (w 0x137c38c43d992fe 0x20f221ac5590596 0x183c2fe861b0e6e 0x121e22882d7074e)) (q (w 0x180c1e1825f08d1 0xae212fc7370dee 0x95c385838b026e 0x7e60d9895903f2) (w 0xd241a683850649 0x169c30a832a8573 0xcae2e685d30dfe 0x143423b44698dfa)))) (q (q (q (w 0x139641a800e896f 0x1192230c4610785 0xb5c24380570a9e 0x183c30d86f708a2) (w 0xe7427e4057874e 0x11a605d846889ff 0xe0a2a7c5710d95 0x153c37443838992)) (q (w 0x15de39189408ad7 0xb3a2bdc2d30dc9 0x15ea2c1c25d013a 0x2504229405780ae) (w 0x8a400080570e46 0x26c4b1405788a6 0x91c1d3864f0b42 0x11444bd86c10a7a))) (q (q (w 0x15ac11f82d30dca 0x15e114805708a6 0x162423a817504cd 0xa7c02c8617099e) (w 0x1e6c34640598122 0x99e11f85828137 0x99c3cd80590d19 0xe9c34086c1048e)) (q (w 0x14cc286897b047e 0x8a4371853d0992 0x16602b84530ad6 0xa8415580710595) (w 0x11a41ac829f0e1e 0x114c2b5897b0d82 0x8a402c80bb00ae 0xa840a682ca80af))))) (q (q (q (q (w 0x15e02b86e880b3 0x99e18383050f3d 0x99426880190785 0xf02234c7710e6e) (w 0x1cdc48a83c3063e 0x64171431f8ee2 0x9941e183c107ba 0x1dc439b8633122a)) (q (w 0xe9c13d85d90bba 0x18bc37a4019848e 0x186c018810c85c7 0xc7c1cb40318b46) (w 0xe9c21f843b054a 0xc1c3f6431f848e 0x91c4a141a98352 0xe5e26d81e8860f))) (q (q (w 0x5a411a44d18abe 0x10ec1528018846b 0x1e6c11581fc8033 0x22ec09b809883fb) (w 0x1bf204cc4bf09a6 0xb8c15f86210b12 0x91c05d80a10dea 0x8fc26d81ea826f)) (q (w 0x6618f801883d7 0x1774319860f0af5 0x25ec36083a7060e 0x42bb84530452) (w 0x8ae11480bb08a6 0x15c2a680190451 0x91c15282e30456 0x15e2298229077a)))) (q (q (q (w 0x154a00cc019026d 0x186c29d87370dee 0xb5c1d3860f090e 0x14ec2a9413788a2) (w 0x8ae39b86f704be 0x17dc31e84cf0705 0x114416b822b11fa 0x14b42bb422b874e)) (q (w 0x1074002827284bf 0x11041a786210c36 0x1a5415587130e22 0xe9c34682350182) (w 0x1a0436582ff0452 0x1b2a002c3bd04be 0x1b943408005123a 0x1334366400585a6))) (q (q (w 0x5d40ed82cb0986 0x4343e8819d0086 0x16a42c4873704fa 0x188430d82a10bbe) (w 0x2841ed82e3029a 0x76e12380bb074e 0x97e42b85670eb9 0x9ce0ac864d0cf1)) (q (w 0x1a343c880bb0ad1 0xa6422183a70d2a 0x110c299850b0d2a 0xafc26686d0857f) (w 0x1fac02c870e857f 0xafc11582ff06b2 0x76c36582290176 0xb4c3728229000a))))))) (q (q (q (q (q (q (w 0x16412f86c080b3 0xeec1eb8005020e 0x1661ff8744800b 0xb7c0edc7890415) (w 0x78413285eb0b9a 0x8ae123817d08a2 0x72c10588c1038d 0x91c0be85bd03c2)) (q (w 0xd843d241c7834a 0x11a41e083c30006 0x1764182843b0e6e 0x6a413e87ed0f7e) (w 0x69412383a70456 0x73410e809a8007 0x10c13e85db0b7e 0x71c343809d024e))) (q (q (w 0x30406180b10352 0x1aa40d28003014e 0x14b41d387230a72 0xe123825d000a) (w 0x1fb204dc981103d 0xc17f86a9034a 0xe1238005074e 0xc058c8270dc9)) (q (w 0x49e3bb83c08007 0x1b2a0d4c5210dc9 0xeec46e40038006 0x71e299853507ae) (w 0x23e20e6c67d0a4a 0x1494362425f82fa 0xf6a182c5330f52 0x12ec375431f8dfe)))) (q (q (q (w 0x12c437243618962 0x1b0a182c003060a 0x14943604383907e 0x25d4416824e88d3) (w 0x1a5426f80530886 0xacc11b86790cda 0x1b8c165822f055a 0x1aa434681370f36)) (q (w 0x11a429a87210d82 0x14b41d380c1013a 0x1400181cd04ba 0x11a429a409d860a) (w 0x1b8a0e6c52d0e46 0x1aa4299825f0976 0x2740e686c10a4a 0xc00283a7060a))) (q (q (w 0x17040ed40038d96 0x5f423386390c62 0x14d204ec24708a2 0x1d120e6c52d0e42) (w 0x19fa0edc6af0d6e 0x20fc452424f928e 0x93c182c50b04bf 0x22940ed424f8cf6)) (q (w 0x734285883f0a5a 0x7360018005049e 0x76e33d8747120d 0x1ad4127c2d706f1) (w 0x1aaa1b0c4b106c2 0x106c34b8815034a 0x19941228169049e 0xd8417f86b104de))))) (q (q (q (q (w 0xd8640f8533074e 0xc9c35987cb0a7d 0xde422c86b886f3 0x156c34f86b50832) (w 0x142c2a687470ab2 0xeec0ed83610a42 0x241a0edc32707ae 0x19ec182832707ae)) (q (w 0x207c33286b0860b 0x1ad21b0c5350236 0x1acc3e5869f0a7e 0x106441f8327114a) (w 0xd84290850b0ab6 0xeec0e681db060a 0xe3658003000a 0x71e0018107038d))) (q (q (w 0x1f420e6c5050ef9 0x17641ac877102fa 0xc1605d870f03b7 0x1f442d481c30219) (w 0x1bd419587bf0c42 0xd8605d83a7048e 0x16821bcc4030de9 0x70c2e4810d041a)) (q (w 0xaa413e87d102ee 0xc141ac832b054e 0xd8405d83a7048e 0x2ec36086e50456) (w 0x8360b5822e82ef 0x71c292852102ed 0x5de00286a90006 0x22f2115c8a50d61)))) (q (q (q (w 0x10d433c814d009e 0x20ac22186950c9a 0x9b420c80a702ea 0x1ac40d2855b04de) (w 0xaac171422f8dca 0x8bc11542a78886 0x11a429085110a16 0x5dc0e38003000a)) (q (w 0x1812001c0050d52 0x185c30985890c6a 0xa1433485ba800b 0x91c0ed827c82ef) (w 0x76e3c18604838f 0x1b2a0e3c0bb038d 0x139c22640038006 0x8be48580028457))) (q (q (w 0xf0a171c5470ab5 0x162439b87d108c6 0xe9c37a86210c36 0x126c35443058176) (w 0xcac0e287d086c3 0xb220e2c0bb038e 0x14e20e3c559084a 0x1b9424c832b8e46)) (q (w 0x148400184950a5a 0x8fc1ec4403845e 0xc9c2f143d989a6 0x100c37185390e46) (w 0xc24a852d0776 0x8ba201c22f0a1a 0xafc18241a98352 0x1ac215fc3610932)))))) (q (q (q (q (q (w 0xd8436082bf0502 0xc1eb83bb0352 0x100c083822f0a4a 0x14844c086ea8353) (w 0x7160e28382857f 0x97c285883f0d65 0x142c0e281c10a16 0x5343f541c58a4a)) (q (w 0x9f4150847f0596 0x2ec12383590e1e 0x14e41ec85e284bf 0x97c35086c306c3) (w 0xafc292850d0776 0x100c0d481c5092a 0x1aaa12fc003045e 0x1aca15fc50b107e))) (q (q (w 0xeec15f83610502 0x1434001849507ae 0x6a40e2825f020e 0x1b2c11780030806) (w 0x6a627384fa8007 0xac0e2c36d05e5 0x12ac117c47308ea 0x1fba12fc45509a6)) (q (w 0xc229428182d2 0x11cc1738540857f 0x91c15342f389a6 0xe00186e686c3) (w 0x11da179c45505e5 0x13f2176c2ed0326 0xb9c1c1c3570732 0xf6623985471156)))) (q (q (q (w 0x100e351825f0c31 0x106e35484a50dc5 0x106a212c8ab1176 0x109424a879b05e6) (w 0xc1dd84030d02 0xd8436042f3857e 0x45c0fc4361811e 0x45e0d981dd00de)) (q (w 0x8fc1eb82cf06c2 0xd8612b896883f3 0xbca0eec74903b9 0x1a0415f849503f2) (w 0x22ec28983d883f3 0x1b921ecc4d3107e 0x31c13741f983f2 0xaec0c48253001e))) (q (q (w 0x1bc25c896703be 0x1a0411a81170da2 0xf5c358874d0592 0x8fc0fc82bf092a) (w 0x1aaa0fcc6e505e6 0x11ca12fc16704be 0xd74269818d038a 0xeec371818d88aa)) (q (w 0xe1c1d141c5892a 0x13f427b817106d2 0x8fc2698755059e 0x12540e286850dd6) (w 0xc9c25484a304be 0xc15f81f90776 0x1904458820a838b 0x17642ed86f70b7e))))) (q (q (q (q (w 0x7e6123817d08a2 0xaee33f83d90d05 0xafe35183d90d55 0x1d542a0836909f9) (w 0x1e6c37182f389a6 0x424a83bb047e 0x424a82bb057e 0xc000849f092e)) (q (w 0x127400042bb838a 0x71415d8003057f 0xf044308604838b 0xaee3b887370dee) (w 0x8da1aec4bd07b1 0xd7437143878922 0x1294201c6d107b3 0x10d635484258002))) (q (q (w 0x10642af81eb0d81 0x418280bb1056 0xb241598694860b 0xc1420144538d82) (w 0x1b92182c6b1086a 0x94c0f4866905b2 0x9d413781870a36 0x284231c0a70e8e)) (q (w 0x5340008495092e 0xc1421a84030e9a 0x27c0a680a0860b 0x11a60a68870886b) (w 0x1e542ec845d0c05 0x91c2b285610e1e 0x120c3588001074e 0x8fc229445d860a)))) (q (q (q (w 0x110c212845d0d52 0xcc0e84453860a 0x116c16f870302f6 0xc043f582a10b42) (w 0x1d340a682c90216 0xe9c354823f08c6 0x424b843f092a 0x1b041c382c88067)) (q (w 0x114c01986a9047e 0xce18284250806 0x5ee05389130dc5 0xce0e280330005) (w 0x1ca20e8c5cf04d1 0x41bc832f065a 0x15941ac870e84d3 0x425180bb04d2))) (q (q (w 0x19540c686b484d3 0x6343624305892a 0xeec21a818d8d86 0x97c24e8001092a) (w 0xc9c00084a30952 0xd7c179432d8776 0x8fc0c686e3013e 0x2ec134832d0886)) (q (w 0x125424e825f060a 0xc00084a90946 0xcc19381c50776 0x9a645d88aa831b) (w 0x1faa179c18b0aa1 0x5340bd83010652 0xc9c1dd825f0e9a 0xc00084a30952)))))))) (q (q (q (q (q (q (q (w 0x1b2c01981c5031a 0xce186822a8007 0x13f20bdc3990351 0x1ea4373418d89b2) (w 0x15240db84d08353 0x1b5a0e2c55b0a26 0x6a60d484b10966 0x13da115c4e71221)) (q (w 0x26bc0fb425f841e 0x184c12585890c6a 0xb7c1e081270c2e 0x5f4228877d05ba) (w 0x7de24d80bb074e 0xe0412582490ba9 0x18c410285890c9e 0x152423381e90c72))) (q (q (w 0x156c26784db0a76 0xb7c0fb84190abe 0xaec3be861b0062 0x1b940be849b08a2) (w 0xc2a683a70dc6 0x149429887230176 0xc426386d08063 0x7e44ca40318352)) (q (w 0x7e6152849b03ef 0x14123849b0d89 0x160be83c1024e 0x1b4c36a81f90d75) (w 0x126c04e86c0824f 0x106400280c30dca 0x1b8c2ac855b099e 0x49c26385330a16)))) (q (q (q (w 0x6a400183a70062 0x126c06240058d62 0x30e10b825e8063 0x1b9a062c4c710ad) (w 0x56c3464005800a 0x1b9c04d8004824f 0x4dc37240058d52 0x6a625388570962)) (q (w 0x144c2a481b703d1 0x6a60d486e2836f 0x1b0415281f70161 0x140d48003094e) (w 0x8ba002c6b10dc6 0x12ec269883f0a26 0x1aa404d80048353 0x12ac35640058dce))) (q (q (w 0x7e61f8880e83ef 0xca102c2511091 0x126c3d740338966 0x9261f8899c845f) (w 0x582115c4b30455 0x126c04e41618166 0x82e0be820a813b 0xc8212fc49908dd)) (q (w 0x15408642bb85ae 0x18340e188ee85bb 0xc064d288fb0f56 0x2692182c0d10e8d) (w 0x1b42186c3a7075e 0x10242e14321818a 0xf0445884230dea 0x1cdc37b80fd0c66))))) (q (q (q (q (w 0x9fc1a785d90bba 0x1b8c0d284510936 0x153415283a70dca 0x84c0f443298006) (w 0xd8c45d84fd09ea 0x57c33c84d30742 0x9fc2ee85a70216 0xc15286e5034a)) (q (w 0x1b0441383290982 0x131c19542138da2 0x1b4419082130653 0xb5c18042138d52) (w 0x125437282ff0dc6 0xc9c0d483a710ae 0xc0636088270776 0x14cc24a824f0dc5))) (q (q (w 0x6a41d380d1060a 0x1b8a127c3bb064e 0x209c37281a5061a 0xc0419383bb0352) (w 0x15a109c2130d52 0x15241cb4301892a 0x13ea182c55b0abe 0x84a186c39909d6)) (q (w 0x643584321877a 0xc842bb80030a9a 0x6841ab40198426 0x1bcc1bf82f7001e) (w 0xdf402541a18ebe 0x102c49180a10fea 0x1b8c0d0868d02b6 0x7041d383bb0a9a)))) (q (q (q (w 0x25242858185054a 0x14342ae80030602 0xc842bb86d11292 0x1ad200cc2130032) (w 0x12642bd404b904e 0x1b8a02bc00300ae 0xc9c1dd81858352 0x66109801900ae)) (q (w 0x15e3c485bf0415 0x1ce200cc0190dcd 0x230424241a1897a 0xc060ad810a8427) (w 0xcc0bd820f0375 0x13ac0f440338966 0x6ee28984f50fc6 0x18cc133843b07b5))) (q (q (w 0x9fc2ec85dd01fa 0x1b940d2849b0a02 0xa941d386e3104e 0x22ec0dd40fd8006) (w 0xe6407e84d3107e 0x2ac219837f06ae 0x1b0411086a90172 0x251a055c4c70d02)) (q (w 0x14143f640b98e8e 0x31405540fd8612 0x68a055c019000a 0x20e437186e5034a) (w 0x1b441d383bb0352 0x10043ae86a90d82 0x2ae1dd83d70156 0x1e5c00241a380b2)))))) (q (q (q (q (q (w 0x2fa0ddc019014e 0x128415d8441069e 0x93c37286e30d1a 0xe9c1dd88270352) (w 0x1b0400182a50da2 0x68c00281bb0d52 0x1637380190156 0x9fa055c4e30919)) (q (w 0x190444140bf8bae 0x68e310861d0bbe 0x144ab81290031 0x61424c81368253) (w 0xb4c36886e50776 0x1aca09bc129000a 0x1abc0d4804b0932 0xeec09481370452))) (q (q (w 0x29c05c404b800a 0x66368804b0032 0x15ec37184990449 0x12c1dd8327087a) (w 0x1b9c00c8003000a 0x1aa424f86e4800b 0x142b980028033 0x163a186e48007)) (q (w 0x1b52025c86503d1 0x1baa05cc4a3092e 0x2e605c86d3093a 0x1ffa094c5130ab5) (w 0x76a09bc05502fa 0x9920c2c7710dee 0x1a520ddc24b114e 0x5640a78679041a)))) (q (q (q (w 0x83e218855e83b7 0xbc4400802707a9 0xc1411882cc844b 0x2554100819a8453) (w 0x7ac27e424b83ae 0xa742e3424f847e 0xb6c3b34265852e 0xc1a0c0c18105c2)) (q (w 0xd5a133c5a10e06 0xecc09642bb85de 0x24aa096c4310a8e 0xad411442ef82be) (w 0x67c3d64229860a 0xe4402042a98552 0x3a15ac31b0926 0x119a064c0c901ae))) (q (q (w 0x133c26986e302fa 0x12d411f811685e3 0x2b405e8580822f 0x91c4d1426584ca) (w 0x4d43b889208613 0x91c38785ab0bb2 0x12f44a7891e8637 0xb82190c4d305d2)) (q (w 0xecc1e6432b817a 0x2f4105432d884e 0x1dc42df86411242 0xcbe12385d90bb6) (w 0x17ac2e885bf040d 0x21fc00380bd05c2 0x126c228832f10de 0x2f60d2824702fa))))) (q (q (q (q (w 0x81e08585cf1205 0xf3a170c17d1115 0x151c1d98417010a 0xcbe17f86f8810b) (w 0x8a621881650451 0xd3e2658399049d 0x1f3c27b84d30495 0x1ef43874359896a)) (q (w 0x240404f43638556 0xde619d84fa813f 0x9b21bec9731219 0x177c13f4381830e) (w 0x236c23c427f8cc2 0x1c6428b83808723 0xe0611f8763038e 0xde21cbc1690cc9))) (q (q (w 0xf4c1e784050996 0xebe02e807a86f3 0x17042c480151241 0x5f404e80310c72) (w 0x560d282470936 0x268a018c19d12f1 0x177c2c489950582 0x18ec401409d848e)) (q (w 0x1bdc0c042c1909e 0x74408841818ee2 0xa6e14d80b303a3 0x11ca1dec24b0ab1) (w 0xf1e2698717078e 0xcd2204c3fd1281 0x151c15d43358fbe 0x84a0a5c8e10296)))) (q (q (q (w 0x84e3f6827d0a06 0x1f9215dc3f90e65 0x84a161c10f0586 0x229207ec0fd0a0e) (w 0x5ca205c53508da 0x22fc26d84f30126 0x145c0128559038e 0xf24164826f04ea)) (q (w 0x198c41885331156 0x15144618665114a 0x14341e340258816 0x102c01284bb103e) (w 0xf2413740938d96 0x1b921e3c48b038f 0x1b9c35486e305c2 0xb4430342e18d62))) (q (q (w 0x157c28a84cf07a6 0x1bdc0c280a70ab6 0x192a0c2c52f0cb2 0x102e12382610e62) (w 0x106c37181850d51 0x1b043258694830b 0xc6a20bc61f0f62 0x110c3b889210272)) (q (w 0xa842ec82470816 0xb2c20b86c10d2a 0x4e60be861f0f62 0x1b04155831b0815) (w 0x248218dc44302fa 0x4c40a18261026a 0x73c10e82c90542 0x16b42e0817d00a6))))))) (q (q (q (q (q (q (w 0x195c37f86610b12 0x113c294822a8263 0x1aa426782f105c2 0x4d637386b10836) (w 0x5dc27c82a11169 0x14ec2a4822b1156 0x156428585130a2e 0x4c43688399026a)) (q (w 0x5c433c84430836 0x4e40a687270636 0x1ac435486e30dce 0x195c33586590dee) (w 0x4c6373841b0a5e 0x4c434080b31159 0x1a341ab8139029a 0x6142188427085a))) (q (q (w 0x1b9c35486e30836 0x23dc37241318d62 0x19e41ca84ab00a6 0x138c0b884f909ee) (w 0x110c0b0856d0d02 0x1c3c36041358952 0x17ec09a86950566 0x195c32f85df0cd6)) (q (w 0xb3c29782a10cc2 0x9a4254853b0592 0x1aa43468403107e 0x83c22c86b10dce) (w 0x1b9a098c13109a6 0x213a098c1310412 0x158c2bf4135834a 0x1b0435486e50902)))) (q (q (q (w 0x61641881308273 0x98622182ab06f9 0x3641cb82fb0d2a 0xb1a170c41b04ba) (w 0x56434a86790e32 0x90c03d431b829e 0x1b4433c83990066 0x43c0218055009e)) (q (w 0x1aa444781390636 0x16a41ab88c30d1a 0x14bc32b87890cc2 0x15cc36582e10d02) (w 0x219a019c41b0dc6 0x43a03dc79703b6 0xe6c02a867902b2 0x139c11584f90da2))) (q (q (w 0x142c289807b0272 0x79411d84db117e 0x16a43c4803303c6 0x1a0429786610cae) (w 0x109c216835705c2 0x230c34686a9030a 0x15cc36586e30836 0xcd2019c6e70262)) (q (w 0x12ac1ca86e505fe 0x7a427584f709f2 0x1541c881910636 0x10b41ab88e70d02) (w 0x12a428985170a8e 0x20fc13488bb0eaa 0x1164461868d0806 0x1aa4019820909a6))))) (q (q (q (q (w 0x25aa019c1310dce 0x27c25186c10556 0x8d434a80030e56 0x119418f863080f7) (w 0xd64372800508a2 0x1364168835709d6 0xf5404283a5099e 0x1b8c03d83cf0e1a)) (q (w 0x78c0fe86b1047e 0x110c1eb844903ce 0x75203dc2350d2a 0x1ec06480d70336) (w 0x1ee18281e3047e 0xcf410b82eb03b1 0xf4c1bc8405067e 0xf5c49981e3079e))) (q (q (w 0x1b9c03d8305047e 0x128c18686d0810b 0x151c4568357092a 0x157c2ad831b09b2) (w 0x1b8c18281e3047e 0x125416c8004813f 0x3c3608261035a 0x4a40f586950a16)) (q (w 0x8a44c780dd019a 0x29c04f868d0abe 0x1b9c03d8681010a 0xebc007407b860a) (w 0x33c07083570736 0x1ee42a3817309b2 0xe042ad874d0abe 0x78c03d88c30076)))) (q (q (q (w 0x1b0201dc23f060a 0x5ec368407b84c2 0x1b8c24a84a3000a 0x4640188288810b) (w 0xbfc19882d107a2 0x97a018c32f0bea 0xe5427c84e30c7e 0x1d6a018c4430062)) (q (w 0x1b4401880c90226 0x145428b853b069e 0x45c2ac86e50a16 0xf5c13086c103d6) (w 0x1d8c15082350d2a 0x214371823f059e 0x8fc216842706ae 0x1c3c23488ac8063))) (q (q (w 0x27e29786610bbe 0x1a5404f888d0d81 0xc434080b302c2 0x214218868d0d62) (w 0x8fc216842706ae 0x1a541c3807a8063 0x21401883810ec6 0xec213842d06ae)) (q (w 0xc63738033047e 0x82201dc3990695 0xd5a018c6e70062 0x52c03dc427085a) (w 0xc601980310132 0xd8a019c1591255 0xc8c1c940858886 0x1bbc2b1871c8133)))))) (q (q (q (q (q (w 0x206a04fc49905fe 0x43c37d85a10ac6 0x69417f80fc819f 0x3f6408870e81bb) (w 0x44e12381a50c8d 0x45e1828231043d 0x45c36081130161 0x1b8c35480250d62)) (q (w 0x4c6264848a804b 0x963688031004a 0x1b9404e86450269 0xff42a288390d62) (w 0x1b9204ec6a90062 0x5f441380bf034a 0x117a05fc6a90d62 0x13a413d844d0a0e))) (q (q (w 0x1b9438186ff0962 0x43c0ce81a50b42 0x12c346815b0586 0x15405f88c311ca) (w 0x1aa4152809d0d02 0x4c436586e30062 0x2fe3688031004a 0x27c05385071241)) (q (w 0x162437f878907a6 0x1f5431c863105a2 0x14542af84cf05e2 0x15422882ff0ab6) (w 0x1b9425881c4813f 0x1a0429286b1013e 0x25ec35486d112b6 0xc437180bf0d82)))) (q (q (q (w 0x1b9417f80ce813f 0x215c34684b102b6 0x1a0402a809f1186 0x1b044bd86a912b6) (w 0x1b2c3688031017e 0x99c0854025804a 0x1b9204fc15b0166 0x20e435486b1017a)) (q (w 0x19d41fe84090a8a 0x1ff416e40bd8cee 0x1ac4123817d0166 0x84a05fc6a90126) (w 0x1ac41de8247033a 0x142c28882ff078e 0x8fc4a089490dca 0x1a0405f82d30992))) (q (q (w 0x2f636586e3017a 0x69c2d18181000d 0x2cc0dd82c10222 0x15435886e502fa) (w 0x24c413814d0d02 0x25ec30f895b0d52 0x15d433a80bd0d82 0xc4296854d0d96)) (q (w 0x102404e40078dc6 0x25b413d40938062 0x1f2428383ad05aa 0x88c22682f907ba) (w 0x16fc2fc84b109ce 0x169437287030dfe 0x43c0ce81a50b42 0xdd401880550586))))) (w 0x4ec0930d02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,126459139006569),(3,626466576508901850557085909021),(5,963857191877664901),(10,3984960646211910934569),(12,126455112474729),(13,7674638256168252850309),(16,8560262142083443769477),(18,76472970796831936288194647),(20,70126147164364328548991125),(23,106115624288416),(24,139104865656919),(25,1261048029784514577),(28,6494006103054195196039),(29,8560262141533687955592),(30,9076798002144061571207),(31,1035941177416278183),(35,89467631815328128550862856),(37,139102986289324),(43,8621046651157975999391358970568708),(44,16711753881),(45,7969714099905612619911),(49,7969898751338826875015),(56,106113676853276),(59,7563957791726800871560),(61,139103053717710),(64,7121168376110237786133),(65,4482952329251437458081546318782599),(66,391851654179627039),(70,108202919607636518030991401),(71,106113676853272),(72,12544348966810663952413),(73,626462040823455496053652463671),(74,16711868569),(76,4827783005190447967763901656973446),(77,16980582629),(78,344401150218093808422705310974912168796192),(79,292764215905853465),(80,3468379745756368805908),(82,7932901679850289528979),(84,12282265652),(85,13208945173718607781929),(88,2039910),(92,1035953272043544681),(97,129757942767783),(98,16711753911),(100,117108257235078),(110,3837386685926861103145),(117,972864940955279495),(123,100615985488004),(126,2287666511357753573396),(130,100617461932185),(137,31133566489232894025179177),(139,139102986444983),(144,7969862721992052097172),(147,85766269313049),(148,16980402396),(150,9335052420825128099997),(151,9224227823600260079763),(153,13134550211474074664996),(155,250085952787434856848778534932),(158,9335097446924454977681),(179,1035937876733272169),(187,74357424277872794607698088),(189,1044962121036144816),(193,105015642783903),(198,1139538263033880752),(208,1139536614974365892),(209,103669226418631032005124134),(212,1139547610292060360),(213,1076486768806142126),(219,76473819464163364680687788),(223,1035934029382475910),(227,995414828956164274),(230,257522056684620191652565516308),(232,18135842811238431282331656),(238,8560158547195238596744),(240,10957829906074121445417),(245,1139541010806137001),(248,129757876101316),(249,4575283472122610548773),(250,106115154485417),(251,129757876101284),(252,999917329071923353),(255,1121500773102297238),(258,1031424932129742981),(259,2213857015963857395732),(260,1572985),(261,7261835529744121302002566739337220),(262,106115154305169),(263,139104060350621),(272,85772108210197),(274,70126147164368727669645445),(276,1139527816666407069),(277,1108012517094449353),(278,106113140514903),(279,13134545706772720951337),(283,106115691372716),(284,12148162693),(292,968391028141875336),(293,71637415128336662732808358),(294,27203967239142594794635270),(295,9335097450772745871529),(303,13208364209366677250121),(305,83568588398613),(306,2250741493063529701382),(308,139103590424753),(313,869282141471744025),(319,207262103035942),(320,106115154305177),(321,104465886920854),(325,968378385771700374),(326,1396149423549374502),(327,1049450876786745509),(329,124807321968794),(330,106115154288793),(332,106114214781085),(333,19647000085756718019190792),(337,19647073881740212246355976),(339,391859900516810783),(340,1396146124611772457),(346,609136323133350497794323972231),(348,574473699433001609407595872390),(349,136903493492905),(351,544992185599828041),(355,106115624067217),(361,16711999657),(369,16980345051),(374,8560320698774204096645),(375,1261048032200433681),(377,8560320691077555593385),(381,9932554292),(384,1261043631738003476),(386,16980345006),(387,170428664832053),(388,11363649245956488470569),(400,9335083944373252595860),(404,1121506816187498520),(405,11363649242107862032389),(406,1139531116745236676),(425,122609372602526),(429,6678523061944231714917),(430,139103590490305),(431,106113677893662),(432,1040435980078080166),(434,99516809453721),(438,16980222149),(440,309516445693139239664316129348),(445,13208337187768711651407),(447,16980336797),(449,8707908157764917600432),(452,9076770979996205965462),(476,1040449724912705683),(485,125359158239381),(492,139101711376484),(497,999917878962077846),(498,8523395679932774531204),(500,7969952822025367494789),(522,986407079945396372),(525,125355600846953),(537,16980222109),(550,1071984270166769830),(560,102762421355449467036540948),(564,106114683756577),(573,1139540463466348708),(583,9335160514364219031750),(603,1112516666678870180),(626,9076694401208206639236),(639,1062977069167222960),(644,121510263644316),(667,136905708183753),(672,1139540462325563548),(673,1004424227167240348),(679,1572989),(682,2064449),(693,2064576),(700,2029313002488157380616),(702,218254266122244),(706,13134568226422340083780),(707,126034501659974905484714052),(708,3547445),(709,995412079304810661),(719,7969808679346279424133),(723,3514649),(724,3547417),(726,3547423),(734,3800484172986658979881),(735,3481897),(736,3547433),(751,3547447),(752,1040435979809554582),(757,257522057164172478927826354196),(764,3481929),(765,3514697),(766,3800484190580992712740),(767,544992733677674546),(768,217709342736460),(775,1540287703248683081),(776,1607802660835196936),(778,3514709),(783,12953510048),(788,8449581680390435315848),(789,8560329705973257527462),(793,3514711),(800,3481959),(801,108504818881517118028062745),(805,170427993727007),(806,12953313425),(814,4464580462741496823816),(817,125356876406952),(819,117110136283270),(822,105015844151461),(887,12618036868861838114889),(890,188022797295701),(891,3416421),(893,3468379737510031597576),(895,3383639),(898,57729602470344312693661716),(899,2287643992258695602196),(900,3136225745947647541273),(903,170428463505461),(906,11363568183911840456729),(908,106115691282591),(909,7969862721992052097160),(918,119307279974472),(921,136903694819497),(922,107598235323379625314820132),(923,3416405),(925,8707894651363880632489),(926,8523364151435908554902),(927,1139528917520589001),(928,8191327264457543114887),(930,16711876809),(931,16577372308),(933,7969952819276588228756),(934,12953395360),(935,13909259409475521249300),(936,1387138925356941332),(937,139104999022685),(938,16980418780),(939,16980476083),(942,16711876791),(943,12147990675),(944,14295670931),(945,12953567401),(946,968384434159108228),(948,16711868629),(949,9335025395928627650708),(950,8560262140434176327816),(952,3416373),(953,16980287693),(954,1535760461839351828),(956,25692699239112873404039188),(958,257522057164249056065618214932),(959,1044941227764777096),(960,88521223381056),(963,3136320334185749331972),(964,3383655),(965,13171443699621292458022),(966,1139541563179573456),(967,7969961814377993674887),(969,131407076188334),(971,12282405012),(972,905329639316308104),(973,106114684526745),(974,8560320698775009566884),(976,125906363785389),(977,1387141674270367780),(979,100617461989524),(984,12953321631),(985,89464348029142593159110694),(986,102762421323924269040902169),(987,1396151622304178214),(988,139102986346644),(989,136904768676053),(995,9298230997419579277484),(998,12282405028),(1000,11363577185613537116185),(1003,31133566403654604560826376),(1004,12282404997),(1005,11363577184513824161817),(1006,3136194219649335025689),(1011,27808430103891370167140360),(1012,31433842382079912250122248),(1016,15975263202941212065817),(1018,3394583760613008416788),(1020,1126004372998119578),(1021,3394592769461530599444),(1024,8560320698775009263749),(1026,8449599696438547423365),(1027,89464237222577360865640473),(1028,1121531562716471449),(1029,12544925480339727073348),(1033,126037194884609667079249988),(1035,1026918033095172228),(1036,1540287703248609311),(1037,15237506058024617959494),(1038,12544348967910376710164),(1039,16712122597),(1040,31131795439656287464644612),(1041,12544348966810663755796),(1042,1040435979809603759),(1043,2040039),(1044,881516070503235676836121051156),(1045,423388948346871828),(1047,12953428128),(1048,1139536064815734952),(1053,12147826821),(1055,16980590821),(1056,7969952822025031950489),(1057,15235195044),(1058,124806717800596),(1059,968391031027835033),(1063,13208332683068834390054),(1064,139102986281125),(1065,9076870068535266418886),(1066,9113664467040757555333),(1067,16712007863),(1069,9261373529272213880982),(1073,27808430076882417256439828),(1076,108202698242201285109932073),(1077,9335025395928627847325),(1081,7969961827575153287318),(1082,4575283472122610548780),(1083,122610379243678),(1084,2361444477154332344336),(1086,8523395679932775022793),(1088,9076798001594171465878),(1091,11437229051170506792998),(1092,4464580495730872451108),(1093,544994935452770340),(1094,106115154444447),(1096,27918278760),(1097,1697874653382606856),(1098,13134568226422474448964),(1101,1139531664151838868),(1102,107603732989052392986918980),(1103,8781695141208057897161),(1104,8560194582591139094664),(1105,108314043252870),(1106,1139546510713069736),(1108,257506036793989633953746812936),(1109,12953534641),(1110,544992731664162836),(1111,671102871911268377),(1113,1040453574143418569),(1115,14631444681),(1116,68916741670855888258367620),(1120,2941239),(1121,139102516584605),(1122,106114684526737),(1124,12953321617),(1125,981902929958609095),(1127,968391031363379333),(1128,574473094970082798742581878982),(1129,7969952822025031950483),(1130,16711868617),(1132,136904768659657),(1135,16711852233),(1137,99135754586077220420763656),(1138,16980345005),(1139,117110136520857),(1140,905307647540011140),(1141,1035950523265114246),(1142,9076770979996407218326),(1145,33249297426094277889024070),(1149,31133566480230643780583444),(1151,7969961830873688367239),(1154,990910679573217413),(1156,1261037034802487321),(1159,2064505),(1161,125906229469332),(1163,8523368657784919343254),(1164,23958855784),(1165,70126147096801536703266948),(1167,8449581680390569533588),(1168,11363649242107862130708),(1170,972894631594926228),(1171,136905708183705),(1172,9076770979996205637767),(1174,74357129229057803783684231),(1175,1139528917520195737),(1176,8560262141533687939208),(1177,16980345043),(1178,70126220906298579530875015),(1179,1130525566757953671),(1180,8449599694788474871961),(1181,206716307021865),(1182,990910679572709523),(1183,1031441426146336915),(1184,16711876777),(1187,16712122569),(1188,16712122537),(1189,9187523501482879549592),(1190,1031442526463713481),(1192,16711983287),(1195,136902687924377),(1197,136903493345433),(1198,117110270763161),(1199,136905708314840),(1200,586853704731496090487578239174),(1204,1040435979809603750),(1210,16980476131),(1212,3800484194429417627686),(1213,16711606441),(1214,968374537145360519),(1216,16980566245),(1219,10330307299411780313096),(1220,1040437628137422984),(1221,136904768659609),(1223,139104999874717),(1224,1062977070844739758),(1226,11437445230550093045801),(1227,1396172513494884393),(1228,1261024939771830280),(1233,11363649245956354228265),(1234,12544240880419607224340),(1236,143617668984422448746939432964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652493,get4 s2652493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c340809f0d61 0x25041e48746813f 0x1aa4264809f0a66 0x24c340815b013a) (w 0x10c4346807b0062 0x56c0be829a8127 0x1d7412881c6813b 0x1a0402a809d0d62)) (q (w 0x1b044bd895b0d52 0x1b8c01880070126 0x1b4401284310d1a 0xc446f80310136) (w 0xc424c80b0800f 0x26c3714025800e 0x2362012c031004a 0x1c01286d1092a))) (q (q (w 0x13b427c40078062 0xc625080dc804b 0x1e00380030db5 0xd5a049c4b302f5) (w 0x8cc0f4409b85ca 0xba41fd83cc813b 0x2f60dc8968813f 0x2fe26282e9068d)) (q (w 0x11ca061c0c30f31 0xd82067c36b06ce 0x246a06ec1dd055a 0xdc1a1410f81ae) (w 0xab43fc4131869a 0x12e428804a826b 0xb5c2f585070ef9 0x14ba09cc17d094e)))) (q (q (q (w 0x139c429414b9126 0x5860cf89a882b7 0x43e1ea810f0799 0x24606087750121) (w 0x52a0bdc0070db1 0x616027818182b2 0x13e20d3c2d71129 0x133c2c241ad8716)) (q (w 0x1cdc37b855f0786 0x6ee02789988373 0x112a0e2c50b10b5 0x71e1f183e70822) (w 0x5260a4838f0115 0x2002097c549025d 0x1af20eac193108a 0x1e5a0ecc6bf0006))) (q (q (w 0x95c45541db8236 0x3f612380fc83bb 0x1dc437f87150c1d 0x2cc18085a30b42) (w 0x7f621087fa83cf 0x2692109c4c90efd 0x7da10bc1390a06 0x23ac1f341f789a6)) (q (w 0xec429580f503f2 0xbf419841f987e2 0x2ec10b421f86f6 0x173402b85d0842f) (w 0x106444e4057848e 0xfbc1e842238a06 0xb2c33682ce8463 0x35e06b83d08467))))) (q (q (q (q (w 0x8d6492828f07a1 0xa7c048426184ea 0x1bdc39a83be8123 0xc5c0ad42678e6e) (w 0x7ec100899082b7 0x12ec3dd41e383c6 0xa3e45b834c83f7 0xec401580270461)) (q (w 0xa6e1f881228463 0x22220a5c0550295 0x11442f542c188a2 0xb561da88d28587) (w 0xb0a16cc6631155 0xbac06b42c382fa 0xb7621483ce81af 0x114411781a50f15))) (q (q (w 0xb6c02b42e18936 0xb8612389a305c2 0x10da172c4dd09fd 0x632178c35106aa) (w 0x24071418d873e 0x5be0b788c88603 0x114425086430909 0xc6e1558862861b)) (q (w 0xcca18fc52312bd 0x77416443038606 0xc8e1f9873283bb 0x56a0b2c1650f61) (w 0x1242be415b8a4e 0x1a44744049809a 0xcbe1a8835280d3 0xf820adc4ab02b5)))) (q (q (q (w 0x245a198c3eb0232 0x3ec1444333863a 0x2fa19ac52b04b2 0xc0205fc065061e) (w 0x3bc38d4301801a 0xd2e3d08236867b 0xd3e35280030d4d 0x55e33c81570d29)) (q (w 0xf441e684290601 0x2cc4c343538766 0x7c42c581f686b3 0x8640a441f189a6) (w 0x75607081d48293 0x238a097c2af025d 0x91c10541f78946 0x6de28581b68417))) (q (q (w 0xb0a133c2d704cd 0x2d40fe42af8936 0xb0e2b7868883fb 0x9320e4c8870391) (w 0xefc095807f00fa 0x16b439b8143028a 0x2bc310861b0da2 0xaac41583db00b2)) (q (w 0xe9c0b88679029a 0x1a3400186e90842 0x41c047844302da 0x3a4079800e80fb) (w 0x2be06a827480ff 0x17aa074c4d308f5 0x72c02b80130022 0x91c0d281e10f46)))))) (q (q (q (q (q (w 0x24f2008c17d08a2 0x1241814013819a 0xeac10f86010f0e 0x57c3f440498752) (w 0x2dc105412b809e 0x16fc2ec87711242 0x1fc205bc5db0c82 0x85c09c86170a0a)) (q (w 0x20a20a1c0bb02fa 0x1de20a2c7370dee 0xb7c02b41cd839a 0x1e8c132875080af) (w 0x3cc1fa8062842f 0x3760d980dc80c7 0x1e7204ec23d0139 0x8f628c891b003e))) (q (q (w 0x93611f826905b1 0x722132c7551061 0x67e0cf85df0b82 0xcca0e4c35b0d61) (w 0x76c30f42d981e6 0xb7e02c86d083b7 0x177c4cb874d0d51 0x1b6c22186f50c42)) (q (w 0xc0e36e86e50d2a 0xc0a199c24d059d 0xb2c38c82a1104e 0xfcc1fc86c1105e) (w 0xc0e30f86d10e8a 0x91c4908057055d 0xa34027887880af 0x440e581ef0552)))) (q (q (q (w 0x542de81e1016e 0x694123817d0936 0x14b4194867e8023 0x15c41386e0802b) (w 0xc0ec834f0dbe 0x31446a83bb0176 0x13c46f817a809f 0x26044a3404f91aa)) (q (w 0x110c038404f809e 0xe9c05087f50842 0x1b6c0a680bb00af 0x13c37486dd0606) (w 0x237c36888d50da2 0x7f436d404f8da2 0x1c2050c14d0dba 0x1b0436d814d0fba))) (q (q (w 0x6ac27b40a18142 0x25ec05040b789fa 0x84a050c3230576 0x6fc00480650336) (w 0x131c12e824b09b6 0x3164bd82d3047e 0x13f405b83410185 0x134c06240c3847e)) (q (w 0x28437482d30186 0x13c39984c70606 0x13e16f80150da2 0x53413780a700ad) (w 0x131c2998511002a 0x1c46f86db0dd2 0xc0c02786d10d62 0x235436e401585be))))) (q (q (q (q (w 0xd0a00ac0150da2 0x7740bb404f861e 0x12cc188802080af 0x28611d82e48043) (w 0x92061c0bb0e9d 0x8dc15888ab09ba 0x13f2012c351055a 0x31625584d304d2)) (q (w 0x920bbc1f504c9 0x961ce82e50966 0xe841a2805f001d 0x1d841e4817309ca) (w 0x136c012854112ba 0x4fc1e588a5032e 0x8e41ae82c9111a 0x1e5c199824d02ee))) (q (q (w 0x94448781f50f9a 0xa2202fc6d10d62 0x6f41fd83ed0016 0x9c015800907a2) (w 0x464144400b8332 0x8c0de817307a2 0x8e00482eb00e6 0x6f400783350db9)) (q (w 0x46608086dc80e7 0x1cc08c88810db9 0xe8427c84ed071a 0x2c101802300f2) (w 0x9415882b30966 0x142c15688ab046e 0xd5a005c5170a2a 0x2c1c140238732)))) (q (q (q (w 0x22ac012835d0c3e 0x1c2ac8547055a 0x8dc26d855f0862 0x1a040dd86788017) (w 0x19842d486a90d2a 0x22dc27e84950a5e 0x2c2a0879b118a 0x9415985590a8e)) (q (w 0x8dc26d82ad1156 0x9600386dc8017 0x1b4402f825d0015 0xce44ba862a8017) (w 0x93c05b80dd0366 0x22ac26d800b0996 0xac415686d1046e 0x1d8c29580568017))) (q (q (w 0x92039c0250016 0xb2411d85e101ea 0x4a4278848880f3 0x40c09d83110abe) (w 0x28c05e814702e6 0x22ac2f08257026a 0x187c16482430476 0x1e603c85290966)) (q (w 0x6dc11580a106ad 0x14a403c85130a8e 0x1b4400580730966 0x1ce209854a8017) (w 0x6e203cc0030db9 0x4443f385a30832 0x28e15888248143 0x5f409c85030399))))))) (q (q (q (q (q (q (w 0x1b6a05bc2d7094e 0x3bc439407980f2 0x3761d982dc817b 0x1132081c26f0d61) (w 0x169c0864119806a 0x54364410d8bba 0xc40e86e8826b 0x3be07781208273)) (q (w 0x141428184610fb5 0x196439b86610b12 0xba408741218176 0x37c358410f87f6) (w 0x34606886b081bf 0x1ac209dc1ff0d61 0x1f64358414784aa 0x5ee25782f282ef))) (q (q (w 0x1ac20c7c18f0d61 0x9b43584187830e 0x6ae13886b08337 0x1ac206cc0d90d61) (w 0x97407141b784ea 0x36e06d86b081c7 0x1ac2065c0cb0d61 0x35435840c7818e)) (q (w 0x38607086b081ab 0x1ac20c4c1890d61 0x9ac35841b984a2 0x6fe12986b08377) (w 0x1ac20c5c18b0d61 0x64c35841918322 0x65612e81948327 0x1ac20ccc25d0331)))) (q (q (q (w 0x1e9c35841cd8f2e 0x77641d86b083b3 0x1ac20f0c8410d61 0x202c35841ef908e) (w 0x7f642186b083eb 0x1ac20ffc86b0d61 0xa2c35842139026 0x90e1f486b08473)) (q (w 0x1ac2125c89b0d61 0x244c358424f9272 0x94e45186b084a3 0x1ac212ac25d1235) (w 0x1d1c3584257919e 0x9ae2cf86b084cb 0x1ac2136c8c30d61 0x814358426f8cce))) (q (q (w 0x41608286b0840b 0x1ac2138c75f0d61 0xd9435842758f72 0xa3617686b08517) (w 0x1ac2154c8e70d61 0x98435841d583aa 0xab616a86b084c3 0xd4a157c34b0d61)) (q (w 0x97418042bb84ba 0x8f612e823c85a7 0x1ac2057c0af0d61 0x93435842d58666) (w 0x76e0ed86b0849b 0x1ac2087c25d021d 0x1441ac417b82f6 0xb760ba80e884bb))))) (q (q (q (q (w 0x21a2086c10d04f9 0x177c3c482790a0a 0x1ba213ec6610cae 0xb9636586d107b2) (w 0x1ba2175c0070dd1 0x14440d540038006 0x9f60d2827c85db 0xb9c26a84bd08e5)) (q (w 0x9c100819485cf 0x143c25b847307a2 0xa3a0cac5310a1a 0xbb429a428f897a) (w 0xbb4287823485db 0x76e0ed875c846b 0x248411780170415 0x6fc1194017848e))) (q (q (w 0x1a2c14f86c68417 0x1a41fd86288467 0x12f408742ed927e 0x8e1b48022821f) (w 0x43e08783b305da 0xd241b5838506ad 0xfec17484c50e76 0x24fc03483b30a32)) (q (w 0x93a087c10f05da 0xecc176810f0046 0x43e25689348047 0x652127c8e90699) (w 0xfec01181e112ae 0x65637382e9097a 0xda41ab8427121d 0x12f41278399013e)))) (q (q (q (w 0x8c0ca893f01ae 0x153a011c2e907f6 0x1b9c374809f802a 0xd5c213890f064e) (w 0xba41a183690732 0xcb41ab40d7897a 0x6564a682e90e7e 0x247a0f0c025121d)) (q (w 0xba4035801d047a 0x7840ca890e803b 0x12f43dd86e6832b 0x654373423d832a) (w 0xe2c3c682f0832b 0x209c15c83250672 0xba406b823d032a 0xb9c21b40d7897a))) (q (q (w 0xaec48f83210a32 0x8c17480d705a6 0xed411280e281af 0x35c1e683d50a32) (w 0x35e25e802305d2 0xb9c032893106ad 0x14641d98255001e 0xba41e688050026)) (q (w 0x2fa009c0d7097a 0xd5c12a800f0732 0x2fe25e82e9076a 0x13e1ab8399009d) (w 0x2fc48f80cd001d 0x4c2178429009e 0x2fe17484bd01ae 0x10a405f801d051d)))))) (q (q (q (q (q (w 0x12f417480d70026 0x13c146800e8027 0x1d2c48f80dd0a32 0x4c15684bd01be) (w 0xab4007401d85d2 0x3361748013017f 0x13e027839d0261 0x35e14685190485)) (q (w 0x35c174804f0199 0x652027c4bd0026 0x33625e850d0a62 0x37618a8119021d) (w 0x19e435480190309 0x1b9c06e82c30d1a 0x11cc0c584ef11be 0x4c41d080cd0f3a))) (q (q (w 0xcb4007891f014e 0x7406b804f0766 0x8c1748013055a 0xfb40f04013897a) (w 0x134c48740198026 0x641fc86e6803b 0x63c0d540138026 0x8e2b880028033)) (q (w 0x13e19b837703ed 0x1c6426f819108f5 0xb5c0908464819b 0x37605389a481af) (w 0x6da071c1470205 0x53c18d410f8312 0x84c11181f48233 0x48637b873705ae)))) (q (q (q (w 0x2694026841f0091 0x17ec30a81110f6a 0x18c431b85a90f12 0xb5c22884990c72) (w 0xe6c00d4049816a 0x12640d3401b8112 0x36412981ee809b 0xdc13288ec8263)) (q (w 0xfc406c80f30246 0x1b9a01bc6dd0262 0x53e04a81318ade 0x1b9c122841b0bfd) (w 0x2bc0c480950206 0x1b0407786950556 0x2be06a812301ea 0x6da077c1df0d51))) (q (q (w 0x77406a80af0326 0x84c3a9846a815f 0xb5c49d86590dee 0x64c35486e30836) (w 0x6dc087851702ea 0x1b9c48780d50206 0x1b6c057872d07ee 0x38a057c0370dba)) (q (w 0x2be057800f018e 0x1d5441f8877126d 0x1b8c090889081c7 0x38e24e831901c6) (w 0x71419785430ab5 0x38c372410f87c6 0x1b4436d810f063a 0xc4c08740e38dce))))) (q (q (q (q (w 0x3cc0a786e901c6 0x5a415e8781012a 0x127413e852e81c7 0x1b7407180ae821f) (w 0xb5c16040e3806e 0x43c35482510dc6 0xcc2087c1750542 0x9d428e850910ee)) (q (w 0xaf43c0890f0206 0x1972090c26502d2 0x48e3548053034a 0x1b6c08782f90241) (w 0x146415a410f836e 0x52410c83310116 0x48618e80f30082 0x6d435480530cb9))) (q (q (w 0x1b940908053833a 0x5c433c8169021e 0x1b9c0db817504ca 0x5ec371410f812a) (w 0x12a425186e50d52 0x43c17d4121893a 0xdc04a86e70242 0x1cb436e83f5015e)) (q (w 0x43e071811d0236 0x196449d87630d51 0x127416b81330dee 0x48a0a4c1b702ea) (w 0x5d40a486e30316 0x19e4372849d036e 0x3cc11c86c102e2 0x40a091c0950dce)))) (q (q (q (w 0x86c04541498a36 0x14c02082b50926 0x5a40db81750292 0xc7409081710cf2) (w 0x47408781230a4e 0x38c1fa872d0236 0x1b6c04a86e701e6 0x10636e80af006e)) (q (w 0x1aa2029c1750335 0x9fc297408b847e 0xa843a686a9034a 0x1e6a071c0950dce) (w 0x5d402181cf043a 0x3cc068828b023e 0x47c0218046821f 0x12c374404781e6))) (q (q (w 0xe941e088230832 0x6440f482910a3e 0x6ec0a286e308aa 0x149c0ba8047014e) (w 0x43c34686590e6e 0x1b4429786610b82 0x11e04a86e700c6 0xa60fe84ab0051)) (q (w 0x9e43c381c3009d 0x84c283817f083e 0x1b8c16b89a5028a 0x11c0db80a70052) (w 0x1cdc2fd810f0d1a 0x196432f85df0b82 0xa84016852f0cc2 0x1b4409080e30dca)))))))) (q (q (q (q (q (q (q (w 0xb2c04a86e700c6 0x6d44c440298db6 0x1b9401486a900c2 0x1b4409082cb01c6) (w 0xa604a86e700c6 0xb3a016c18b0d51 0xa616580290422 0x25f40548817059d)) (q (w 0xa436081b9055e 0x2bc02082cb0012 0x6aa004c6dd006e 0x23044344029828e) (w 0x1060b8805a806f 0x99440483fd04c1 0x40a023c2a90a3a 0xbaa025c1b70416))) (q (q (w 0x16e004804f8262 0x11c36d807d0d81 0x24025805b03b6 0x12e02c8130808f) (w 0x11e00482eb008e 0x18e02380d90db5 0x24031804b0005 0x1bfc11686ee8097)) (q (w 0x29c34681390c1a 0x18c1d3804701a2 0x1dfa03ec00905be 0x2e40b380610316) (w 0x1b5c0078001092a 0x11c06380d50012 0x1f4031804b08fa 0x415f86e68003)))) (q (q (q (w 0x1b94004806300fa 0x1aa2000c05b104e 0xa5434640098992 0x254437140478d82) (w 0x1bbc2b1825f0d82 0x1bfc3c486e5074e 0x209c16f81390c1a 0x11e02380010182)) (q (w 0xa9c34a81650d19 0x11c12383a70122 0x25436e40478002 0x12a023c0470097) (w 0x92023c0470006 0x1b6a025c6e9012a 0x215445c4047808e 0x143c1fe816d01a6))) (q (q (w 0x11c4c584bb124e 0x1b0417086e280b7 0x2504354875d0002 0xbfc4c584bb07fa) (w 0x2c402387690dba 0x44c347406185be 0x12ec030829f0466 0x1da44c586a90dba)) (q (w 0x43ae894100b6 0x11c1fe804b0a9a 0x11e05882df064e 0xb143c984d709f1) (w 0x1b0414182370562 0xe8c1e682f5024a 0xe24197876510ee 0x10401e892911da))))) (q (q (q (q (w 0xcf4124800f01e6 0xf429586c0807b 0xf6124800f05b2 0x10608382ab011d) (w 0x13f42ac85491155 0x8ac3b683568097 0x12cc28c841100d2 0x111c222835680b7)) (q (w 0x18e11d820280c3 0x7ac11b80a300ad 0x1a0202bc8e5060a 0x1a02034c69502aa) (w 0x414346407d824e 0x17f434b408f82a2 0x1a6436d81750d26 0xff40ec83ff040a))) (q (q (w 0x23c34d800f104e 0x39c07880ed022a 0x782048c0f50dba 0x55c135809101ea) (w 0x3b407880e7001e 0x5743464091829a 0x19c00f828b0cf2 0x2440a680d5023e)) (q (w 0x24603c855480cf 0x2441fb85730dcd 0x364063800f01d6 0x1a340ae8679039a) (w 0x23c0338695020a 0x23e0af868080cf 0x3c054866d0071 0xadc06d80cb00ea)))) (q (q (q (w 0x4ec0e682890306 0x5340dc86e70a4a 0x23c33c80690ae6 0x36c081403980ce) (w 0x6e4034803901ee 0xe6033807d00ce 0x19e225887705c5 0x1aa203ac2990d51)) (q (w 0x2524354408f8996 0x28e12d812e8123 0xdc2040c0810001 0x2be16b80030932) (w 0x1aa205cc1870d51 0x90435440c7897e 0x1b603686a881a3 0x1aa2037c06f0d51))) (q (q (w 0x194354405d80ba 0x34e0d786a880cb 0x1aa206ac1b30d51 0x74c354406b80d6) (w 0x39e0d886a881c7 0x6f2075c1d70d51 0x7040cb40ed8382 0x3ce0e0819881e3)) (q (w 0x1be1fa806f0691 0x1b6047806d1141 0x3aa07bc50308cd 0x67427b87c70402) (w 0x2429c410589c6 0x44e2918090821f 0xf0205ac0b50301 0x3de39b86f701ee)))))) (q (q (q (q (q (w 0xf3c01e878f0191 0x3d41c4807b120a 0xf61d886c10a56 0x32607a864b0d81) (w 0x138c08ac1290911 0xc44293856d121e 0x149c08a411b8966 0x157a08ac4b30622)) (q (w 0x1ba408ac11509de 0xaac339811b0a7a 0x1b042ef843910ee 0xedc07a80c907c2) (w 0x841cc88b7038e 0xc4429383f50282 0x1cf402d83e48043 0xc441dc802100fe))) (q (q (w 0x3ba010c3f50a4e 0x95c05f405b8086 0x13e4055808e80ff 0x3e400740ab89fa) (w 0x26a05fc74107c6 0x9bc0a380a5082a 0x2fc007807f0616 0x225203fc2570e82)) (q (w 0xb442ab84cf1232 0xd54196807b0a8e 0x29606486948137 0xea01bc0371329) (w 0x14e201dc3571196 0x2fe29a80d9046a 0x32627288ff001d 0x366070823103b1)))) (q (q (q (w 0xcd4143821501d9 0x1e2070c25901f6 0x153a076c6e912b6 0xff436d8003008e) (w 0xff405f40fb821e 0x11c36580230db6 0x158c04640bf80b2 0x176c28186410dde)) (q (w 0xa943db80370346 0x1b9417f84a1034a 0x15c40764037904e 0x1b2c36880370d82) (w 0x3ec02c80bf008e 0xf5c0f0403787ae 0xde01b804e808f 0x13e468833f01dd))) (q (q (w 0x22cc02cc06100cd 0xc44049890f009e 0x11c36e801d000a 0x7624a84fd06de) (w 0x1384459809300b1 0x80436e82f7000a 0x74023802b08e2 0x22c24a84fd06de)) (q (w 0x243a00ec5730d96 0x129437286e3018a 0xae2b986cb093e 0x1c241bf817305a9) (w 0x28c34a82ab02a6 0x1ac03286db001e 0xd1c340867907da 0x7a4037806d0686))))) (q (q (q (q (w 0x24c274831106ae 0x136c26c86c1000a 0x243c012800b09a6 0x13f427d801d064e) (w 0x15cc365802b0116 0xd74002401d892a 0xae22a81a0800b 0x1c12023c4ef0ab1)) (q (w 0x103c36d82930442 0x7a4182841900f6 0x13dc22684db01a6 0xdfc3468159008e) (w 0x13e34085470116 0x1bc0278047113d 0x151c36080050622 0x125448780250016))) (q (q (w 0xd5c19385730d96 0xe8433c8399073a 0xac487404f803a 0x127c25286e50dc6) (w 0x10342ad402b809e 0x941db854710fa 0x243c1cc839d06ae 0xac19d890f000a)) (q (w 0x162b986cb003a 0x13dc1ab8547008d 0x314269815b019e 0x1b8c22a890f004a) (w 0x1274251808b0dca 0x125400286d10952 0x22ba002c5730d96 0x91416a8103029a)))) (q (q (q (w 0x14bc33085df04f6 0x2ac372401d8556 0x12c2a484b31156 0xaf419382e50ab2) (w 0x149c115402b8a9a 0x222c23386e5089e 0xd5c1cc802b099e 0x6ac219837f02ea)) (q (w 0xb9401280a70442 0x1bdc2a682bd064e 0x14bc32b87890cb2 0x133c02980f6808f) (w 0x14e2a388b6809f 0x106402785590096 0x149c18884b3091e 0x153415e832705ca))) (q (q (w 0x1564029802a809f 0x13c0e486e48057 0xb940838025008e 0x19642a682bd064e) (w 0x195c3c4802b099e 0x22ac16440478a5e 0x1c6402381bf009f 0x195c3c4802b09b6)) (q (w 0x11e00e86950a5e 0x11c36d83ed00fd 0x1e2401584d900c2 0x1a54012852f0cae) (w 0xcc33c402b803a 0x1a3426d8719058e 0x14bc33085a904da 0x15642a4804e8067))))))) (q (q (q (q (q (q (w 0x13e1c281ac808f 0x3e41e48019001d 0x13c1f583e101fe 0x1ec45580470e32) (w 0x157c28585170a92 0x941d880330ab2 0xac368801d0d2a 0x643b980608033)) (q (w 0x6600e8695004a 0x3340a5814d005d 0x1ed402586e3018e 0x8842a4841906d2) (w 0xdb42ac855f0d1a 0xbe08384d90866 0xf841ab88ab009d 0x142c28a85470a92))) (q (q (w 0x37412540338ab2 0x119420c81750a06 0x1b8c16b858708d6 0x18401984cf09a6) (w 0x196439b86f7005e 0x6436d84070a5e 0x7434a802b0da2 0x6608380250a5a)) (q (w 0x22c166814d1159 0x136c37187191242 0x192c34a824709a6 0x19842c480bb0bbe) (w 0x2d200ec0190a5e 0xd5c215868d00b6 0x13f433c839d0732 0x22c368808f027a)))) (q (q (q (w 0x3a4371892105ae 0x157c20c83c505a2 0x2ec3e88175003a 0x196439b8589048e) (w 0x19842ef864b0d2a 0x6a00ec0190a5e 0x3e433c800f02d6 0x1b441f5825d01fe)) (q (w 0xcc45583ed009e 0x1ec285854900c2 0xec42af8559085a 0xea00dc2290d1a) (w 0x22cc1f686e50136 0xd643688043011e 0x2484163867904ba 0x1364371871900c2))) (q (q (w 0x2cc00d84d309b6 0x7436d82290d1a 0x16a42c4864b0d2a 0x14bc12386610bbe) (w 0x6601280050032 0x16a412e820d0cf1 0x2c346852f0cc2 0x242434a401b8452)) (q (w 0x14bc33085a90036 0x263c28b80568037 0x6c346820f0862 0x6e36080250a56) (w 0xb4416b80e90dc5 0x2ec06183c502ea 0x35a00ec6590e6e 0x1d542af86e3099e))))) (q (q (q (q (w 0x196437b801d0832 0x1b6c360852f0016 0x6e00280190036 0xb2411b814b0171) (w 0x2a4053824d029a 0x6c02f82fb0c3e 0x6600280190d82 0x9c00f829b0db5)) (q (w 0x6e22c80f3016e 0xa2406a80e303c5 0xb2411b84db0eae 0x14ac000801b0116) (w 0x6e005802501ea 0x39c06a81f90a81 0x18c3ab83730512 0xb2411b88e509b6))) (q (q (w 0x7607a852b0116 0x7200fc3f10079 0x1e04000801b016e 0x2040058327057a) (w 0x9413b801f0db6 0xfc1f5401b8c3e 0x142428a8289065e 0x7c441f87570a82)) (q (w 0x6c37184d30eaa 0x2c3c08327003e 0x14ac14080f50c3e 0x2e01282bd04ee) (w 0x3043a7836d05b9 0x106426986db0a82 0x29200dc68d0eaa 0x1ec019838900c2)))) (q (q (q (w 0x401283f1085a 0x1454285875509a6 0x1e6c00d401d907e 0x177c0008269003a) (w 0x22c3cd401b8cc2 0x2f40108694803b 0x99c18b86d10e5a 0x1c20c842b06ae)) (q (w 0x7e012892f0db6 0xc44259811512c1 0x11ac16b86d10e5a 0x1b9400f855f099e) (w 0x1b6c00e801702fa 0x94003892f0866 0x1bdc33085890b82 0x1b8c32b87890cb2))) (q (q (w 0x2c360852f0036 0x643408001000a 0x72c0228878800f 0x85c05681610f66) (w 0x24840cf829d052e 0xcac2e0830902fa 0x1c3a00bc2470b12 0x5c04582cf0082)) (q (w 0x6c37180070d1a 0x1b0429786610bbe 0x415e80050016 0x82448780190d02) (w 0x4cc10f81f2800b 0x1b72003c451009a 0x2241ab400b806e 0x2e0058680802f)))))) (q (q (q (q (q (w 0x24b200cc1bf0335 0x5c04b401b81fe 0xd5a00bc16300ee 0x34403b80170736) (w 0xfdc18f401782c6 0x209c00680e0803b 0x154308400d8a46 0x44c373401f845e)) (q (w 0x9e3b486e68043 0x169441085bf100d 0x44409b82db03da 0x5f400f81d11152) (w 0x154086401f80aa 0x207a015c1a5048e 0x44371402f8a46 0x1d7437286c10d02))) (q (q (w 0x1b6a008c82707de 0x54019c6e30286 0x4634084bb0022 0x1b6c36082630055) (w 0x5441389510dca 0x1a043dd80150066 0x1b2c01086e70022 0x7ec0d4856a8023)) (q (w 0x1b440898033057a 0x1a0400886e7004e 0x1b9c04a86e711aa 0x1a42010c6dd0023) (w 0x943674027931e 0x1a72019c0110057 0x24403a850b131e 0x2cc373868d0066)))) (q (q (q (w 0xce01082ff010a 0x1b0201bc401021d 0x1bb201dc2a10e0e 0x263c3454027804e) (w 0x2cc01380330d8e 0xb24285814d0076 0x209c0458091059e 0xac373800910ae)) (q (w 0x4401240278022 0xc9c01380368067 0x9e00886e7020e 0x4401380150055) (w 0x2c437340278dce 0x3f423482068057 0xa7c03882ce806f 0x1a5403a868c8077))) (q (q (w 0x21401d80370166 0x22c010802b05fe 0x1b9c00488570d82 0x9c373809f0a9e) (w 0x13ac1cd8098804f 0x5c1ab808700ba 0x3440c6812d060a 0x19e421c86e90862)) (q (w 0xf7c2b8868d0d2a 0xbfc0f3881905de 0x169c0048011064e 0x177431988270dca) (w 0x1b9c0138021060e 0x42c4c7807c802f 0x1dac3464037820e 0x155401b80a70166))))) (q (q (q (q (w 0xfe429b850b0a1e 0x169c36d80170da2 0x9c37383070bba 0xcc2aa40178d82) (w 0x2442b80168067 0x8c01040178dce 0x1b0200bc017004e 0x8400b802b0062)) (q (w 0x9e00a86ca8047 0x1b4201bc6e70046 0x15c4374807911be 0x4437380370046) (w 0xde0a6861e8047 0x187c1af84430df5 0x15400f80b30d1a 0x8417f80170942))) (q (q (w 0x1b9c01189510dc6 0x1b2c0158023006e 0x2c01986e7004e 0x111c00d40118022) (w 0x460028010802f 0x6e00280950dcd 0xd41378029001d 0x22c0ea80eb01de)) (q (w 0x7e008802d018e 0x7ec010c0050dcd 0x9637480250047 0x92011c0230db9) (w 0x7c36540258ae2 0x7c01886e4803f 0x844138013026a 0x4e36080250046)))) (q (q (q (w 0x4e00989510041 0x252a00cc0110031 0x1b7200fc5330a46 0x4408140238006) (w 0x9e00881b6804b 0x6e2014c01101bd 0x440e6402b8022 0xce00880a8805b)) (q (w 0x7fa01ac01102ed 0x4412540378022 0xf600882fa8077 0xb5201fc01104e1) (w 0x4406540418022 0x11600880da8087 0xe2000c0110001 0x4406c40398022))) (q (q (w 0x1400e86e68023 0x1b9a00ec6810016 0xa8a017c005005e 0x11e083869500d2) (w 0x1b2c00a8327003d 0x12ec01780230ae2 0x4c36d80050dce 0x3a009c01d020e)) (q (w 0xa4012400f808a 0x3e021800e803b 0x1e242fc8499000d 0x10409f8116800f) (w 0x44c010401f805a 0x4406440238dba 0x461f785230056 0xe9428f807307d5))))))))) (q (q (q (q (q (w 0xa608088fb03ca 0x34016803501c9 0xdc2aa402f8002 0xde01083b107de) (w 0x24cc01d8017001d 0x19e4113812a802f 0x20c007403b8d02 0x5c013803b013a)) (q (w 0x1f5c02381750032 0x1b441ab805505ae 0x1ba446a837f0866 0x126c29181a50ae2) (w 0x1b6c01088270dca 0x6c34086e3006e 0x28200bc0130046 0x15c4374802d014e))) (q (q (w 0x2354368805505ae 0x1a0400b86c10072 0x126c01b86db0036 0x8441386e50dc6) (w 0x5e00986cb0046 0x107420f82fd10e9 0x1f9c186804d02f2 0x88416b80490fae)) (q (w 0x1540d2868d0dc6 0x1b6a00cc0130d02 0x235436880190ed2 0x8441386e50ae2) (w 0x1b2c00d801700fa 0x107c00340278046 0x1f9c2d085a5083a 0x12402a85710222)))) (q (q (q (w 0x1b6c368822105ae 0x1b04006801111aa 0x6c340807d004e 0x8c36580170d1a) (w 0x8441386e50dc6 0x6942bc40078026 0x5d401480f0801b 0xcc053800f09ca)) (q (w 0xf4015801f006a 0x19e40a9800d0d82 0x59401f816f0d2a 0x1b94371852308ae) (w 0x8c00a8055104e 0x1da436d80010d02 0x360098021000e 0x4643f382730d29))) (q (q (w 0x102007c0010d02 0x10843748019029a 0xb5c3408055001e 0x4110868d0dc6) (w 0xbc36040018026 0x1da436d800d0002 0x209c3728007002a 0x636e80230042)) (q (w 0x12644bc810511e5 0x1e00982ff08a2 0x153c006c2eb0001 0x206c082884e801f) (w 0x4c24c82ff0f12 0x42405380248023 0x56402880110b42 0x1a3434a864d0cf2))))) (q (q (q (w 0x1444003801d0886 0xc4048808b0012 0x342a683d70016 0x1b8c41386e50002) (w 0x4c0078021002a 0x6741598284800f 0x1e2440c884f0d2a 0xac00086e30dfe)) (q (w 0x29c01640098026 0x15400485a10212 0x149430f8091029a 0x5437280070d82) (w 0x2c0078021104e 0x27a003c00107ae 0x1b9c41386e5015e 0x1b6c00186e3000a))) (w 0x98001000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u63 := (R (R (R Z4140 u48 48) u112 112) u127 127)
  have good : Claims4 f s2652493 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1109 85),(R Z2271 u112 112),Z3665⟩,⟨(R Z326 u5 5),(R (R Z1367 u11 11) u59 59),(R Z2615 u59 59),(R (R Z3931 u48 48) u112 112)⟩,⟨Z558,Z1774,(R u57 Z2925 57),Z558⟩,⟨Z903,(R u37 Z1972 37),Z3325,Z903⟩⟩,⟨⟨(R u65 Z65 65),Z1188,Z2348,Z3724⟩,⟨(R u65 Z437 65),Z1553,Z2657,Z4018⟩,⟨(R Z614 u92 92),(R Z1814 u97 97),(R u121 Z3027 121),(R Z614 u92 92)⟩,⟨Z943,(R u120 Z2056 120),Z3432,Z943⟩⟩,⟨⟨Z139,(R u120 Z1227 120),Z2400,Z3789⟩,⟨Z478,(R u64 Z1610 64),Z2687,(R (R Z4056 u48 48) u112 112)⟩,⟨Z724,Z1862,(R u57 Z3112 57),Z724⟩,⟨Z989,(R (R Z2140 u44 44) u58 58),Z3515,Z989⟩⟩,⟨⟨Z175,(R (R Z1310 u28 28) u58 58),Z2551,Z3864⟩,⟨Z505,(R Z1734 u33 33),(R Z2804 u117 117),Z4126⟩,⟨(R Z800 u48 48),(R u37 Z1910 37),(R u64 (R u63 Z3214 63) 64),(R Z800 u48 48)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2217,Z3613,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R u37 Z2278 37),Z3689⟩,⟨Z335,(R Z1391 u92 92),Z2641,Z3938⟩,⟨(R (R Z587 u11 11) u44 44),(R Z1788 u33 33),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z587 u11 11) u44 44)⟩,⟨Z923,(R u101 Z1995 101),Z3339,Z923⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u56 56),Z2362,Z3756⟩,⟨Z460,(R u63 Z1571 63),Z2667,(R (R Z4025 u48 48) u112 112)⟩,⟨Z619,Z1821,(R u121 Z3040 121),Z619⟩,⟨Z956,(R u57 Z2070 57),Z3439,Z956⟩⟩,⟨⟨Z150,(R u57 Z1242 57),(R (R Z2431 u112 112) u127 127),Z3817⟩,⟨Z489,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u120 Z2691 120),Z4067⟩,⟨Z770,Z1868,(R u121 Z3138 121),Z770⟩,⟨(R Z1011 u28 28),Z2156,Z3525,(R Z1011 u28 28)⟩⟩,⟨⟨Z182,(R (R Z1314 u28 28) u58 58),(R Z2565 u58 58),Z3876⟩,⟨Z542,Z1752,(R u120 Z2839 120),(R (R Z4139 u48 48) u112 112)⟩,⟨Z809,(R u101 Z1933 101),(R u63 Z3227 63),Z809⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2221,Z3637,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),(R u101 Z2313 101),Z3710⟩,⟨Z400,(R u85 Z1488 85),Z2645,Z3954⟩,⟨(R (R Z591 u28 28) u44 44),Z1799,(R u121 Z2938 121),(R (R Z591 u28 28) u44 44)⟩,⟨Z927,(R u101 Z2000 101),Z3359,Z927⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1217 120),Z2374,Z3775⟩,⟨Z469,Z1584,(R u120 Z2678 120),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z665 u69 69),(R Z1839 u44 44),(R (R Z3099 u122 122) u128 128),(R Z665 u69 69)⟩,⟨Z970,(R u121 Z2093 121),Z3475,Z970⟩⟩,⟨⟨Z159,(R u121 Z1265 121),(R u57 Z2490 57),Z3835⟩,⟨Z497,Z1712,(R (R Z2777 u53 53) u56 56),(R (R Z4105 u48 48) u112 112)⟩,⟨Z780,(R u101 Z1889 101),(R u64 Z3172 64),Z780⟩,⟨Z1018,(R Z2167 u122 122),Z3568,Z1018⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1338 u92 92) u122 122),Z2586,Z3885⟩,⟨Z546,Z1758,(R u120 Z2889 120),Z546⟩,⟨Z820,(R u101 Z1939 101),(R u64 (R u63 Z3268 63) 64),Z820⟩,⟨(R u21 Z1081 21),Z2253,Z3649,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1169 85),Z2329,Z3716⟩,⟨Z405,Z1511,Z2650,Z3974⟩,⟨Z598,Z1809,(R u121 Z2942 121),Z598⟩,⟨(R Z933 u81 81),(R u120 Z2043 120),Z3399,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1222,Z2382,Z3783⟩,⟨Z474,Z1596,Z2683,Z4048⟩,⟨Z683,Z1851,(R (R (R Z3104 u92 92) u122 122) u128 128),Z683⟩,⟨Z982,(R u121 Z2106 121),Z3496,Z982⟩⟩,⟨⟨Z164,(R u121 Z1277 121),Z2541,Z3859⟩,⟨Z501,Z1727,(R u120 Z2793 120),Z4114⟩,⟨Z788,Z1905,(R (R (R Z3206 u94 94) u122 122) u128 128),Z788⟩,⟨Z1038,(R (R Z2191 u44 44) u59 59),Z3574,Z1038⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1363 u28 28) u59 59),(R Z2592 u122 122),(R (R Z3909 u48 48) u112 112)⟩,⟨Z551,Z1765,(R (R u120 Z2909 120) u128 128),Z551⟩,⟨Z896,(R u37 Z1960 37),Z3318,Z896⟩,⟨(R u21 Z1086 21),Z2263,Z3656,(R u21 Z1086 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1128 u94 94),(R Z2272 u112 112),Z3666⟩,⟨Z331,(R Z1388 u92 92),(R Z2616 u59 59),Z3932⟩,⟨Z560,Z1775,(R u57 Z2926 57),Z560⟩,⟨(R Z906 u17 17),(R u37 Z1973 37),Z3327,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),Z1193,(R Z2353 u48 48),Z3742⟩,⟨(R u65 Z443 65),Z1559,Z2661,Z4022⟩,⟨(R Z615 u92 92),(R Z1815 u97 97),(R u121 Z3028 121),(R Z615 u92 92)⟩,⟨Z944,(R Z2059 u112 112),Z3433,Z944⟩⟩,⟨⟨Z141,(R u120 Z1228 120),(R u63 Z2401 63),Z3791⟩,⟨Z479,(R u64 Z1615 64),Z2688,Z4057⟩,⟨(R Z747 u11 11),Z1865,(R u63 (R u57 Z3118 57) 63),(R Z747 u11 11)⟩,⟨Z992,(R (R Z2141 u44 44) u58 58),Z3517,Z992⟩⟩,⟨⟨Z176,(R (R Z1311 u28 28) u58 58),Z2557,Z3866⟩,⟨Z506,(R Z1735 u33 33),Z2806,(R (R Z4133 u48 48) u112 112)⟩,⟨Z805,(R u37 Z1911 37),(R u64 (R u63 Z3219 63) 64),Z805⟩,⟨(R u85 Z1060 85),Z2218,Z3620,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R u37 Z2287 37),Z3696⟩,⟨(R Z350 u69 69),(R Z1392 u92 92),Z2642,Z3945⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1796,(R u121 Z2935 121),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,⟨Z924,(R u101 Z1996 101),Z3341,Z924⟩⟩,⟨⟨(R u65 Z71 65),Z1213,Z2365,Z3763⟩,⟨Z463,(R u63 Z1572 63),(R u120 Z2674 120),Z4026⟩,⟨Z622,Z1822,(R u121 Z3041 121),Z622⟩,⟨Z967,(R u57 Z2074 57),Z3465,Z967⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R (R Z2432 u112 112) u127 127),Z3823⟩,⟨Z491,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u120 Z2692 120),(R (R Z4070 u48 48) u112 112)⟩,⟨Z772,Z1869,(R (R Z3155 u117 117) u127 127),Z772⟩,⟨(R Z1013 u28 28),Z2161,Z3545,(R Z1013 u28 28)⟩⟩,⟨⟨Z183,Z1322,(R Z2567 u58 58),Z3880⟩,⟨Z543,Z1753,(R u120 Z2842 120),Z4141⟩,⟨Z811,(R u101 Z1934 101),(R u63 Z3231 63),Z811⟩,⟨(R u21 Z1077 21),Z2222,Z3639,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R u101 Z2316 101),Z3712⟩,⟨Z402,(R Z1496 u94 94),Z2646,Z3969⟩,⟨Z592,Z1800,(R u121 Z2939 121),Z592⟩,⟨Z929,Z2009,Z3372,Z929⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1218 120),Z2375,Z3776⟩,⟨Z471,Z1585,(R u120 Z2679 120),Z4042⟩,⟨Z671,(R Z1842 u44 44),(R (R (R Z3100 u92 92) u122 122) u128 128),Z671⟩,⟨Z971,(R u121 Z2096 121),Z3488,Z971⟩⟩,⟨⟨Z160,(R u121 Z1268 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3841⟩,⟨Z498,Z1723,(R u120 Z2790 120),Z4106⟩,⟨Z782,(R u101 Z1891 101),Z3178,Z782⟩,⟨Z1019,(R Z2168 u122 122),Z3569,Z1019⟩⟩,⟨⟨Z285,(R (R Z1339 u94 94) u122 122),(R Z2588 u122 122),Z3886⟩,⟨Z547,(R Z1760 u97 97),(R u120 Z2897 120),Z547⟩,⟨(R Z825 u112 112),(R u101 Z1940 101),(R u64 (R u63 Z3271 63) 64),(R Z825 u112 112)⟩,⟨(R u21 Z1083 21),Z2257,Z3651,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1171 85),Z2335,Z3718⟩,⟨Z406,Z1512,Z2651,Z3978⟩,⟨Z604,Z1810,(R u121 Z2943 121),Z604⟩,⟨(R Z934 u81 81),(R u120 Z2047 120),Z3408,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1223 120),(R u63 Z2394 63),Z3784⟩,⟨Z475,(R Z1605 u127 127),(R u120 Z2684 120),Z4053⟩,⟨Z701,Z1855,Z3105,Z701⟩,⟨(R Z983 u81 81),Z2117,Z3508,(R Z983 u81 81)⟩⟩,⟨⟨Z172,(R u121 Z1280 121),Z2544,Z3861⟩,⟨Z502,Z1728,(R u120 Z2794 120),(R (R Z4115 u48 48) u112 112)⟩,⟨Z789,(R u37 Z1906 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z789⟩,⟨(R Z1039 u92 92),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3577,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2593 u122 122),Z3923⟩,⟨Z554,Z1770,(R (R u120 Z2910 120) u128 128),Z554⟩,⟨Z897,(R u37 Z1961 37),Z3319,Z897⟩,⟨(R u85 Z1103 85),Z2264,Z3658,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R Z2274 u112 112),Z3668⟩,⟨Z333,(R Z1389 u92 92),(R Z2618 u59 59),Z3933⟩,⟨Z564,Z1782,(R u57 Z2927 57),Z564⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),Z3328,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),Z1194,Z2354,Z3746⟩,⟨Z455,(R u63 Z1560 63),Z2662,Z4023⟩,⟨(R Z616 u92 92),(R Z1817 u97 97),(R u121 Z3029 121),(R Z616 u92 92)⟩,⟨Z945,Z2064,Z3436,Z945⟩⟩,⟨⟨Z147,Z1235,Z2421,Z3792⟩,⟨Z480,Z1640,Z2689,Z4058⟩,⟨(R Z749 u11 11),Z1866,(R u57 Z3124 57),(R Z749 u11 11)⟩,⟨Z993,(R (R Z2143 u44 44) u58 58),Z3521,Z993⟩⟩,⟨⟨Z177,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3868⟩,⟨Z507,Z1749,(R u63 Z2823 63),(R (R Z4134 u48 48) u112 112)⟩,⟨Z806,(R u37 Z1913 37),(R u64 (R u63 Z3221 63) 64),Z806⟩,⟨(R u85 Z1062 85),Z2219,Z3632,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R u101 Z2304 101),Z3707⟩,⟨Z375,(R u21 Z1449 21),Z2643,(R (R Z3952 u48 48) u112 112)⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1797,(R u121 Z2936 121),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨Z925,(R u101 Z1998 101),Z3351,Z925⟩⟩,⟨⟨Z88,(R u120 Z1215 120),Z2372,Z3773⟩,⟨Z465,Z1580,Z2676,Z4027⟩,⟨Z648,Z1828,Z3052,Z648⟩,⟨Z968,(R u57 Z2076 57),Z3467,Z968⟩⟩,⟨⟨Z156,(R u57 Z1248 57),(R (R Z2433 u112 112) u127 127),Z3830⟩,⟨Z492,(R (R Z1656 u94 94) u128 128),Z2693,Z4071⟩,⟨Z777,Z1870,Z3158,Z777⟩,⟨(R Z1014 u28 28),(R Z2164 u122 122),Z3563,(R Z1014 u28 28)⟩⟩,⟨⟨Z186,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2580,Z3881⟩,⟨Z544,Z1754,(R (R Z2858 u117 117) u127 127),Z4152⟩,⟨Z815,(R u101 Z1936 101),(R u63 (R Z3237 u59 59) 63),Z815⟩,⟨(R u21 Z1078 21),Z2251,Z3644,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R u101 Z2320 101),Z3713⟩,⟨Z403,Z1501,Z2647,(R (R Z3972 u48 48) u112 112)⟩,⟨Z595,Z1801,(R u121 Z2940 121),Z595⟩,⟨(R Z930 u81 81),Z2011,Z3384,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R Z2377 u112 112),Z3780⟩,⟨Z472,Z1587,(R u120 Z2680 120),Z4043⟩,⟨Z677,(R Z1843 u44 44),(R (R (R Z3101 u92 92) u122 122) u128 128),Z677⟩,⟨Z972,(R u121 Z2100 121),Z3489,Z972⟩⟩,⟨⟨Z161,(R u121 Z1271 121),(R u121 Z2516 121),Z3854⟩,⟨Z499,Z1724,(R u120 Z2791 120),Z4107⟩,⟨Z783,(R u101 Z1895 101),(R Z3183 u58 58),Z783⟩,⟨(R Z1036 u92 92),(R Z2169 u122 122),Z3570,(R Z1036 u92 92)⟩⟩,⟨⟨Z287,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2589 u122 122),Z3888⟩,⟨Z548,(R Z1761 u97 97),(R (R u120 Z2906 120) u128 128),Z548⟩,⟨Z883,Z1958,(R u64 (R (R Z3290 u48 48) u56 56) 64),Z883⟩,⟨(R u21 Z1084 21),Z2258,Z3652,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,Z2336,Z3721⟩,⟨(R u1 Z414 1),Z1517,Z2655,Z3979⟩,⟨Z609,Z1811,(R u121 Z2944 121),Z609⟩,⟨Z936,(R u120 Z2049 120),Z3410,Z936⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),Z2395,Z3786⟩,⟨Z476,Z1606,(R u120 Z2685 120),Z4054⟩,⟨Z706,Z1858,(R u63 (R u57 Z3106 57) 63),Z706⟩,⟨(R Z985 u81 81),Z2135,Z3509,(R Z985 u81 81)⟩⟩,⟨⟨Z173,Z1288,Z2545,Z3862⟩,⟨Z503,Z1729,(R u120 Z2795 120),(R (R Z4124 u48 48) u112 112)⟩,⟨Z791,(R u37 Z1907 37),(R (R Z3209 u94 94) u122 122),Z791⟩,⟨(R Z1040 u92 92),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3578,(R Z1040 u92 92)⟩⟩,⟨⟨Z305,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2594,Z3924⟩,⟨Z555,Z1771,(R (R u120 Z2911 120) u128 128),Z555⟩,⟨Z898,(R u37 Z1969 37),Z3321,Z898⟩,⟨(R u85 Z1106 85),Z2265,Z3661,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1130 21),(R Z2275 u112 112),Z3670⟩,⟨Z334,(R Z1390 u92 92),(R Z2619 u59 59),Z3937⟩,⟨Z565,Z1785,(R u57 Z2928 57),Z565⟩,⟨Z920,(R u101 Z1987 101),Z3331,Z920⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2361,Z3749⟩,⟨Z459,(R u63 Z1566 63),Z2663,Z4024⟩,⟨(R Z617 u92 92),Z1818,(R u121 Z3039 121),(R Z617 u92 92)⟩,⟨Z946,(R u57 Z2067 57),Z3437,Z946⟩⟩,⟨⟨Z149,(R u57 Z1239 57),Z2426,Z3810⟩,⟨Z488,(R (R Z1653 u92 92) u94 94),(R u120 Z2690 120),Z4063⟩,⟨Z751,Z1867,(R u121 Z3137 121),Z751⟩,⟨Z995,Z2154,Z3524,Z995⟩⟩,⟨⟨Z178,(R Z1313 u58 58),(R Z2563 u58 58),Z3875⟩,⟨Z541,Z1750,(R u120 Z2838 120),(R (R Z4138 u48 48) u112 112)⟩,⟨Z808,(R u101 Z1932 101),(R u63 Z3225 63),Z808⟩,⟨(R u85 Z1066 85),Z2220,Z3635,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R u101 Z2311 101),Z3708⟩,⟨Z377,(R u21 Z1452 21),Z2644,Z3953⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1798,(R u121 Z2937 121),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,⟨Z926,(R u101 Z1999 101),Z3353,Z926⟩⟩,⟨⟨(R u1 Z91 1),Z1216,Z2373,Z3774⟩,⟨Z466,Z1582,Z2677,Z4038⟩,⟨Z656,Z1834,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z656⟩,⟨Z969,(R u57 Z2083 57),Z3469,Z969⟩⟩,⟨⟨Z158,(R u57 Z1251 57),Z2488,Z3833⟩,⟨Z495,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2753,Z4077⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3166,Z778⟩,⟨(R Z1015 u28 28),(R Z2166 u122 122),Z3564,(R Z1015 u28 28)⟩⟩,⟨⟨Z187,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2583,Z3883⟩,⟨Z545,Z1755,(R u120 Z2888 120),Z545⟩,⟨Z817,(R u101 Z1937 101),(R u64 (R u63 Z3265 63) 64),Z817⟩,⟨(R u21 Z1080 21),Z2252,Z3645,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),Z2325,Z3715⟩,⟨Z404,Z1506,Z2649,Z3973⟩,⟨Z596,Z1808,(R u121 Z2941 121),Z596⟩,⟨(R Z932 u81 81),(R (R Z2032 u48 48) u56 56),Z3390,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1221 120),(R Z2379 u112 112),Z3782⟩,⟨Z473,Z1591,Z2682,Z4047⟩,⟨Z681,(R Z1844 u44 44),(R (R Z3102 u92 92) u122 122),Z681⟩,⟨Z980,(R u121 Z2102 121),Z3491,Z980⟩⟩,⟨⟨Z163,(R u121 Z1274 121),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3858⟩,⟨Z500,Z1726,(R u120 Z2792 120),Z4111⟩,⟨Z785,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3205 u122 122) u128 128),Z785⟩,⟨(R Z1037 u92 92),Z2170,Z3572,(R Z1037 u92 92)⟩⟩,⟨⟨Z288,Z1341,(R Z2591 u122 122),Z3892⟩,⟨Z550,(R Z1763 u97 97),(R (R u120 Z2907 120) u128 128),Z550⟩,⟨Z894,(R u37 Z1959 37),Z3317,Z894⟩,⟨(R u21 Z1085 21),Z2259,Z3653,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,Z2347,Z3722⟩,⟨(R Z429 u11 11),Z1519,Z2656,Z4017⟩,⟨(R Z612 u92 92),(R Z1813 u97 97),(R (R u121 Z2945 121) u122 122),(R Z612 u92 92)⟩,⟨Z941,(R u120 Z2053 120),Z3412,Z941⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1226 120),(R u63 Z2399 63),Z3787⟩,⟨Z477,Z1609,(R u120 Z2686 120),Z4055⟩,⟨Z710,Z1859,(R u57 Z3111 57),Z710⟩,⟨(R Z988 u81 81),(R (R Z2138 u44 44) u58 58),Z3512,(R Z988 u81 81)⟩⟩,⟨⟨Z174,Z1296,Z2547,Z3863⟩,⟨Z504,Z1732,Z2797,Z4125⟩,⟨Z794,(R u37 Z1908 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z794⟩,⟨(R Z1041 u92 92),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3579,(R Z1041 u92 92)⟩⟩,⟨⟨Z309,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2604,Z3928⟩,⟨Z556,Z1773,(R u57 Z2923 57),Z556⟩,⟨Z899,(R u37 Z1970 37),Z3322,Z899⟩,⟨(R u85 Z1108 85),Z2269,Z3663,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
