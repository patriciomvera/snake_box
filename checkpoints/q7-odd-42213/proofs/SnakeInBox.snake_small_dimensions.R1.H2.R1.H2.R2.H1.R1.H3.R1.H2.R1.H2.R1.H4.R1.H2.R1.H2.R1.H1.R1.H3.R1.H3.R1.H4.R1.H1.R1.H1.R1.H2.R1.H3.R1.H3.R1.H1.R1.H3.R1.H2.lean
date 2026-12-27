import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2724459 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685107379) (lf 2056427) (lf 123157382692916)) (node (lf 10256777031044682629126) (lf 1153027620231053472) (lf 8523833403) (lf 16108052592)) (node (lf 1335331) (lf 8781650092566125265038) (lf 3506487) (lf 1335331)) (node (lf 15906250925) (lf 53332690001951) (lf 138548935098396) (lf 15906250925))) (node (node (lf 13221798021) (lf 139100906021045) (lf 69826572574823) (lf 12885450816)) (node (lf 1228936) (lf 15369543813) (lf 1153060609606779068) (lf 1228936)) (node (lf 125905692598437) (lf 8855446076609906966672) (lf 3318163) (lf 125905692598437)) (node (lf 1450033) (lf 140202699579599) (lf 131951999451166) (lf 1450033))) (node (node (lf 1122437) (lf 35738356211743) (lf 132507192107217) (lf 15435874371)) (node (lf 105014166282391) (lf 13356277897) (lf 141304358904033) (lf 105014166282391)) (node (lf 127005875314855) (lf 999917328870719638) (lf 3539325) (lf 127005875314855)) (node (lf 8855301943827497320592) (lf 1153045214564941984) (lf 15033172003) (lf 8855301943827497320592))) (node (node (lf 7674638256168252850312) (lf 9371810785588751483038) (lf 2023603) (lf 139652339056726)) (node (lf 10805829789) (lf 1053962173398220994) (lf 3547567) (lf 10805829789)) (node (lf 792726454291169416) (lf 68725987057693) (lf 131951059927056) (lf 792726454291169416)) (node (lf 103366241173668) (lf 1071983720075411622) (lf 105564391079976) (lf 103366241173668)))) (node (node (node (lf 1597573) (lf 12550824091) (lf 139104396091621) (lf 131953475846196)) (node (lf 10671546503) (lf 680003) (lf 17114816731) (lf 138554572243056)) (node (lf 811043) (lf 16174948559) (lf 3440961) (lf 811043)) (node (lf 15906349229) (lf 123710025195735) (lf 92369580261406) (lf 15906349229))) (node (node (lf 11208302727) (lf 139101174472885) (lf 132507192058031) (lf 125357211287616)) (node (lf 120407194837147) (lf 1630279) (lf 1720444884832075838) (lf 120407194837147)) (node (lf 125906229502117) (lf 1728659) (lf 3309933) (lf 125906229502117)) (node (lf 106114751783081) (lf 9371954918371161129118) (lf 11275624488) (lf 106114751783081))) (node (node (lf 1384585) (lf 106115691405495) (lf 1153054011731837104) (lf 16107724912)) (node (lf 122606218043535) (lf 13289160840) (lf 141304224686273) (lf 122606218043535)) (node (lf 127005875298439) (lf 794711) (lf 3441023) (lf 127005875298439)) (node (lf 3691405331) (lf 1876069) (lf 15435874339) (lf 3691405331))) (node (node (lf 12013723795) (lf 1441187619047702560) (lf 1859795) (lf 131956428636256)) (node (lf 15100813471) (lf 15906513101) (lf 3277079) (lf 15100813471)) (node (lf 96768365985928) (lf 16980353243) (lf 10940022812) (lf 96768365985928)) (node (lf 1396149973036711974) (lf 6913040425) (lf 123156577386536) (lf 1396149973036711974)))) (node (node (node (lf 1335443) (lf 35738221977629) (lf 139104396091565) (lf 12214362166)) (node (lf 14429642887) (lf 1728707) (lf 1711436586065690684) (lf 14429642887)) (node (lf 1859747) (lf 15101206733) (lf 3195211) (lf 1859747)) (node (lf 7449468967) (lf 140202833862871) (lf 10603749406) (lf 7449468967))) (node (node (lf 13355901063) (lf 139100905971885) (lf 140203773452495) (lf 138551351017536)) (node (lf 981886983952629915) (lf 15503909063) (lf 9445881521099734106302) (lf 981886983952629915)) (node (lf 8412526040113556504708) (lf 14765670596) (lf 3391859) (lf 8412526040113556504708)) (node (lf 106114751766697) (lf 12986944728738600452128) (lf 12215148598) (lf 106114751766697))) (node (node (lf 113809185431687) (lf 106115691372703) (lf 1153054011597390000) (lf 17047249022)) (node (lf 1318945) (lf 1695949) (lf 1157564759124213952) (lf 1318945)) (node (lf 8486322024707295297670) (lf 14832853203) (lf 86871082516496) (lf 8486322024707295297670)) (node (lf 12550856883) (lf 129757741858980) (lf 16107044899) (lf 12550856883))) (node (node (lf 29139004465157) (lf 106115691323553) (lf 17114783975) (lf 15772450916)) (node (lf 15100813469) (lf 7449862223) (lf 3195179) (lf 15100813469)) (node (lf 1532077) (lf 15101304989) (lf 105563585773596) (lf 1532077)) (node (lf 135802505322647) (lf 827433) (lf 131952670539816) (lf 135802505322647)))) (node (node (node (lf 11074084997) (lf 106115557187765) (lf 8855504637150434525356) (lf 126456051843126)) (node (lf 7896026205551422750854) (lf 15369609413) (lf 141304224522429) (lf 7896026205551422750854)) (node (lf 55528894275589) (lf 16175079633) (lf 3490135) (lf 55528894275589)) (node (lf 12819226791) (lf 140202833862815) (lf 125354929586206) (lf 12819226791))) (node (node (lf 1122439) (lf 9298010295745849426076) (lf 9372022478413690945710) (lf 15033172035)) (node (lf 990895282651873420) (lf 118211393151111) (lf 9408965512754617893054) (lf 990895282651873420)) (node (lf 100617059377319) (lf 1802436) (lf 3375485) (lf 100617059377319)) (node (lf 132504104607913) (lf 123709890896033) (lf 1335363) (lf 132504104607913))) (node (node (lf 783713206245908614) (lf 105015911309471) (lf 1666398938913718322) (lf 14362173526)) (node (lf 53330676293663) (lf 1794255) (lf 3260675) (lf 53330676293663)) (node (lf 97318121824421) (lf 14698569883) (lf 9664225296) (lf 97318121824421)) (node (lf 1387141674136125460) (lf 1892455) (lf 17046683683) (lf 1387141674136125460))) (node (node (lf 47832446984211) (lf 141300197630113) (lf 16577781943) (lf 15772467302)) (node (lf 15100813457) (lf 14966972615) (lf 3522869) (lf 15100813457)) (node (lf 1053944579064430754) (lf 16980353181) (lf 123155772080156) (lf 1053944579064430754)) (node (lf 1107989974220161174) (lf 1007723) (lf 105565196386356) (lf 1107989974220161174))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 1941613) (lf 125356405981236)) (node (lf 10671546515) (lf 1153027620096835744) (lf 17114833147) (lf 16912449643)) (node (lf 303139) (lf 1712209) (lf 3522871) (lf 303139)) (node (lf 12684992677) (lf 69825498701855) (lf 139648446742556) (lf 12684992677))) (node (node (lf 882795696314450053) (lf 139100906021021) (lf 110620845065368920025317422) (lf 13087801408)) (node (lf 10738647176) (lf 15369609413) (lf 1139548160517701820) (lf 10738647176)) (node (lf 99517145063557) (lf 1728595) (lf 3490145) (lf 99517145063557)) (node (lf 35737416622121) (lf 122609976598687) (lf 138549069316126) (lf 35737416622121))) (node (node (lf 11342520453) (lf 69823350956087) (lf 141303419363537) (lf 15436636262)) (node (lf 122606352326807) (lf 13960265924) (lf 141304358904001) (lf 122606352326807)) (node (lf 127004935774343) (lf 1108007568553951382) (lf 3359103) (lf 127004935774343)) (node (lf 1466419) (lf 1153045214564843680) (lf 15033720928) (lf 1466419))) (node (node (lf 1204243) (lf 9371806279240076607646) (lf 2056419) (lf 125359358771296)) (node (lf 123705863954589) (lf 7315628109) (lf 3383707) (lf 123705863954589)) (node (lf 96768366002340) (lf 68725718491165) (lf 139647641436176) (lf 96768366002340)) (node (lf 12617949348) (lf 1108012517094375590) (lf 11274838056) (lf 12617949348)))) (node (node (node (lf 1204359) (lf 1548349) (lf 132507057823949) (lf 138550545711156)) (node (lf 12282224791) (lf 811075) (lf 17114816699) (lf 139654083887216)) (node (lf 1351843) (lf 14027448465) (lf 3506497) (lf 1351843)) (node (lf 15906218125) (lf 140202833862875) (lf 98966650126366) (lf 15906218125))) (node (node (lf 13355786375) (lf 106115557073053) (lf 140203907735759) (lf 126456722931776)) (node (lf 120407060603027) (lf 14430101703) (lf 1720444884831944766) (lf 120407060603027)) (node (lf 125906229436549) (lf 14698602707) (lf 3211631) (lf 125906229436549)) (node (lf 132503030849705) (lf 9371950412022486253726) (lf 12080021539) (lf 132503030849705))) (node (node (lf 86321394720901) (lf 106115691405471) (lf 1085498367919390896) (lf 16912449603)) (node (lf 122608365592727) (lf 13960265864) (lf 141304224555201) (lf 122608365592727)) (node (lf 6715398561535624495238) (lf 23086235734) (lf 3506559) (lf 6715398561535624495238)) (node (lf 12282405043) (lf 7315693605) (lf 15436374118) (lf 12282405043))) (node (node (lf 14161240211) (lf 1441187619047604256) (lf 1859763) (lf 138553498501216)) (node (lf 123708011454623) (lf 14832738501) (lf 3309861) (lf 123708011454623)) (node (lf 385069) (lf 14832853149) (lf 92369446043676) (lf 385069)) (node (lf 1396149973036711958) (lf 925799) (lf 125355600674856) (lf 1396149973036711958)))) (node (node (node (lf 1597587) (lf 68723839311925) (lf 132507057627309) (lf 117659958689846)) (node (lf 14429905047) (lf 1859779) (lf 1711436586065559612) (lf 14429905047)) (node (lf 1351717) (lf 16174948557) (lf 3244363) (lf 1351717)) (node (lf 11879702695) (lf 123710025162911) (lf 13087522846) (lf 11879702695))) (node (node (lf 13356032135) (lf 139100905971869) (lf 140203773452463) (lf 139650862661696)) (node (lf 981886983818403986) (lf 14430036103) (lf 9445881521099733975230) (lf 981886983818403986)) (node (lf 1368103) (lf 1802450) (lf 3252619) (lf 1368103)) (node (lf 132503030833321) (lf 141302345490653) (lf 12885426211) (lf 132503030833321))) (node (node (lf 113810124972175) (lf 140200686117047) (lf 1007699) (lf 123159664394326)) (node (lf 35736342749213) (lf 1679555) (lf 1157563658807279808) (lf 35736342749213)) (node (lf 1384489) (lf 14832853147) (lf 9663963152) (lf 1384489)) (node (lf 12282388627) (lf 125909249589412) (lf 16107462768) (lf 12282388627))) (node (node (lf 1243008891726479364) (lf 106115557105825) (lf 17114783959) (lf 131956697071716)) (node (lf 123705863938193) (lf 14027448519) (lf 3375413) (lf 123705863938193)) (node (lf 1925293) (lf 139103322218701) (lf 10469531676) (lf 1925293)) (node (lf 135801968320663) (lf 925737) (lf 138549740404776) (lf 135801968320663)))) (node (node (node (lf 13221568645) (lf 106115557187741) (lf 9298240007368015970476) (lf 131953610063926)) (node (lf 10805764233) (lf 13758931077) (lf 139104127525053) (lf 10805764233)) (node (lf 88255274378863047984037892) (lf 15101206673) (lf 3539287) (lf 88255274378863047984037892)) (node (lf 11745419407) (lf 140202699612375) (lf 126454441230366) (lf 11745419407))) (node (node (lf 11342520455) (lf 1564735) (lf 1974385) (lf 15033983072)) (node (lf 990895282853224588) (lf 127008023044231) (lf 141304359002353) (lf 990895282853224588)) (node (lf 96218610196615) (lf 1761367) (lf 3391869) (lf 96218610196615)) (node (lf 132503030800529) (lf 141302345474209) (lf 1597603) (lf 132503030800529))) (node (node (lf 7674566190327676371080) (lf 140200551866551) (lf 2056439) (lf 15772336214)) (node (lf 35736342732817) (lf 1925327) (lf 3293443) (lf 35736342732817)) (node (lf 92919941079177) (lf 9224371956933029675162) (lf 117657408552976) (lf 92919941079177)) (node (lf 103366241173668) (lf 7449927719) (lf 17046986878) (lf 103366241173668))) (node (node (lf 30238650327047) (lf 869299194305052832) (lf 16577650871) (lf 131956831289446)) (node (lf 15101075617) (lf 16040714439) (lf 3359031) (lf 15101075617)) (node (lf 3288703013) (lf 9298167940976811278492) (lf 125354795368476) (lf 3288703013)) (node (lf 1107986125593821334) (lf 1941739) (lf 12080144436) (lf 1107986125593821334))))) (node (node (node (node (lf 1204357) (lf 16845873339) (lf 68727060930661) (lf 126455917625396)) (node (lf 12282159251) (lf 1597507) (lf 16980599003) (lf 16913358972)) (node (lf 319523) (lf 62128917192721) (lf 3375425) (lf 319523)) (node (lf 11611185293) (lf 69825364418591) (lf 10603487262) (lf 11611185293))) (node (node (lf 2617434119) (lf 106115557138605) (lf 140203907735783) (lf 117660629778496)) (node (lf 1310856) (lf 13758931077) (lf 1153060608667254972) (lf 1310856)) (node (lf 125906229469349) (lf 1761491) (lf 3514795) (lf 125906229469349)) (node (lf 35737416572945) (lf 140202699579551) (lf 139648580960286) (lf 35737416572945))) (node (node (lf 11342585993) (lf 69823350956063) (lf 141303419347153) (lf 1925187)) (node (lf 122608365609119) (lf 114362498449544) (lf 141304358772929) (lf 122608365609119)) (node (lf 100617059360903) (lf 1108003719927611542) (lf 3383707) (lf 100617059360903)) (node (lf 3691421747) (lf 1153045214430625952) (lf 15301640227) (lf 3691421747))) (node (node (lf 1543675923) (lf 1581121) (lf 2056403) (lf 126458870415456)) (node (lf 10805829777) (lf 14027432133) (lf 3178773) (lf 10805829777)) (node (lf 92919873962120) (lf 15101305051) (lf 86871887822876) (lf 92919873962120)) (node (lf 1499191) (lf 1108016365720617126) (lf 13087604776) (lf 1499191)))) (node (node (node (lf 1335431) (lf 35738222026805) (lf 132507057823917) (lf 139650057355316)) (node (lf 14429708439) (lf 1614019) (lf 2072701) (lf 139654889193596)) (node (lf 1368227) (lf 132506252353743) (lf 3522881) (lf 1368227)) (node (lf 3288719399) (lf 123710025195679) (lf 100066161770526) (lf 3288719399))) (node (node (lf 10134610055) (lf 139101174472877) (lf 140203907735727) (lf 15772155968)) (node (lf 120407194820755) (lf 15503843527) (lf 1720444884026638398) (lf 120407194820755)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 3285391) (lf 6641602578041397330052)) (node (lf 132504104607919) (lf 1843297) (lf 12080930868) (lf 132504104607919))) (node (node (lf 918828892453732493) (lf 140200686117051) (lf 9445818464107209818288) (lf 16913031292)) (node (lf 8191075032088930599054) (lf 13960249480) (lf 141303419248833) (lf 8191075032088930599054)) (node (lf 8486322024707362447522) (lf 6376104027) (lf 3539327) (lf 8486322024707362447522)) (node (lf 12550840499) (lf 13134568224772871192612) (lf 1925155) (lf 12550840499))) (node (node (lf 945853788618670227) (lf 1441187618913386528) (lf 1728691) (lf 139653010145376)) (node (lf 10805813393) (lf 15906480325) (lf 3211559) (lf 10805813393)) (node (lf 10994736881380318609442) (lf 15101305037) (lf 98966515908636) (lf 10994736881380318609442)) (node (lf 1396146124410372118) (lf 843817) (lf 126455112319016) (lf 1396146124410372118)))) (node (node (node (lf 873787397950718084) (lf 68723839311901) (lf 139104127590605) (lf 123157516910646)) (node (lf 118209782145171) (lf 1613893) (lf 1711436585126035516) (lf 118209782145171)) (node (lf 55528894308389) (lf 132506252353741) (lf 3293515) (lf 55528894308389)) (node (lf 12819243183) (lf 140202833862863) (lf 117658348077086) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 139100905906333) (lf 9372026984762366017742) (lf 14362001475)) (node (lf 1286173) (lf 15503777927) (lf 9445881521099197104318) (lf 1286173)) (node (lf 56628540203047) (lf 1720516) (lf 3449251) (lf 56628540203047)) (node (lf 132504104607917) (lf 123710025212065) (lf 12886237248) (lf 132504104607917))) (node (node (lf 113810124955783) (lf 106115691307167) (lf 1007667) (lf 125358687682646)) (node (lf 53328528793629) (lf 1794253) (lf 3162371) (lf 53328528793629)) (node (lf 26940786663461) (lf 14967070931) (lf 92368640737296) (lf 26940786663461)) (node (lf 1482805) (lf 1062975421309026468) (lf 16912449571) (lf 1482805))) (node (node (lf 1237015) (lf 141300197728433) (lf 17114783927) (lf 138553766936676)) (node (lf 123708011454621) (lf 14966989007) (lf 3391797) (lf 123708011454621)) (node (lf 1532079) (lf 16980353229) (lf 13087506460) (lf 1532079)) (node (lf 855784546461073558) (lf 893035) (lf 139649252048936) (lf 855784546461073558)))) (node (node (node (lf 11074117765) (lf 139101174472891) (lf 9298226494919463764140) (lf 138550679928886)) (node (lf 10738647176) (lf 1876165) (lf 1153060609606910172) (lf 10738647176)) (node (lf 99517413531813) (lf 16174948497) (lf 3211609) (lf 99517413531813)) (node (lf 16040452263) (lf 122610245099679) (lf 10604077086) (lf 16040452263))) (node (node (lf 9731907717) (lf 69823350956091) (lf 7584211025) (lf 15301640259)) (node (lf 1302559) (lf 8486466157489704943750) (lf 141304359002337) (lf 1302559)) (node (lf 127005338443943) (lf 12617996332616565440534) (lf 3416479) (lf 127005338443943)) (node (lf 7084346957107568115856) (lf 1153045214564942032) (lf 14362001443) (lf 7084346957107568115856))) (node (node (lf 7674638247921714299016) (lf 140200551833775) (lf 2023651) (lf 131955757547606)) (node (lf 53330676293661) (lf 1794243) (lf 3449251) (lf 53330676293661)) (node (lf 97318121824393) (lf 1810525) (lf 123154966773776) (lf 97318121824393)) (node (lf 12617949362) (lf 1108016365720846534) (lf 98967321215016) (lf 12617949362))) (node (node (lf 47832447049751) (lf 1153027620231151792) (lf 2056315) (lf 138553901154406)) (node (lf 123708011454609) (lf 16040845519) (lf 3408183) (lf 123708011454609)) (node (lf 7315267629) (lf 1826911) (lf 126454307012636) (lf 7315267629)) (node (lf 1107989974220062870) (lf 1958123) (lf 13087703092) (lf 1107989974220062870))))) (node (node (node (node (lf 1335429) (lf 12819325083) (lf 110016382146554406048989228) (lf 15772057652)) (node (lf 14429642899) (lf 581699) (lf 16980598971) (lf 17047576702)) (node (lf 417827) (lf 15101206735) (lf 3408193) (lf 417827)) (node (lf 15906218149) (lf 69825364353055) (lf 10940039198) (lf 15906218149))) (node (node (lf 10134560903) (lf 106115557138589) (lf 132507192058063) (lf 123158187999296)) (node (lf 87421711769747) (lf 15369543813) (lf 2089087) (lf 87421711769747)) (node (lf 125905424130181) (lf 1794259) (lf 3391845) (lf 125905424130181)) (node (lf 62126769446929) (lf 140202699514015) (lf 11274616867) (lf 62126769446929))) (node (node (lf 1187977) (lf 69823216672799) (lf 1153054011731837136) (lf 16107044931)) (node (lf 105014031999119) (lf 114362498449544) (lf 141304224686305) (lf 105014031999119)) (node (lf 127005875364007) (lf 1108007568553853078) (lf 3408255) (lf 127005875364007)) (node (lf 3959857203) (lf 15504023779) (lf 15302156388) (lf 3959857203))) (node (node (lf 10403111059) (lf 1441187619047702576) (lf 2056371) (lf 15772418144)) (node (lf 12953329823) (lf 14832771277) (lf 3195157) (lf 12953329823)) (node (lf 96768366002312) (lf 139103322218715) (lf 10469269532) (lf 96768366002312)) (node (lf 11437260579116744491030) (lf 843877) (lf 117659019165736) (lf 11437260579116744491030)))) (node (node (node (lf 1597575) (lf 35738221977645) (lf 139104396091597) (lf 105565330604086)) (node (lf 12282159239) (lf 1630403) (lf 1711436586065690716) (lf 12282159239)) (node (lf 1466531) (lf 123709085573265) (lf 3547567) (lf 1466531)) (node (lf 7449485359) (lf 123710025162959) (lf 105563719991326) (lf 7449485359))) (node (node (lf 11208417415) (lf 103915996946589) (lf 132507191861423) (lf 131954281152576)) (node (lf 981871590655615122) (lf 13893165191) (lf 9445881521099734106334) (lf 981871590655615122)) (node (lf 8412490009117514285188) (lf 14698569875) (lf 3359091) (lf 8412490009117514285188)) (node (lf 132503030849681) (lf 6510338081) (lf 12214255651) (lf 132503030849681))) (node (node (lf 918828892453707908) (lf 106115691372719) (lf 1153054011731607728) (lf 17046683715)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 1157564759124345024) (lf 8191210140627843072142)) (node (lf 8486285992611741450374) (lf 14967087323) (lf 85771570872336) (lf 8486285992611741450374)) (node (lf 12148170899) (lf 129757741859012) (lf 1925283) (lf 12148170899))) (node (node (lf 29139004465171) (lf 106115691421873) (lf 1126035161941164210) (lf 126459138850916)) (node (lf 12953329821) (lf 15906611405) (lf 3309863) (lf 12953329821)) (node (lf 1433773) (lf 16980386013) (lf 100066027552796) (lf 1433773)) (node (lf 1396149973036613654) (lf 925797) (lf 15771959336) (lf 1396149973036613654)))) (node (node (node (lf 2483200005) (lf 68723570810909) (lf 139104127590573) (lf 125356540198966)) (node (lf 118209782145159) (lf 1679557) (lf 141304224653501) (lf 118209782145159)) (node (lf 55528894341157) (lf 123709085556881) (lf 3424599) (lf 55528894341157)) (node (lf 16040468655) (lf 123710025097375) (lf 123155906297886) (lf 16040468655))) (node (node (lf 11342520455) (lf 9298023808194401632412) (lf 9372026984762365821102) (lf 14362894422)) (node (lf 121508719763613) (lf 127008023109831) (lf 9445881518900173848766) (lf 121508719763613)) (node (lf 88859811084653856798556166) (lf 14765670596) (lf 3219847) (lf 88859811084653856798556166)) (node (lf 132503030833297) (lf 123710025113761) (lf 1597475) (lf 132503030833297))) (node (node (lf 113811198828687) (lf 140200686117039) (lf 679987) (lf 126458199326806)) (node (lf 35736342749201) (lf 1695939) (lf 3187075) (lf 35736342749201)) (node (lf 2751782949) (lf 14967070875) (lf 98965710602256) (lf 2751782949)) (node (lf 1387141674136125476) (lf 129757741613220) (lf 16912769148) (lf 1387141674136125476))) (node (node (lf 30238650327059) (lf 141300197728417) (lf 16577781975) (lf 139653278580836)) (node (lf 12953329809) (lf 16040730831) (lf 3424565) (lf 12953329809)) (node (lf 1925295) (lf 14832738461) (lf 117658213859356) (lf 1925295)) (node (lf 1107989974220161190) (lf 909419) (lf 100067638165556) (lf 1107989974220161190)))) (node (node (node (lf 13221601413) (lf 103916399665309) (lf 1957999) (lf 139650191573046)) (node (lf 1310870) (lf 1613957) (lf 1153060609606910140) (lf 1310870)) (node (lf 95119098552453) (lf 132506252353681) (lf 3227993) (lf 95119098552453)) (node (lf 16040583343) (lf 140202699612319) (lf 15771877406) (lf 16040583343))) (node (node (lf 11342520453) (lf 35738356211759) (lf 7584210993) (lf 15302418532)) (node (lf 105014166282395) (lf 14027382981) (lf 141304359002305) (lf 105014166282395)) (node (lf 100616656707719) (lf 1108007568553951430) (lf 3441021) (lf 100616656707719)) (node (lf 8855301943827497320616) (lf 1013431976714698912) (lf 14362632278) (lf 8855301943827497320616))) (node (node (lf 7674638256168252850316) (lf 9371810785588751548590) (lf 2023635) (lf 138552827412566)) (node (lf 53330676293649) (lf 1925339) (lf 3514795) (lf 53330676293649)) (node (lf 97318121808009) (lf 68725718605853) (lf 125353990062096) (lf 97318121808009)) (node (lf 12148162724) (lf 1108016365720846502) (lf 100066832859176) (lf 12148162724))) (node (node (lf 47832446984199) (lf 1153027620231151776) (lf 8523849851) (lf 139653412798566)) (node (lf 8265006124671624773776) (lf 14966972559) (lf 3424567) (lf 8265006124671624773776)) (node (lf 11879686309) (lf 69825498701911) (lf 131951865233436) (lf 11879686309)) (node (lf 12819341499) (lf 1925347) (lf 117659824472116) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x34c347c24104d1 0x18941a486268d23 0x184c1a486148d27 0x7d423081fc8d2b) (w 0x7f60e581f883eb 0x91c34bc47f0955 0x93412b81788d33 0x114e22984aa849b)) (q (w 0xcfa293c53d0a4d 0x13ea34dc4730742 0xe0c34c44fb8a8a 0x1a7e29e853a8d3b) (w 0x1a86230846b07bd 0xb84027805100b9 0x12ac22a81ea80a3 0x137426f85490a02))) (q (q (w 0xb8226ec5170a32 0xcca26fc397071a 0x7140f5450188ca 0x127228cc07d0a2f) (w 0x11cc1a146a38906 0x150a353c08d0d4b 0x1aae29c86a98a8a 0x11fc1c284930956)) (q (w 0x20c04480148d5b 0xd0422f83468d5f 0xd1e1c782ab0683 0x1194358c29f0669) (w 0x92c12a81788d67 0x95629e85068497 0x165a35ac5370a21 0x28c35bc0fb01ce)))) (q (q (q (w 0x1aee18c83bc8d73 0x116235ec4830941 0xf02271c4e30a5e 0x14d427b452f898a) (w 0x1ae635c862689ef 0x1ae407d80e90b1d 0xacc01a46b98146 0x1b0615883e28d7f)) (q (w 0x13d2291c5250a45 0x148c1d8452584aa 0xac41a2454b8a96 0x1b1614b83308d87) (w 0xd02363c483093d 0x90c25546c98566 0x15162a285048d97 0x198a35ec4bd0d79))) (q (q (w 0x13ec28246cd87ce 0x1b4608e81788d9f 0x5e2369c46103b9 0xa5c19c46d58362) (w 0x1b6618c83c48daf 0x9f236dc1cf03b9 0xacc00a46dd8372 0x1b8619283328dbf)) (q (w 0x1282371c47503f1 0xe9435346e58466 0x1a9e1bc8332874b 0xb2a373c0e10b11) (w 0x5e2374c2c905ca 0x14f427a46eb82fe 0x1bb61bb833889eb 0x4e40fa46ef852e))))) (q (q (q (q (w 0x96e12d81788273 0x9ac2a1c5450a85 0x9b6292826c84d7 0x151630080fb0bf1) (w 0x189236fc28f0dbd 0x5a2378c65301f6 0x3bc31346f38372 0x3842cb46f581e2)) (q (w 0x4340b246f781e2 0xe2436446f98216 0x3a41b783c08d93 0x1bf6078809c8df7) (w 0x1bfe22f846d03f5 0xf0a380c48506b5 0x98a381c0e90732 0x59a382c1ff0332))) (q (q (w 0xbec21c47078286 0x1c2e17684468e13 0xbe41a782eb05c1 0xd6a386c3c3078a) (w 0x5a2055c32f0156 0xa02197c1b1023a 0x6a40b3470f8372 0x73404c8179005e)) (q (w 0x1a619786f900d2 0x52197c0ef0149 0x21c2c3c5870b26 0x16522c9c08d0122) (w 0x164c2df86370d5e 0x16c423d81fa8b27 0x522d8c10d021e 0x59a357c08f010a)))) (q (q (q (w 0x1abc30f47118372 0x1b3c13446af8ca2 0x124c27b853e8e27 0x1c56023809c8a7f) (w 0xcd238bc35d0925 0xc941a14719854e 0x1c7635584908e37 0x90434886cf03cd)) (q (w 0x1c7e282826883cf 0x1c86121871303d1 0x9a412ac2550a75 0xcf4270851a8a77) (w 0xa741e9451b8a06 0xd8429f81d68e47 0x1ad4295453f842e 0x12ba35ac423059e))) (q (q (w 0x14d427f47258906 0x12ac0f484ff8a92 0xf4c0c3841a8a6b 0x8c40bc4549879e) (w 0x1b440ef42318442 0x1c9e0e281d68da3 0xf3a394c1cb03bd 0x7140f4472b882a)) (q (w 0x88c11a81788e5b 0x334103825e8447 0x60c0bc40cd819e 0x7f40ef81dd04b2) (w 0x90c39640cf8396 0x9661218534846b 0x9fa12fc47f0925 0x14e424945358492)))))) (q (q (q (q (q (w 0x1cc629d84928e5f 0x764399c52504d1 0xbcc20982e08e6b 0x1cde147844f0892) (w 0x6062278181088d 0x5e239cc447083a 0x954248473b8916 0x6640c9827c84ab)) (q (w 0x113c174841c8e7b 0x1384281473f8892 0x1d0609e81788a07 0x123a270c4e109f1) (w 0x144c16744f98806 0x1d0e10c81788a27 0x87e117821f02f1 0x100423382050da1))) (q (q (w 0xe7c054835a840b 0x60c0ee40a98912 0xd6e20b83d0845f 0x220bc4550955) (w 0x1cea26ac4d709aa 0xe7c25c44018802 0x120c258439f8912 0x1b461ae833289af)) (q (w 0x1ab239dc2a707a5 0x1c4c3964745848e 0x1d1e15383388e27 0xca40e980a700d9) (w 0x1d2601e805a814f 0x27a3a5c04500c1 0x904396474d81a2 0x1cce39981d68e9f)))) (q (q (q (w 0x1d22202c405091d 0x124052404b8096 0x1d0e11287428e93 0x1d2a3a8c183046d) (w 0xa5419c474b8376 0x1d4e1928334852b 0x1d561c282450955 0x1d5e22782e90891)) (q (w 0x7723acc38f067d 0xe2419f475b8396 0xcb41a2475d8656 0xd1204ac47b012a) (w 0x5fc0f1475f864a 0xe4425947618506 0x5e23b1c47b04a6 0x7ea10dc21b0456))) (q (q (w 0x2ea115c0310066 0x6640a740bb830a 0xd140fd81f90456 0x640ef41858126) (w 0xe1434c4765814a 0xa0c127821a8ecf 0x86c29a47698502 0x1da40da81ad02f2)) (q (w 0x14d618883c48437 0x137c2c5476986e6 0x92a26fc5fd0c0e 0x181e13f8283036a) (w 0x16c23b5c3930785 0xf0a0c2c1850126 0x53a2d8c30d071e 0x7e40868193011e))))) (q (q (q (q (w 0x104052476d83ee 0x1a341c285a28edf 0x6c19a47718cbe 0x7740ff87508ee7) (w 0x82c0ee475183be 0x93c0da81788eeb 0x1dde13f82830492 0x1d8a3bcc14703ed)) (q (w 0x102424f4763898a 0x1bae0ca86ea8ef7 0x77a3bec02b07c5 0x65c258477f88d6) (w 0x1e0e1c483408f03 0x1e161f983f10ce5 0x1e1e30d807d0b41 0x1ab2130c1ff04c1))) (q (q (w 0x97412d4789848a 0x97609581de84b7 0x7ea3c5c19d03ed 0x6660e581fd0332) (w 0x9823bcc4790ef1 0xb2a130c1fd0332 0x8bc0ef478d856a 0x140018098845f)) (q (w 0x1e461dd80a48f1f 0x7d2286c50f0a19 0x96c0fe450f8326 0x66406782608f27) (w 0x1e4a067c1cb03ba 0x1004258426188ea 0xcd414e812e8f27 0xc64165479583be)))) (q (q (q (w 0x42c08781de8f2f 0x1e6e1b783328f33 0x1e76116821d02f1 0x1e7e0b781750471) (w 0x65e3ce819709ad 0x143e127850f0501 0x1e5a38ec71d0d2d 0x11fc3aa47a1856a)) (q (w 0x1e8c122826a8f47 0xce41b6854884d7 0x1e1433d829d078e 0x18723d2c3f307da) (w 0x12da3d3c5a300fa 0x26225ac4b508b6 0x1a5a04cc1cb039e 0x4340a644b7870a))) (q (q (w 0x10e61fe8438829b 0xaf221ac3fd0869 0x4340a542bd851e 0x54608681508297) (w 0x10da0a7c10d029d 0xfec20c443787fa 0x106e1fd841a8833 0x4ba20ec3fb0839)) (q (w 0x42c096412f8216 0x4c60858130825b 0x1baa384c3fd0e11 0xfd420346eb8216) (w 0x4de0828136880f 0x46a1fbc3f70845 0xec383411b8206 0x1abe2ed86ae8847))))))) (q (q (q (q (q (q (w 0x1c32025c0ed0095 0x5cc39b40ed851a 0x65e13a81968e0f 0x1420c2c1e50309) (w 0x136c0004051801e 0x626c800084eb 0xb3a0b6c4f102d9 0x145416744d98a22)) (q (w 0x14f42988458859f 0x136e29b84e688b3 0x13620b6c53702d9 0x14cc28f44d98a6e) (w 0x6296800089cf 0xb3a13ac52104e9 0xb5c00a42cf8a42 0xa46148801485af))) (q (q (w 0x52146c28d0029 0xa1400a44f18b6e 0xa3e1478014850b 0x52149c2930029) (w 0xb7400a42d385a6 0x14462f2801485bb 0x5228ac63f0029 0x193400a451f8c46)) (q (w 0x14b632880148a43 0x52298c6490029 0x190c00a45338c6e 0x14f631d80148a6f) (w 0x522dbc5fd0029 0x4c17040158aea 0x15d62dd82e08027 0xb82004c00905c1)))) (q (q (q (w 0x173c2ba400f801e 0x13c608084f085c3 0xa4a142c5b90509 0x16a428842938222) (w 0x14562e385148a23 0x148228fc5b50a3d 0x176c29645218bae 0x14c62e985308a5b)) (q (w 0x14da299c5bf0a65 0x170c29e45378b96 0x15d62d685b68a7b 0x65a00ac5690029) (w 0x11ec0c2419784de 0x1460018050830b 0x147a034c1cb00d1 0x1e8228fc08f010a))) (q (q (w 0xa7c14845698072 0xccc19c85b58652 0xa7416645b786de 0x4ba2e7c3190b77) (w 0x17960ef822f0032 0x17f618c82a10599 0x188e04780850519 0x18de120807d03d5)) (q (w 0xf8a31dc0490b9d 0x7aa31fc14108f2 0x91c3b3854d0a06 0x8da321c07d038a) (w 0x77c1e881cd081a 0x1926092877f03c6 0x19361c58395001d 0x1064328c1890941))))) (q (q (q (q (w 0x1cde0ca81c08e1b 0x7723d4c2470a31 0x73c0ef4237846e 0x96c37147ab824a) (w 0x1eb621284488dc7 0x1ebe12282410c3d 0x23c311828f0591 0x48c0ef47b1810a)) (q (w 0x180a3dac1cb0f67 0x1a2a3dbc60907de 0x186a3dcc67707de 0x1a223ddc61707de) (w 0x19ea3dec67507de 0x15b23dfc3e707de 0x12723e0c213042a 0xc341de470d8e1a))) (q (q (w 0xca414647c3872a 0x1f1e19c83330f8b 0x1f2604780850a21 0x1f2e04780850ae9) (w 0xf7c206813d0801 0x11c421287ad0962 0x95c14047cd878e 0x75a0cbc79d032e)) (q (w 0x93c140426d84da 0x65e0cb827e8f9f 0x7aa3e8c41f0951 0x120c25947d38386) (w 0x1f5e0e681dc8fab 0xb120e4c1c903d5 0xaac34d47d9855e 0x1b161ba86c48fb7)))) (q (q (q (w 0x1a1c004800f0a59 0xfe424886828fbb 0xe8c1a043f987ea 0x1b1e25f86c68d07) (w 0x1f7e23b82b1067d 0x113a3f0c2290eb5 0x120425547e3884a 0xc74225423d847a)) (q (w 0x1f9615883dc8903 0x4ba3f3c0210519 0x3c28a47e98822 0x134a3f5c0090026) (w 0x134e25984b9084a 0xdea3f3c10b0fcd 0xa3a3f6c33505d6 0x93425847ef8026))) (q (q (w 0x10a40a383de8fe3 0x240078532828f 0x12e23f9c65b0026 0x8bc3ca44b988c6) (w 0xd123cac6b1039e 0x25e23d82b3012e 0x9a23fac50d04d1 0x115436545098a12)) (q (w 0x1fde27d86a903d6 0x6d40d6824d0f25 0x1aa425547938986 0x1fee18483008ff3) (w 0x1f7a3fec2970669 0xac416547ff864a 0x14ee29d825e9003 0x85439848038486)))))) (q (q (q (q (q (w 0x954134473186c2 0x109c15683e484ab 0x1a1c00987dc900b 0x201e3f383348fbb) (w 0x6d60da81ad02f1 0x2026087810b03b5 0x1d0c12684330969 0xacc3f7480b844a)) (q (w 0x3c29847ef8556 0x7aa298c6810026 0x1ac2406c50509f6 0xa6c166480f864a) (w 0x1fde12187f68537 0xf8c1ee819d0295 0xb2c37483209023 0xb2c00d82c28643))) (q (q (w 0x205619682909027 0x1ce23e9c5030fa5 0xdd435148178856 0x4d40f44819881e) (w 0xe6c19f4135847e 0x124610984909037 0xf0a40ec29d025d 0x20861cb881f860e)) (q (w 0xaf2411c4590a8d 0xac404a482585f2 0x9341128760904f 0x11d426b4761898a) (w 0x20ae263849c9053 0x9fa416c36f0671 0x22c128850f0f3a 0x94c23a819684a3)))) (q (q (q (w 0x1e740da87ce832f 0xcd210ec777043a 0x1d9400d850f88da 0x11c421287928ecb) (w 0x1f3e10180b28f27 0x1df238bc20b0e2d 0x6439d477d8052 0x152e2a584ac8e77)) (q (w 0x20be0fd80290141 0xd0a418c0870a21 0xfbc2f848338126 0x12fc26b48358bd6) (w 0x20e601e80a4906f 0xa4241dc02b0a21 0x244050483d8072 0x27c01380a4907f))) (q (q (w 0x207614f881c9083 0x210e0ef822f025d 0xce23c5c19f0f15 0xbc0a74845903a) (w 0x212614e8330908f 0x1142425c84503bd 0xc641e1484d8632 0x214601f80a4909f)) (q (w 0x78c0ee81cf0fcd 0xd4c1ac833290a7 0x215621684b486b3 0xefa42bc29f0671) (w 0x138c38f48598636 0x1304327847f0486 0xa241df83bd01a2 0x1c7e10981c50516))))) (q (q (q (q (w 0xf7242dc3490c69 0x11c4218885d855a 0x2cc10481dc90bf 0x11c421284ae8413) (w 0xe9619283a4895f 0x2bc14f86ed0011 0x4a376c645050a 0xe943ed86ed0ffa)) (q (w 0x1cba376c3250c8a 0xa240e2821309c6 0xbd439c472f8516 0xfbc1a082fd0c8e) (w 0x1fbc31e80670026 0x1ac4175829d050a 0x16e424684d1066a 0x134637683250c8a))) (q (q (w 0xd141f384770c81 0x18f414287ef00ce 0xdd419a829d053e 0x19142dc84d10c96) (w 0x18d41928333064a 0x13461ac86390692 0x1bb607880e9015d 0xcca430c4770fc9)) (q (w 0x27a431c6ed00d6 0xce414f828500ce 0x218e1ac84d110c6 0x219621583950969) (w 0x2bc0588013040e 0x4c0048284840f 0x1914173830d10cf 0xdb41b8820690d3)))) (q (q (q (w 0x81e32284c10e06 0x33402f816f009d 0x14033801300a6 0x143e78208800b) (w 0x99c34b81a106fa 0x16442ac850d0d52 0x36c2fd85410a72 0x1cbc24980d101a6)) (q (w 0x15cc23f82150a76 0xdbc1b683710c96 0x193c121835d0c8a 0x13444318869040e) (w 0x16308862106b2 0xf5402fc0190149 0x5c419a841b08d2 0xa1437680b3054e))) (q (q (w 0xa7419a40b386b2 0x18f4059806b019b 0xdbc1b6837107de 0x1432384d110c6) (w 0x774429850e800b 0xa741f8863c8167 0x28402485e3066a 0x27a035c06700d6)) (q (w 0x39c057420781de 0x1dbc14240af81de 0xd64002806b015e 0x1ae23b8344800b) (w 0xf3c02081870259 0xf1c14e85cf0e46 0xfc432386410c7a 0x8262f183f307da)))))))) (q (q (q (q (q (q (q (w 0x2840528067015d 0x2be02480a080cf 0x1b0a033c04900cd 0x48c14244d188ee) (w 0x14ee0ee81e3039e 0x13342acc3ef0c8d 0x1c0e15882c88d87 0x1c8a251c3790945)) (q (w 0xde442b472f878e 0x218e15583448f9f 0x1b82434c3750dc1 0x1fb4199486b86f2) (w 0x203640682688fdb 0x1462365c47f0d95 0x18d4120807d0a36 0xa1c1cc83910b22))) (q (q (w 0xcfa28cc37d0512 0xc41a1486d864a 0xbb420c486f867e 0xae615c834085db) (w 0xf3a438c40907a1 0xa743a94873853a 0x21de18482cc90eb 0x19041f380cd0c79)) (q (w 0x21e6192809109a2 0x1243dc4650941 0xd64033487990f2 0x21e643c885a80cf) (w 0x22443ec0390139 0x132c07d83c090ff 0x1a4436786369103 0x3a407885910ae6)))) (q (q (q (w 0x2c37688409107 0x1443c863906b2 0x1bb607d80a4800b 0x21e618882990589) (w 0x2122442c29d0671 0x16d41994887864a 0x1b22dac5b90ad2 0x222604381cf065a)) (q (w 0x178c02485b50599 0xc641f383f10c82 0x3a2dac8850c7a 0xcca364c3470d92) (w 0xc94268488b8652 0x19140078866911b 0x18f41f885e290cf 0x22460248796911f))) (q (q (w 0x10ac10a88030c9d 0x192c39c88670ae6 0xdbc1b2837106da 0x14ea449c35d0c8a) (w 0xbec3a187970076 0x1ce44338621085e 0xdbc1b2836d1126 0xee406886450b72)) (q (w 0x16d444787490776 0x24415c43bb8c22 0xca402082908573 0xa74161802b019a) (w 0x10be18c85b90b9e 0xeea29dc0410bf9 0x21e436443bb885e 0x10be01c80910566))))) (q (q (q (q (w 0xa7443383070fb1 0xe4442836506da 0xf540c5841a8b6b 0xca4148812b0046) (w 0xa741b7833508d2 0x16d42dc888506da 0xca4066418b8776 0x62c020828507ab)) (q (w 0xf1c1e9418b8b6a 0x16d61cb83be8837 0xeec0c585590c79 0xbd417b84b48317) (w 0xa7415682c28777 0xfbc31e83eb0c82 0x15661b6836510ce 0xfb431e863b0bc5))) (q (q (w 0x17f6156864107ce 0x18f41f880490bc5 0x17f416182cb053a 0x191c1b6836510ce) (w 0xc1c43345598ab2 0x15662ac82e706ca 0x82415580490595 0x188410888830c6a)) (q (w 0x71407880fb0ae6 0x156418383bf0bf6 0x1f428d87a88ae7 0x164432786350a37) (w 0xdf41cb8395071e 0x17ec14482870ae6 0xa24143851a8ae7 0xe3436b8866850f)))) (q (q (q (w 0x18440c585730ab2 0x131407d85348a37 0x14641c5862110ce 0x146c2c882870c9e) (w 0x62c2b985fb0ab2 0x1a62143c37d0c22 0xa2c144847f1046 0x1464434864a8a33)) (q (w 0xe242c8864f10ce 0xa1c31a83930722 0x15cc2fd81c506fa 0x1272143c6110316) (w 0xb94174833108ca 0x219c193870085cb 0x146e19383328a33 0x1c7c1de86c30c41))) (q (q (w 0x17f61f78647062a 0x17f431e82a30671 0x15cc143851b10ce 0x18440c585fb0ab2) (w 0x14642ac86d68bf7 0x15cc14385fb0c96 0x18440c58559000a 0x62e02082c4800b)) (q (w 0xa1e23b82b107c9 0x71428cc24303d5 0x15ce1b2851a8ab3 0x13422fdc21303ad) (w 0x1242f245fd865a 0x18ee184844e8c23 0xc24361c29d0585 0xab416546c98556)))))) (q (q (q (q (q (w 0x1c7e06e82688e03 0xa123d4c03905ad 0x1902411c091010e 0xa7c41184d107ce) (w 0xc9406683350c7a 0x1431c83490c6a 0x190619287da800b 0x219c04a87a90591)) (q (w 0x1432285b90fde 0x13440248184812b 0x74c03647a98126 0xd0c04b8357050a) (w 0x24c23d80950656 0x1b8c1d44095800a 0x28c0c280c50242 0xb4432285b903f2))) (q (q (w 0x24c23d834305aa 0xa140e9832d000a 0xba415982b107ae 0x1416682c90622) (w 0xcb43d44095812a 0x25401c828503a6 0xcac1a14095800a 0xf5e02080a0818b)) (q (w 0x2560028093012a 0xb323d4c469079d 0xc1c16648238632 0x21e61a4863910d3) (w 0x1cea42dc09510b5 0x21419a828508d2 0x18e2142c005004e 0xf5416b473b90b6)))) (q (q (q (w 0xb3443380410072 0xce41dc836506da 0xa1404f43b98b72 0x25431a83b910f2) (w 0x23c43e40958e76 0xee61b686d6850b 0x1cec04a857310ce 0x1b5e047882e812b)) (q (w 0x1cee1a487530c69 0x22c417c0e9013d 0x219e02482cc90b7 0x191c2f188798632) (w 0x25431e83ef07e2 0xcc204ac73b0c72 0x5040fd45e386de 0xd74356864a8c7b))) (q (q (w 0x914199879b0c6a 0x33c2c8845f08f6 0x3ec074864f0c42 0x82c311809f04c2) (w 0x77c11781dd0042 0x72c04a86450b72 0xb040504261800a 0x164601c80a08583)) (q (w 0x188c05080490411 0x142dc8261053e 0xb041a24209812a 0x18d423d8093064a) (w 0x1410486390692 0x1240514095812a 0x98630880a08413 0x592160c1250e51))))) (q (q (q (q (w 0xc3440b45b98086 0x2052308c4c105a2 0x11dc1a083430576 0x4940e681da8c43) (w 0x18e60d486d48c6b 0x191609e81ab02cd 0xf72323c47903ed 0x11c41f2464b88e2)) (q (w 0x3642a8464f884a 0xc4400746ad81be 0x96c41446d5860e 0x6240ff81788e77) (w 0x14c20ffc4a1093a 0x206a298c6810012 0x17ea40ac4730656 0x2922fdc103020e))) (q (q (w 0x214278481781d2 0x20a601c84f09037 0x98240dc08f1035 0xb0616088838396) (w 0x72c16087b31035 0x23c04288068583 0x7d40e581df08be 0x117c0668882900f)) (q (w 0x9a20f9c1f31107 0x7c4441488f81a6 0x8da0f8c1f3100e 0x1dbc2db80fb01e2) (w 0x24c2de83490b82 0x72c080808f1036 0x7c40cc817502de 0x66618c844a82eb)))) (q (q (q (w 0x13c20f8c35d09f1 0x24c05041f387aa 0x13c4413814e846f 0x24c020803903f6) (w 0x11ec0ba82c10396 0x21a4004414f846e 0xca436b84f10082 0xd941b6833508be)) (q (w 0x77c117884b103a 0x53c2de83490b82 0x53e16081cb0b9a 0x4c0bac00909e1) (w 0x82c0f342c18c9a 0x3c442985850ace 0x2941668075011a 0x41402483190142))) (q (q (w 0x13e60a785af020e 0x77a36bc36f0dc1 0x20bc2c2480788da 0x53c2d7807500fa) (w 0x20be1188852904f 0x1243228569059a 0xfbc2e485d10632 0x212e2e6810107ce)) (q (w 0x494204877f07a1 0x4f40a1882e90d3 0x1241e3816507a6 0x21a42e883eb0b92) (w 0x40442585c5024a 0x10a441743d38b9a 0x15a42048447079e 0x17142e88319078e))))))) (q (q (q (q (q (q (w 0xfb41f883f30b92 0x173408083d30b4e 0x5e424b863487a7 0x5941ad83d1027a) (w 0x171402483c7024a 0x4041f583ef0b92 0x17441f985a70b9a 0x1bea1adc3d3098e)) (q (w 0x4c27843998732 0x135a1e9c009001e 0x13c2214c42508e2 0x125e4078091010e) (w 0xd242de84d7911a 0x20be1ad86fb8b82 0x334425c3e70b89 0x17041a485bd064a))) (q (q (w 0xd6e41785c906b6 0x5d23f2c3c70fc9 0xe8c1e94175801e 0xa02417c5cd073a) (w 0x8540f3486981f6 0x3a407885850ace 0x41c08288270e92 0x53c2d7835b0baa)) (q (w 0x7ca0f3c3490b82 0x17242e285690a76 0x17341f683f10f4a 0x169c1a485c106b6) (w 0x11fc12c41e783ce 0x4141be83910bb2 0x16bc1ad85d5020e 0x7ce0f385bd029e)))) (q (q (q (w 0x16f42e6842f09f1 0x169c2e885c503ce 0x9661f683eb07ce 0xd04374882f01fd) (w 0x244159821f0146 0x6ac0bc81510c6a 0x5940b481b30376 0x17442e281250092)) (q (w 0xfb41f583e70b4e 0x9940a785cd0202 0x172412c81e70b7a 0x13c20a8c6fb0147) (w 0x11b423488110f66 0xd0419f8091010e 0x79c2de80a308ee 0xac40a7815103e6))) (q (q (w 0x28e0f385bd0146 0x17120a7c2fd001d 0x3ec3a4415187de 0x16cc1a485c103cf) (w 0x7ce26b85bd0146 0x13c410fc3290f29 0x17042b480fb0ede 0x16cc08081f30692)) (q (w 0x7ce26b85bd0146 0x15241e782ef1109 0x5441ad85cd053a 0x17440a883c70ba2) (w 0x86431a41f383e6 0x10c3d584f084b3 0x18e409281690076 0x40405185b304b2))))) (q (q (q (q (w 0x1dbc414403b8b9a 0x170410f80fb014a 0x40443a85bd0692 0x212c01d80a30b66) (w 0x169a01dc1f30b92 0x159c07783f10e92 0x16ac10982170b66 0x3342e281d70076)) (q (w 0xec2d58103020e 0x94c38740a389ea 0x116419180a283e7 0x16aa12cc1070212) (w 0x13c2159c03b0bf6 0xdac1e94323801e 0xf3414a85cd06ee 0x1eb422784030612))) (q (q (w 0x17141f385c9084a 0x130c0848103019a 0x42623f85d90372 0x21241e383770a91) (w 0xfbc2e485c5053a 0x4242e685d107d6 0x41c0eb82170ace 0xec2d5848d0206)) (q (w 0x18ea084c2b30b66 0x49c19142958856 0xf9c2e287230816 0x113c22884250b92) (w 0xca419384690b9a 0xc4c0ba4323852a 0x6e426182950646 0x5d619483270b9a)))) (q (q (q (w 0xa560a182b507c5 0x1714391812709e2 0x17441f583ef0b92 0x117c234832902ea) (w 0x176415985b30212 0x130c3f8410988fe 0xa741e383cf081a 0x17142e88471084a)) (q (w 0xfb41f883f30b92 0x4242d382b30b66 0x176423e85cd0202 0x96427a852708fe) (w 0xfc08f81688213 0x5460a885d082eb 0xd242e04259853a 0x1034096853b0567))) (q (q (w 0xf1c14e8723079e 0xfb41f885c90b8a 0x16ba191c03b0b4e 0x1d440d835b83da) (w 0xc64166829f0142 0x41c08283230092 0x4241a485c109fa 0xf3c17482cc8213)) (q (w 0xa741e380490a92 0xfac2d385c50b92 0x12342e683f307de 0x1702084c1090ba2) (w 0x8d42ec83490732 0xec2d581090baa 0x4140f6807d0b0a 0xe341e94323820e)))))) (q (q (q (q (q (w 0xf141e082e5072e 0x1e721ccc5cd06de 0xe6415943cd885a 0x175419185b301ce) (w 0x7b403e85850212 0xaca0f6c107020a 0xc8e08485d50996 0x8d42ec84bd0565)) (q (w 0x4140f683230b66 0xec2d581090baa 0x131c12c882c83db 0x4242ea83490b82) (w 0xdbc43d879a84b3 0x82c12c82b30647 0x7b427e84f503ae 0x4242ea8103020e))) (q (q (w 0xf120f6c03b0b56 0x82c191425985ea 0x1214424870c8647 0xb9417a83ab064e) (w 0x9441e28197043a 0x173408080fb1102 0x914134419786de 0xe2c2e682c0843b)) (q (w 0x1054207815084a3 0x1cec3ea82fd04a2 0x1af4351818904b6 0xdbc2e6810108ea) (w 0x946074839882a3 0x35c1e2831b0aa5 0x9442c2821d01a2 0x65c2d981510bb2)))) (q (q (q (w 0xc8c0eb84f50a0e 0x41c1a485c106de 0x4242ea833b0206 0x7b42d7803b0b56) (w 0x8440d3826c82a3 0x3c407c85670aa6 0xfcc2d3874901a2 0x132c26385b30ba2)) (q (w 0x4242ea8103020e 0xacc0a8803b0b56 0x17141f385c88077 0xa8402082c88207) (w 0x54604385fc8213 0xd04374832b029d 0x13c4048877d09a2 0xac41ee810902a2))) (q (q (w 0x16f42e68477078e 0x24c1ad41098076 0x16f4083810500ea 0x4242e241058076) (w 0xbe4009410787e2 0xda42788621068a 0xfc19283330ffa 0x41c2d380a1006e)) (q (w 0x16f42e6810108ee 0xfb42d341018076 0x125c08085c9015e 0x4062ea803b0b7a) (w 0xc9444680cd0205 0x13f401d85bd020a 0xec2de83250146 0x12ec214403b8202))))) (q (q (q (q (w 0x40626087c28147 0x1842081c011043d 0x374398410585b6 0x42623884d2820f) (w 0x53e1f0845d07c9 0x65e1f683f10cdd 0x7b61bc85010dc9 0x59210fc6710fd5)) (q (w 0x14b209fc037027e 0x17d2128c091010e 0x21c04f426d87e2 0x1d0c12688548567) (w 0x11b435842c1844a 0xdec19b42db8f66 0xb4e16982dd051a 0xb761c183810cc1))) (q (q (w 0xb742ca837f0b49 0x4ee09d816085bb 0x19b4160880b0f7d 0xd3c32986150e8a) (w 0x19ac3f68889010a 0x8a413b806704c2 0x774331835d0416 0x73c19487ab0f8e)) (q (w 0x3bc2e186670016 0xb6c3a480e70b2e 0x19e13981668017 0x199c033806903b9) (w 0x244017874901ce 0x2c29e80370142 0x57c052400b85b6 0x1240b3406784e6)))) (q (q (q (w 0xaf4190406780ce 0x18e409d817882bf 0x1fb416982df006e 0x89c087846d039e) (w 0x77c11282290432 0xb4a09dc2db03c6 0x1cfc0af42c18522 0xb640bc819d027a)) (q (w 0xca404387ed05be 0x8a410c82770582 0x474092810b05b6 0x29407b832f02b2) (w 0x4ec0ad80a1005e 0x214c3a9809882b3 0x39c017815903ba 0x4ec0ad80a50142))) (q (q (w 0x5661a4865e805f 0x3bc3f682df00d1 0x284048884101ce 0x11b419a828d006e) (w 0x42c16d81dd039e 0x91c2a540698276 0x19842ad83050842 0x1a5432e85950cae)) (q (w 0xb7413c84230692 0x24403486c7093e 0x3dc07380a10832 0x210401b871101a2) (w 0xcd4199828d06ba 0x119c23681cf0ffa 0x2c16d81dd0eb6 0x4ec08e81250216))))))))) (q (q (q (q (q (q (q (q (w 0x4ec0178067005e 0xbe12c83c08017 0x7ac0f480250101 0x9c015834080cf) (w 0x11dc158875c804f 0x91c03e81ee80d3 0x3de3d784dc8103 0x209dc03b09a9)) (q (w 0xec13a40018076 0xee01d816c82b7 0x102420880210261 0x57e2258169059a) (w 0xe0c20b80d90e69 0x13bc09b416d848a 0x6441ed81e982b6 0x1fdc11a806500f6))) (q (q (w 0x1a52032c4fb0706 0xf9c30c42358dc2 0xa7c3d842598c2e 0x12405086f9059a) (w 0x57c0dd80fe84eb 0x186c43587490092 0xc0c21e82750d2a 0x1ec20afc41f075a)) (q (w 0x12405086f910ae 0x57c1d8835d046a 0x12411b415f875a 0x1940af861d0cbe) (w 0x75413280950692 0xe0c34b84ad017a 0x148c282801702a6 0x9140b682690a16)))) (q (q (q (w 0x13dc0eb415f81b2 0x9141c1841702be 0x57e12280d90a12 0xbe411ac34f0751) (w 0xc9438d8333068a 0x177c049827588f6 0x129c1a480650bce 0x19604a83ad017a)) (q (w 0x9e632a872f0cad 0xeb413c809304ea 0x1a5443a861684eb 0x55c39683ad04ea) (w 0x454089834907da 0x12b405e84a700ca 0x141427d82450706 0x141c27a81d7002e))) (q (q (w 0x105c06c815f04d2 0x1960b682450706 0x7ea0abc4e70a25 0x1240b4415f8d42) (w 0x9d63fa854c82db 0x19606c824500ca 0x46e08d815b09d5 0x4c004800f0a79)) (q (w 0xf3441b415b8cce 0xb0617382c484f3 0x272162c10d0e81 0x46a169c091004e) (w 0x46e0eb81d9002e 0x9040f586cf0d21 0xb7e23c863c85b7 0xfc434081b90bdd))))) (q (q (q (q (w 0xc6422342e587de 0x21ca181c3fb07fa 0x19c4182c3ff07f6 0x2ca172c2e50643) (w 0x21404f40b39082 0x7dc42381f88647 0x7f442381f6866f 0x1ac442141fd8396)) (q (w 0xdfe02086ec86b7 0x12c21c0c1e70015 0x11fc247439988e2 0xf36041809e8763) (w 0xd2433380f90e91 0x167a1e9c2b10cb6 0x29406880e904d6 0x131c26086850d0e))) (q (q (w 0x6841a486670606 0x282181c2e50c5a 0xac432d43db810e 0x5741e981c10606) (w 0xf7c172817702e6 0x5761ff83fd07ba 0x196c1f0c0470605 0x5740de81bf0562)) (q (w 0x5dc1fe817307ba 0x6fa0aec2e507fe 0x5dc0b981bd07c2 0x57423b865b05ca) (w 0x6fe0248302837b 0x5cc0df83d30381 0x196c0de82e502ee 0x7020dfc15d08ee)))) (q (q (q (w 0x6fc3cb82cb0636 0xd2433381bd0092 0x5cc0ae84770cb6 0x2920aec2e502ee) (w 0xf9c338417381a2 0x57433c8177860a 0x6f6292826682bb 0x6fe01f812302c9)) (q (w 0x75a0e0c3490cb5 0xec2764115822a 0xff40cc42e5826e 0x576333815d07f6) (w 0x1a020ccc3ef0641 0x1ca0aec19902ba 0x75a09dc13b09ca 0x1384133872d02aa))) (q (q (w 0x13a20aac50d0a06 0x572000c0670002 0x5dc33c88610382 0xb0a033c3fd07fe) (w 0xe4290415d8632 0x93c086817882ef 0x19c0fc81fb0492 0x10941e3864a8333)) (q (w 0xc0e07485648383 0x14820e3c1c709c5 0x1e40e44305811e 0x3ec3b0827e80f3) (w 0xf1c1e741c980ce 0x936033824c8643 0x1420bcc06702f1 0x19c076405180ce)))))) (q (q (q (q (q (w 0x92e033824a81db 0x88a1e9c0670e7d 0x19c2a4422380ce 0xf96033874287c3) (w 0x181a1fdc0670e71 0x19c37543fd80ce 0x96e033825a87ff 0x1e7220ac0670eed)) (q (w 0x19c118441980ce 0x33e03380ce8463 0x22210c0670dc5 0x19c007400980ce) (w 0x4e0338012801f 0x6d2211c0670c99 0x19c3c941b580ce 0x86e033821a8853))) (q (q (w 0x7fa217c0670fdd 0x19c36a41ff80ce 0xb1603382c4887b 0x1482033c06704f1) (w 0x242ba42798106 0x1166009852088a3 0x24009800f0a6d 0x1314261866888fb)) (q (w 0x4c0078450891f 0x48420683d0892f 0x2400985108243 0x1256109849487a3) (w 0x116225ec42507f5 0x99a22cc009001e 0x46e0eb811b02f6 0x1d220bdc2150ad5)))) (q (q (q (w 0xc0c2bc44d381e2 0x1b9c2b543038dee 0x135e020851089ab 0x138e0d581b302f1) (w 0x1872272c319089d 0x45c0eb4305860a 0x74c16f4117841e 0x15540788714841f)) (q (w 0x3c1e844e78ad6 0x93c124817887a3 0x86e266821a8493 0x72c1178199019d) (w 0x73408e81788333 0x125a274c1dd03c6 0x9e21b9c36706e6 0xbcc15e42798112))) (q (q (w 0x14b2275c2c9059a 0xa3a277c0890106 0x3b443c422b8456 0xf12076c3191122) (w 0xab41f144f1862a 0x7dc39e833689ef 0x13f6213814e89f3 0x1622284c4110499)) (q (w 0x1424224450b81d6 0x142621484250146 0x17a4289c3f10cc5 0xfc443885c68a47) (w 0x149608581110b52 0x19da293c7851069 0xfcc345426d84da 0xfbc33145378bea))))) (q (q (q (q (w 0x12437c45498cd2 0x10ce21983de8a97 0x154e30183f10bb9 0x156e30483f30bb9) (w 0x159e2f683f30cf5 0x106e15081270835 0x174a2c2c2ad029d 0x14961f981530a4a)) (q (w 0x167e33983eb0cdd 0x10ca27ec2ad09f9 0xb162388179058a 0x5e2219c2990e55) (w 0x11e40af44118822 0x169e213885c82bf 0x1c841348543082d 0xba438645438486))) (q (q (w 0x11dc3f245ab893a 0x9760e5825c8b5f 0x51a2d9c0f910b1 0x3d410d414788f2) (w 0x7ce26181f281eb 0x13a210dc4c30a11 0x13140e444e99012 0x33e3cc80ce8393)) (q (w 0x3de25381e501ed 0xf72284c0e91041 0x121c20845bd85e6 0xb2a208c4a1094a) (w 0x4c22844878072 0x11461ca838b0846 0x12962c483f10b31 0x65c2f583e70bd9)))) (q (q (q (w 0xfac1f685f08b83 0x17a41f986688b8b 0x149629285a88b93 0xa3a2dac3070b69) (w 0xf9c33f45cd856a 0xf9c30245d18cee 0x1b3433245d38c06 0x171c1f385ca8bab)) (q (w 0x167e3df859e8b8f 0x15fa2ecc4630941 0xb122f7c57b07de 0x96c323846b03a2) (w 0xfac30242c58282 0xe2c29845fb8c12 0x180e242870c8bfb 0x20b224ec4850939))) (q (q (w 0xc3c1df4607853a 0xda41ba83d08c23 0x18d619486a68c5b 0x18e624186510d45) (w 0x18ee149828f0c7d 0x103c36284651055 0xa7418d82cc881f 0x3c009828c8637)) (q (w 0xa8e15382a305c2 0x83a09dc0950275 0xa342f1420f810a 0x2400982e10522) (w 0x131c1b786d8854f 0x6f60de81148bc7 0xd6e22f846106b5 0x102414e87a90199))))))) (q (q (q (q (q (q (w 0xda419383308813 0x18fe02487108c7b 0xcd422f846d03ed 0x5bc0b882628c97) (w 0x8b412680668c9b 0xb84193846e80cf 0x12ba087c10f0222 0x1064208446f8716)) (q (w 0x194618482ca8823 0x196e2ea82ad0092 0x199e1b4837502b5 0x19c6074851b0755) (w 0xa4233cc0fb005d 0xe5c1e1468185c2 0x6b420c4685861a 0x1a1e07d80ec8833))) (q (q (w 0xccc04e83291079 0x20c146469590ae 0x215c34a83390112 0x1af61a485228d2b) (w 0x1af20d7c1af02f1 0x11c16646bd8812 0x143e28781dc8d8f 0x1722366c403079d)) (q (w 0x1af635e86d58692 0x219a01ac1490069 0xc2c38046e3853a 0x10ce23484328617) (w 0xf5414e85cd0591 0x1cbc085841b0092 0x18ac1f386288b9b 0x3c21986c48dcb)))) (q (q (q (w 0x18f416482f3057a 0x10ce14e80490dc6 0x18a231ec0090521 0x1b8e31786c587de) (w 0x1782204c4090b81 0xdbc207450b8a16 0x102620485c4881f 0xb0a054c3270151)) (q (w 0x1af2373c2cd0056 0xabc23e46078c0e 0xc9c14b843d090e 0x172c3cd882d0b6e) (w 0x10261a484090cca 0x223a23ec3490ba9 0x1f43fb44878422 0x209444846bd870a))) (q (q (w 0xabc33846eb8d76 0xdbc35d88910dd6 0x1baa338c5e3098e 0x103c35d86710846) (w 0x11f41b7859f098e 0x2223ec4090676 0x10ca338c3090626 0x1026204847d0676)) (q (w 0x14f2219c3950bf9 0x110424e447d9116 0xb2c0a7815b0886 0x11f415a81430dd2) (w 0x196c024866710ae 0x10241a485490a46 0x11a422f82948883 0x43427b810e852b))))) (q (q (q (q (w 0x11a414a82970b6e 0x1e6c416845f08ca 0x149c2b485b6821b 0x1104204810d0a4a) (w 0x10242e68606821b 0x374399410d821a 0x8340eb410f8422 0x7a427681190076)) (q (w 0x7ac03f8117026e 0x140c270872d00f2 0x24c268407f838a 0xf743838178826f) (w 0x118c244848b028e 0x130c21284290732 0xd941df414784a6 0xe5c30841e9871a))) (q (q (w 0xf74019814a83d7 0x21242d5420d87be 0xc9c1b384850632 0xf761b383bd052b) (w 0x18cc2d2868f0c3d 0xf761c483dc8813 0x132c1b382950789 0xe3c40f429581f6)) (q (w 0x11061f8865486cf 0xbc15344438bce 0x132c142876906de 0xea214ac0fb052a) (w 0xa9e1a0834506aa 0xdea054c36b0151 0xd4619c833506a2 0x92a1d4c0470aad)))) (q (q (q (w 0xdb41984463845a 0x11b419f44658546 0x1fe4282447d88c2 0x19610880648917) (w 0xa0424ec1d10369 0xfc31d44ed866e 0x83c0a08165027e 0x83e08685fe827f)) (q (w 0x14541f8854b0b51 0x3400380110e5e 0x171a006c5cb0216 0xf64088810b0e46) (w 0x42c391400d801a 0xdb429a40118222 0xdb426686d88223 0x14563cc85ac89ef))) (q (q (w 0x1daa292c3710671 0xe3c43640eb81d6 0x152e1b283c08a6b 0x16ae1b6836505c1) (w 0x1d4a2dbc3651091 0xa3419a45c7851a 0x20322e5c00d0522 0xa0a2fec1c50426)) (q (w 0x2ea303c27f07fe 0x3ec29740bb8306 0x184606b826a8a5f 0xba40968019058d) (w 0xb1e1f083cf030e 0x21bc04387190525 0xa4e234845d0686 0x18ee042808f0a65)))))) (q (q (q (q (q (w 0x4c32dc0090b95 0x1f72333c311087a 0xce218bc30f062e 0xe74062468f8042) (w 0x1bae1098732818b 0x3a402f84ef013d 0x1ebc0e286ea80bf 0x208c3dc46f98c3e)) (q (w 0xfcc29d868a8df7 0x8437d81270bea 0xdac00447078032 0xadc3ac470d86ee) (w 0xd94004470f88ee 0xcca388c68f06da 0x13442e8471586ca 0x21d40108251064a))) (q (q (w 0xdb427842518ea6 0x1c6e1b888448e33 0x1abc01081270df5 0x1f1a37dc0490142) (w 0x1ee42e8835d0ad2 0x115409281230926 0x141c16d860d0d3e 0x1694204807d0df2)) (q (w 0x85413281130bb6 0x17c0f2810d0d1a 0x19841a4866d0df6 0xe4296412584a2) (w 0x9b41ea853b0b9e 0xd24336426d8a6e 0x1984092826d0813 0x134c336412584a2)))) (q (q (q (w 0x160c12886610692 0x3c405d426d824a 0xd2433683710e36 0x4942c1826d0177) (w 0x1982092c2510cc2 0x13a05dc2510176 0x18402d817f003a 0xd943ee831700a6)) (q (w 0x13bc04e401d86da 0x19b4023801d0d1e 0x34c06e85630b4a 0x34405d858301b6) (w 0x17c336401d824a 0x158c06f80d70b4a 0x49400e8173008a 0x740f38632803b))) (q (q (w 0x16e12886610812 0x17e12884090cc1 0x6429683d5025d 0x2cc37688410306) (w 0x17c07d805b0c1a 0x98a030c01d0c66 0x9ec27786af03ca 0x5c40bf8183013e)) (q (w 0x75407d812d02de 0x16c02f80610e0e 0x57200ec01d0c66 0xdac199405b8562) (w 0x1861b883be80bf 0x294199801b0f89 0x3c41b885251082 0x2ee26087e28037))))) (q (q (q (q (w 0xdea06fc0870689 0x22092c2d105b2 0x125a096c42f0556 0x5ce1a782f505ce) (w 0x10120f3c4ff0101 0x94623f86990d56 0x125a136c4551019 0x694308427b86da)) (q (w 0x2440438574834b 0xb0615e82c0862f 0x125a202c7f70a09 0xf742d8837309e2) (w 0xc3418a849686e7 0xf7624e827c862b 0xc82204c465092d 0x12440043218816))) (q (q (w 0x5cc42b83168817 0x154c3ff84d10816 0x102e19288750ba6 0x125a217c47b1065) (w 0xb9e1738365060e 0x115614e83c707c1 0xcc16444658f6e 0x134e23b886c8067)) (q (w 0x13be19282bf0669 0x13bc1a086b1062d 0x5cc1a485ff064a 0x5cc173860082e7) (w 0xb9e205820e82e7 0xac41e3819d07c5 0x67621a843708ee 0x20f218bc7e70591)))) (q (q (q (w 0x12ec40c44358082 0xf0c0b983c0886f 0x1ae15d806a82e7 0x182a15dc4c90821) (w 0x67c392441185ce 0x67e24184b303fe 0x21f20ffc36504f5 0xad401a427b8122)) (q (w 0xac418b40358072 0x1084067431782a2 0x165a067c1cb045e 0x71a210c55d01ae) (w 0x136401d82890516 0xb8c0be83f70a56 0xbc41a6818f087e 0x99c12f849107f2))) (q (q (w 0x141c2a084ab0952 0x13cc27a84e10d52 0xee109847f091a 0xf4419480ad00d9) (w 0x2b614f8297051a 0x274053804105ad 0x5f62c484d50ad6 0x2d409283070585)) (q (w 0x434156833902fa 0xf420bec88d0bce 0x17a20c7c36506da 0xce40c781c78692) (w 0x27405384d68513 0x29e2c484d50ad6 0xa7c14681d30159 0x149a056c5890512)))))))) (q (q (q (q (q (q (q (w 0x5f60be8289853a 0x13f40be80550069 0xa2416440358b12 0x1542b481c680ab) (w 0x22342f382b50072 0x22342f38035015a 0x7441ff4035801a 0xb7c0fa816700ab)) (q (w 0x7e2144c13f0092 0xca40e9806d017e 0xa2e1eb85ca817f 0xf5404f80bf0949) (w 0x2fc2c8828a817f 0xb3205fc15308f2 0x2fa145c2970626 0xa2205fc08b017a))) (q (q (w 0x216c3f642898282 0x5f42d380b508d2 0x52405680a705b2 0x2fc14480350bce) (w 0x2f42468479111a 0x93201ac00d0116 0x65420040a7801a 0x9aa056c0bb095e)) (q (w 0x17142b340bb81a6 0x526049863a817f 0x1a1a09cc24f0271 0xcb406f417d899a) (w 0x51e23a814681bf 0x33a0cac7990331 0x208c3db40cf8f32 0x5043d881bf0042)))) (q (q (q (w 0x860248289027e 0x6662cd83e70b31 0x6fe33e83e70ce9 0x9ae2f983f30d11) (w 0xb5e34483eb0cf9 0x133416fc0fb109d 0xa6614c8320865b 0xc86260848908dd)) (q (w 0x3ec196834f0db1 0x96e006825a87ef 0xffe33a83f10be5 0xc02200c70b07f5) (w 0x101410e443f861a 0x7de12481f6843b 0x101604380910a79 0x11be23b83c70d81))) (q (q (w 0xbc1df830d099d 0x1aa43e8844a894b 0x9a412a85050806 0x43432b440388fe) (w 0x74409081788897 0x4342f9412188d6 0x12ce1c6854a895f 0x215a25dc1c50e69)) (q (w 0xc9c2db44d586e2 0xd24407865e89af 0x13be093816889b3 0x1eb43e6840d014d) (w 0x5da206c1b90986 0x21418241778082 0xb5a182c61d0f6a 0xe6216bc7bd0b9a))))) (q (q (q (q (w 0xd24212866b0982 0x14143a886bd0d1a 0x81416d86910386 0x12432284e90416) (w 0x18c403a85d7037e 0x160416b8649060a 0x138c0b442058b46 0xfc09187b3039a)) (q (w 0x175c1c0820504f2 0x1f8a102c0af05ae 0xc9c06642798986 0x5dc166830908b2) (w 0x19f414c829d07aa 0x9ac1ff85f307da 0x1cbc14e82c684d7 0x21c2904299878e))) (q (q (w 0x81440e42c78122 0x175c00d81df045e 0x197c199846d0672 0x6fa117c66b0dc2) (w 0x19f41f586890c92 0x81432f870f01f6 0x81432f83250e92 0x1164117837104d6)) (q (w 0x81633585730772 0x284057810302ed 0x81426c82c6815f 0x2be10280af02b2) (w 0x201a0acc0b70f8d 0xb2a0bbc7730032 0xf542a94205855e 0x12402080390aea)))) (q (q (q (w 0xd2420585fe845f 0x1c64228817284d7 0xa5c16641738982 0xe2c1ca8497045e) (w 0x2b2163c601076e 0xc8425a83150302 0x2b626085ad084a 0x8be2e9822f0b9d)) (q (w 0x130435d42d7815a 0xc561358600860b 0xcda152c2a50671 0x6dc0d743b78f16) (w 0x6de17d83fa835f 0x1c7a14dc0430535 0x47c2dc43ff8486 0x155c1d4831a88a3))) (q (q (w 0xd42c5431b834a 0xb9c305860d0636 0xdfc3e5809e85cf 0x17fc17385f90a8a) (w 0x54c2a986010816 0x16b414442e784d6 0x49c01083148637 0x17742d6813f0f96)) (q (w 0xb9c2ee828905ce 0x11443e540218b5a 0x842d6831b058a 0xa7c01141278282) (w 0xe541dc84968047 0xfcc3048321015a 0x8409385dd062a 0xefa056c22f0043)))))) (q (q (q (q (q (w 0x2b430041278632 0x8601085fb04d6 0x2b609c812103f1 0xc52021c04309dd) (w 0xb1c16b412182e6 0x48618a83ad0242 0xe1430587c10439 0x102c2ff820f00fa)) (q (w 0x34407480f10b16 0x183401083150bee 0x49a09cc5f90242 0x1414354869706fa) (w 0xc54401826906ba 0x183401085f70486 0x272093c7c10242 0xc540ff83bf0192))) (q (q (w 0xc7c022874b00a6 0x34c06d858b0aae 0x14e2b68315024e 0xc5410784c706e5) (w 0x140c22b86368193 0x1b2c07b854d067a 0xaa41be84df00ea 0x224403086ef0412)) (q (w 0x183401085f70632 0xc5420585ff0242 0x4e4064860b00a6 0x15a42ba40218bf2) (w 0x154c30283d50a76 0x14e2ee831507da 0x3b402940218042 0x841328545099a)))) (q (q (q (w 0xb0a010c315075a 0x119418a8311052e 0x14e208848d0042 0x14c030c0210bf5) (w 0x32615f833880a7 0x135c20483290ae9 0x1edc15682b50836 0x14c01083150ab6)) (q (w 0x1f5c0da402180c2 0xf1c10640538452 0x1db2030c471084a 0x14ba076c281093a) (w 0xf9401040f78716 0x49e11480208243 0x4e61c583950fe5 0xbc17e81f1088d))) (q (q (w 0x1ec09d413f861a 0x5e406801700ee 0x1de2cf82890a4d 0x1aa03dc36d0549) (w 0x26c3b2413b8122 0x7c604185ca82e7 0x21042e541f990fe 0x10cc40f853083ff)) (q (w 0x83623f871c8413 0x12241cd80ab0dbd 0x21d442885268157 0x83e04380910b96) (w 0x8a644688750b3d 0x1c0c2cf420f841e 0x24443a85cb053e 0x83c114809b010e))))) (q (q (q (q (w 0x83e1a4865c8137 0x203c2e5409b8136 0x9ae048822f810e 0xac40528049017d) (w 0x7a2144c66901f6 0x1712064c3650192 0x3ec156867b0e92 0xa961dc853083d3)) (q (w 0x190c2d080c903d2 0x43434480fb0d16 0x8241b2852e8193 0x32424781110866) (w 0x19a407d82890cba 0x7a600686948193 0x190c32e826b0f05 0x220434481e90b42))) (q (q (w 0xd9407b868b01f6 0xafe32186888513 0xe242d0865d021a 0x3dc3458289071a) (w 0x444104428986ca 0xafa104c669091e 0xbc32e85a106de 0x2fa017c3670a12)) (q (w 0x138408a86730532 0x124c3a485410be2 0xd741b8857f042e 0x1a2407d81d50b6a) (w 0x85e1358346822b 0x4542d086430cba 0xbc265868908fe 0x1a2c15280fb038a)))) (q (q (q (w 0x3ec06482890412 0x172a017c09b0cd2 0x26e3b782b304f6 0x1dbc1c0810303fd) (w 0xbc064c02101f6 0x4541078668822b 0x26e073809a822b 0x820ffc8530ea5)) (q (w 0x1e12017c02f0702 0x45401785f110ea 0x19740498228805f 0x74c2e541158692) (w 0x22341eb8185012e 0x186a04bc093064a 0x456334802f022a 0x1da0c2c3490cd1))) (q (q (w 0x4343444077801a 0x83e04285ca8413 0x3ec142809f06fe 0xbe017861b022a) (w 0x10c14d81750839 0x133414a81b9109a 0x80419b41158632 0x13e20bac79f0472)) (q (w 0x1ec004420187ba 0x1072114c38f0712 0x9cc426423985de 0xac44094285899a) (w 0x10e438485348513 0xaac1c783008537 0xe241b283bc854b 0x113420982a50012))))))) (q (q (q (q (q (q (w 0x94c12780590536 0x80407e82710492 0x3ac23d8003082a 0xc641448007099a) (w 0xa6c2264059822a 0x924127826f0312 0x3ae23d8319099a 0x3f60d6827309d9)) (q (w 0x9be26682850501 0x62411c82290d75 0x9ba114c295099a 0x11ec26680eb01fa) (w 0x12d423383b681fb 0x11ec12983910ec6 0x8a412e81748473 0xa5410080fd0312))) (q (q (w 0x8e400380f508f6 0x133408a83190512 0x3d4075805881eb 0x45400384cd0472) (w 0x215a003c3190512 0x57202cc00906ca 0x209419640eb855a 0xa7c02c80eb0006)) (q (w 0x16618c829f0316 0x3d61e1834f0789 0xbc003807b00b1 0xa34147815c800f) (w 0x166170800f0026 0x1b0c1fd84270b81 0xa5407d83c305f2 0x1640be8319099a)))) (q (q (q (w 0x1c01784cd07ee 0x1c07d8110800f 0xa42003c02f099a 0x166199888b0d1e) (w 0x195203dc10d0ca5 0xa5c1e840fd821a 0x5761278778822b 0x7820bac1890839)) (q (w 0x63403f417d839e 0x62e34f84948313 0x101a0aac1c502a9 0x14a40b581a3037a) (w 0xb8c17882cf0d6a 0x124436584a9069a 0x15042a6825f07f2 0x794002847f02aa))) (q (q (w 0x82002c213038a 0x234341416b83fe 0x17e193805e831b 0x1e32002c2430009) (w 0x123400241a38efa 0xc1c21e863c800b 0x2434041bd8622 0x17840bd85f283c3)) (q (w 0x4c007865a82f7 0x78600781e083ff 0x8a61b4837503fd 0x1cd211cc2410bf9) (w 0x6f2127c1c50486 0x135c42482cd0652 0x10f410241bd853a 0xa7c275420583fe))))) (q (q (q (q (w 0x97e31684a084bb 0xf42113c2270041 0x142c25984f70d0a 0x180a137c2650b12) (w 0x2cc010427185aa 0x9c61b482708167 0xe8434d82fb0e49 0xa8c176428588e6)) (q (w 0x18e419880670736 0x18b412f86a3033e 0x179c2398325050a 0x16a425f8483021a) (w 0xe6c19287ec80cf 0x67e2fa80b5075a 0x21bc043829f0a21 0x1d4c23983250686))) (q (q (w 0x19e2fa8067033e 0x19c0cfc3490bcd 0x97e44385c080cf 0x1f6c142c70d10ad) (w 0x1a940438511064a 0x3be077832505a6 0xe841cd86ef07a1 0x17d4033856b01de)) (q (w 0x7740104067833e 0xf141ca818e81df 0x19c2f484c50786 0x135c1e841dd8bea) (w 0xa3e2938311060e 0xc1c1e8818f01ed 0x19c2f485f50622 0x19c2f480fb03ba)))) (q (q (q (w 0xfdc09f83aa80cf 0x151c34f80fb065a 0x11fc13780bd0ece 0x19c25385e7095e) (w 0x10ec00385df099a 0xe2408a805a81ef 0x63c42486bb0b82 0x16e07b84cd064a)) (q (w 0x3dc02d80fb0b61 0x67c2f4405b899a 0x204c41840f780b6 0x3dc15582b90682) (w 0x1b242e040f78612 0xb2c01c851102a2 0x3dc17c83091026 0x3de02d85e9033e))) (q (q (w 0x67c08ac2ab0319 0x215c288413f8b12 0x97c4468091010e 0x14420eec35d031b) (w 0x97e44681510122 0xa7414986cd0761 0x1a742a385c10d3e 0x8d421787ff0bbe)) (q (w 0x7740c6862d0be6 0x2f407b84a7064a 0x67c033805b0bd2 0x9fa07bc05b0bd2) (w 0x14420c6c2810832 0x39c3b7887f0566 0x16240eec3490bce 0x16e02d85e901ee)))))) (q (q (q (q (q (w 0x3de377805f07a1 0x9be02d88850a4d 0x9442f58455017d 0x123402d85f100ce) (w 0xd2404b85e684ff 0x9bc1ae827f0bbe 0x4fc37780670706 0x21d42f540f781ee)) (q (w 0x67c04b85df04a2 0xd840ee85890706 0x16c2f880f70ad6 0x146c1e8406780ce) (w 0x17a404bc3b9031e 0xa6429340f780ce 0x17c41f585ed055a 0x144209fc48d00b6))) (q (q (w 0x3dc09f876f0206 0x3de03385e901f6 0x17a416882d90409 0x4fe07b803900ce) (w 0x4fc0c781bd0a4d 0x16c2d480f70072 0x1442033c0670bd2 0xf8400c836d1116)) (q (w 0xa7439783c7059a 0x6629380bf051e 0x12bc2f388750a4d 0x20ea02dc05b00ce) (w 0xca416182cd0e8e 0x1ff2033c29d0662 0x73c01040bf864a 0x4fe3ad802081ef)))) (q (q (q (w 0x820c7c0911119 0x76c010411d823a 0x6f60ef8020833f 0x820e7c2190041) (w 0x78c01041db844a 0x48e091802083bb 0x820e5c1cb0041 0x88401041cd839a)) (q (w 0x4a6094802083bf 0x4c2095c12b0041 0x8cc010413183aa 0x78e394802083ab) (w 0x82102c7510041 0x1dfc01042198462 0x8963eb80208443 0x8204cc0990041))) (q (q (w 0x1f8401042318bca 0x40e08180208467 0x82128c8530041 0x984010426f9112) (w 0x2e005802084c3 0x820f6c1ed0041 0x7f4010427f9086 0x7260e4802083fb)) (q (w 0x820cac1950041 0xd6c01042938da6 0xa662878020852b 0x8214dc7750041) (w 0x33c01042a38db6 0x2be0578020819f 0x82152c8070041 0x5f4010417782ee))))) (q (q (q (q (w 0x5ce0b9802082fb 0x8e2010c0530041 0x18432b405380fa 0x195c22a86548473) (w 0xace21d83eb07de 0x2c215fc3070ccd 0xf2c37540b186a6 0x11fc12181c504aa)) (q (w 0x21c1a342c38426 0x1b841b683650026 0xb16017862e8027 0x3c2d580090b8d) (w 0xd941b68013042e 0x3e30980098dc2 0x2032009c4610379 0xff210bc1c50422))) (q (q (w 0x636264818d08c6 0xb1e34886cf0e9d 0x1972167c2130e25 0xfcc1f684430472) (w 0xa9406642398bce 0x28401882c885a3 0xb4c095853285a7 0xa741ea80cd086a)) (q (w 0x51a095c5bf05a2 0x1b7410041478b7e 0x2b402181488403 0xfb41f385e70caa) (w 0x51c100865704e6 0x1974261825308ea 0x3b2021c5bf0c4a 0x11d40a3804303e6)))) (q (q (q (w 0x189426185bf04a6 0x12243f940438cba 0x10b415683990eae 0x195c0e08257035a) (w 0x179c1f684430472 0x5b2056c6250986 0x1d5c10d841d030e 0x16fc212840d0f5a)) (q (w 0x1952076c1b90986 0x5b632b814787ce 0x18fc024803309d5 0x195c0a380ed053a) (w 0x189402180ad01da 0x10d42dd40338cba 0x782021c3d50022 0xf3c16482e905e6))) (q (q (w 0x10d41938469053a 0x4602183d50022 0xdb421e87d903fd 0xe4424829d09ae) (w 0x4435883d50b96 0x4600880cc8087 0x782056c2151005 0x12e2066c329064e)) (q (w 0x7da076c3a708ba 0x5160e581fd028a 0x21920e0c0110b81 0x38c25241e18982) (w 0x11fc3aa8589072e 0xefa071c5e1094e 0x7ce1ca8101051e 0x9a410582130165)))))))))) (q (q (q (w 0x1624286824501ae 0x129407183970a9a 0x12bc07881f30bea 0xdc400485e7021a) (w 0x1f2427340e38bc2 0x12c09980810bbe 0x7042a6814f0a06 0xbfc17c85f50f46)) (q (w 0xefc0f9858905fa 0x155418780f303d6 0x179c25785e101c6 0x16c1b880b50012) (w 0x9140d084028097 0x3a42c440818176 0x2ee25780d10102 0xe5c2c480d30101))) (q (q (w 0x17840bd80bb077e 0xc3408085f500b6 0x242f3810d095e 0x19a040c04b0ad6) (w 0x19e0408527051e 0x149c147829d0dcd 0x242f3810d0032 0x15c01a814a8033)) (q (w 0xecc3c4843f0b12 0x41420080290bea 0x1e5c27e85e102f6 0x16c00882ad01d6) (w 0x242f384af021a 0xc34033835d0096 0x25c00c81c1084e 0x19838e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(2,314474553042879622396837797929),(3,123708011634800),(4,1843415),(5,123158255706164),(6,163),(7,123707272642614),(8,229),(9,16577232948),(10,702641815212294172),(11,10801235123717297160016109384839168021),(12,11275001896),(13,15100821661),(14,17047003262),(16,9335137974921981083700),(17,90169349832837),(19,122060220211335),(23,16107708528),(25,1148535560240545856),(26,127005875232893),(29,93394205601230858849075253),(33,1876193),(40,4422080338314117699579800034803847),(41,37782141889190203077427231),(42,860288146155643045),(44,120957353345158),(47,1794205),(48,77077913371533558110601384),(50,4685909879623765975069),(52,127008694296791),(53,1040449725516660871),(59,131956697653398),(60,1396163717401862163),(61,139103255052384),(63,4828255632155160073100154185134072239816556584),(74,67),(76,7896012694752540540980),(77,14429986975),(81,1148557009375518910),(83,140200686117036),(84,140202430685341),(85,631415919036265032420110344324),(86,38388006873149807222063133),(87,16912449588),(88,995397782834741403),(89,12617777204),(95,1761485),(98,1108005919286091926),(100,15101075508),(102,14161658060),(103,1107991073731559476),(111,135254360244371),(118,9408911459111648346271),(119,12617924660),(122,1153045214363517088),(123,12013690932),(126,139103523487844),(129,11275493428),(130,9408974517204422500559),(131,4612235510912603635741),(132,631425591586592153365460287678),(134,2072663),(135,29318849481636657039179805),(136,140752589529248),(138,14430101663),(139,11363649248705133297709),(141,3568538476257635046128936893837132156448686086),(142,95119098552372),(144,869298643609600052),(145,92919806599220),(146,1135030266232430748),(147,139101174472756),(148,125905692565556),(149,125908443381812),(150,981902929958592674),(151,1026915284316102788),(152,1026915284114505781),(154,11437445232199360462895),(155,127008023134391),(156,9408852910117939150934),(157,127008023134343),(159,12617965620),(162,40878426302497288868861098451729965108),(163,125358687707222),(164,100615448461398),(165,819750800968704134),(166,1035927981531660455),(167,130857387475110),(168,15503909011),(170,130868618329269356340879401),(171,12728730841903350251586),(172,6973598931523067756676),(173,1008926177124515936),(174,1040437629077045423),(175,1071983717189468310),(181,118210117550132),(182,126459139768406),(185,83022322901044),(186,1135037413527748797),(187,9195003956),(188,102266259734690),(190,103365100068916),(192,1153054011731607725),(194,131956428636247),(196,39553070138615071318836463084618319788577432862759),(197,15385147566806989807669),(198,9335137974920974434463),(199,15503908999),(202,1144049557564473396),(203,15436906537),(204,126459139309598),(206,9372026984762030350542),(207,103366039732276),(209,1108012517094457479),(210,38388006850631808145678353),(215,1085469776657268881),(218,1085473625552068770),(219,633901471333108000992504938695),(222,11946721332),(223,138553902006396),(228,9408852893623519559732),(229,12282388532),(230,12550823988),(231,106115557187636),(234,139100905775156),(237,106115557072948),(238,12617809972),(239,139100906020916),(240,1148550411231813822),(241,12282265652),(243,14130777965446639697951),(244,14765260959),(246,140754468184116),(248,87421308944516),(250,104465886920854),(252,87971601768580),(255,14631420108),(258,9298023809293376258100),(259,12953297046),(260,131949717749847),(262,4686036004055584063548),(263,100615448477828),(267,19647332212729982784610326),(268,1139514621251829812),(270,314465182133594509408584589334),(271,1026940575633997924),(272,15235055668),(273,1139514621251829917),(274,12617998388),(275,106115556941876),(276,16980353230),(277,74356280534697629862477956),(279,14429642886),(280,1026918582850756660),(281,139101174423604),(282,9371954918371362455710),(283,14429905032),(286,1720444882952659003),(292,869299743725289634),(293,869299742987010207),(294,1148524020670759074),(295,38385793119740276307656724),(296,108314512900148),(298,37783433354935644885319712),(300,126459139506230),(301,140200551833772),(302,1035945571167289477),(303,1040449722697941032),(304,125356272173108),(309,1761431),(310,37176867309135595300978710),(311,118207835955252),(312,1153060608935755995),(314,1724914395572043808),(316,9408924972109620846768),(317,14429716615),(319,1026918582850715700),(322,13825712261),(323,130857387614374),(324,127008023117957),(325,16174915720),(326,887298196832829572),(328,950348591616016516),(329,16577429556),(330,135804988227636),(332,13154877492),(333,11945877556),(337,12617670708),(338,14161313844),(339,628947897159989211547749826710),(345,1135024767532671062),(348,122060220784775),(349,9335137989766461898914),(350,1035945575865442438),(351,15101280465),(352,569519219118942952499522371718),(353,38388006913682203868569632),(354,16107044928),(355,19647258425753688349073437),(359,37781330218940160975093792),(365,19647258425752038611853334),(366,1144031963700273247),(367,1153054010859307201),(370,262474118076930293647676858374),(385,88517128732700),(386,1148550411231936732),(389,127007485730952),(395,1040449722496647302),(400,1148550411634614491),(401,12282232979),(407,12953297032),(424,1135030265091489948),(428,1794203),(463,9408947493956786569375),(466,17114521759),(476,1843405),(477,1153061706366836926),(486,10738720915),(489,77380550699847784177467564),(491,1228933),(493,14429610120),(509,77380550699847784177729740),(511,96718751479049958212427805),(514,1008924524165496928),(518,77077913371533558848757922),(519,139104395993293),(523,1720444882952634419),(528,8264852992934283845665),(529,1148541615004549255),(532,9408924972108614082722),(537,9408920465212465315952),(538,116009349562505),(539,140204713058509),(543,72846562295392469364818062),(544,125358687567913),(545,125358688239702),(549,139103657705574),(553,1720444882952806462),(567,127008962699430),(574,122060220711091),(576,1085498367919128721),(579,11806208975238309601309),(581,1445725307562344510),(584,14020088513050138124341),(593,1139548160517439645),(601,1153045214363123871),(603,14093884498192089202719),(605,19647332235249081842401300),(606,633902378433359641026944958668),(616,127008023134358),(617,127008492937414),(618,15100780677),(621,3219733),(622,12655038443398636167190),(624,3547445),(625,1085469776657326242),(626,1153054011731746992),(634,3416373),(635,1085491219013312672),(637,3383607),(638,132506654990502),(640,2056412),(641,3547447),(646,3547457),(649,125359358738473),(650,1335348),(651,1396149973036736534),(652,11437553318590417354774),(655,864791743903596608),(657,125359359328352),(658,15101100189),(659,16107995304),(670,1008886589873487968),(671,37783433305389451108974621),(673,38386863053417298511839264),(676,131956697989216),(684,11437553318590417379350),(692,132506655137927),(697,1843419),(706,130857387548838),(707,711649014467035166),(713,83021986971678),(719,16108011748),(723,1108018014988288207),(727,130857387729111),(729,123709958094993),(734,9076870067985174896847),(736,15436906664),(739,968362990125498500),(740,131956429095008),(741,9798992004),(744,139653413634174),(746,126459139850336),(748,1153060608063275196),(753,139104395993248),(759,131956697432092),(771,9445602263833949544608),(776,38388006850631808615440401),(784,8523395679379461947524),(785,887309742778802308),(794,16979828883),(795,11437373174605322534943),(799,132504104542374),(800,17114521807),(801,4686035992508094652447),(803,1040435979809603750),(805,107764891705510),(806,1144019320927789214),(807,1148550411634393254),(808,132505044304008),(824,132505782591621),(828,1153045214430617793),(841,123159665180736),(846,14093884498192760234015),(847,3416445),(848,130857387319462),(851,16980263069),(852,3383679),(854,711647912471830561),(856,1720453),(857,2056325),(859,106113677393950),(860,675614717339238430),(861,1153054010859307228),(862,15237582609869884022815),(863,7932847631706153353351),(866,125357211394112),(867,13960249489),(872,1720413),(874,131956429094999),(875,16980386007),(876,1153054010859290784),(879,968383332164452484),(880,1802455),(881,131956697727040),(882,126459139588160),(884,13758939272),(885,37781330218939061262123040),(886,15101075592),(887,1679517),(888,963858837386477632),(889,1085473624411111560),(890,88521222914112),(891,88521222914078),(894,123705595445384),(895,116010759012502),(896,127007553347720),(898,9371806280889343991966),(902,121509860581509),(904,123708883902597),(906,15101288658),(907,1711489367120257146),(908,1153054010859167904),(911,11806353092076257116189),(912,38385793119740276106379296),(915,1387141674270367780),(918,1396149973036736550),(922,19647332235247982129446932),(923,8855301951524280041616),(926,1153027620096827559),(930,38388006873161902185701407),(932,1384608),(934,1228833),(937,1761476),(939,1153054011731583152),(943,135254360244374),(947,14093884498192089145375),(948,1153060607928934560),(951,1310853),(952,9372081014208897974367),(957,9445872513900143747260),(960,77380661420849018577494191),(962,16107995177),(963,8855256897381701705751),(967,963870386419851397),(968,141302345474184),(971,132506252263560),(976,1085494518889906311),(977,14093884498192089227295),(979,9297978755151536250903),(984,824247802385203332),(988,139654084722814),(989,131956697645110),(990,138554573095036),(991,16108011621),(999,16979828869),(1001,1950157049103310870),(1007,127008492937426),(1011,108312969494662),(1012,76473450488747290592059524),(1014,1135030266031128732),(1017,981902380337037398),(1019,15237582613718174720022),(1021,8892402622299001897102),(1023,15503966423),(1024,127008023117960),(1025,38388006873149807557795872),(1026,1108018014988132518),(1031,1761413),(1033,13960265861),(1034,140202431144134),(1035,15100797064),(1038,108313439436965),(1041,132506252247176),(1042,1035950524204638342),(1052,10738606213),(1055,14429520007),(1056,1310855),(1067,1802373),(1069,15100993695),(1071,140203236540623),(1073,1108003719927685270),(1076,1153045212618539184),(1079,1108007568553951367),(1083,132505044287624),(1087,10738720903),(1093,1802387),(1094,15503909014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724459,get4 s2724459 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724459 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x44407825f0b81 0x85a00cc0190bce 0x9d2014c24100fa 0x145a025c7a3048a) (w 0x7fa02bc72d004a 0x4433c85e304e2 0x132c07d876906de 0x19e17b85bc80b7)) (q (w 0x2063bd87e9093d 0xc12014c0d30051 0x25e1b784370272 0xb94271811703bd) (w 0x9420f819109ca 0x13d411e8417095a 0xf9c22186a90fee 0x150c282850707e2))) (q (q (w 0x16fc32c820b04d2 0x16c3128243098e 0x169c225405b8caa 0x116c24287f307ce) (w 0xdf402d85d90942 0x1b6420786bb01a2 0x1984263836f0caa 0x16e0088613012e)) (q (w 0x25e04f876f0b25 0x1894095800b0885 0x9fa05dc265075a 0x5dc05e80990e92) (w 0x1bb404b809f1082 0x4ac05d86530de2 0x2c4137409784ca 0x9441468227039e)))) (q (q (q (w 0x26c3a986e10a2a 0xa4c093837a8137 0xac013875f069e 0x2104050820701f6) (w 0x1b843a982eb0122 0x2ee0b48018804f 0x3ba071c12701dd 0x5dc04d40eb88d6)) (q (w 0x11b40774027804e 0x9e013809681e7 0x25a07bc0f70379 0x25c048809b101e) (w 0xd12013c0270142 0x244050802b01e6 0x25e07380b28057 0x9f204dc46701dd))) (q (q (w 0x2ce12681790f02 0x198a079c3e90cc9 0xd2401341018692 0x40421280f3022f) (w 0x2cc094811d0032 0xa4c04d81cd0986 0x77408581c901de 0x2cc0c38449004e)) (q (w 0x26c14984c3036a 0x3bc0e681dd0216 0x4a408e85268167 0x54c40e829881e7) (w 0x42c0e4800a8203 0x44097412983ba 0x94419a412b8006 0x11b40ee81290256))))) (q (q (q (q (w 0x2cc0ee80f301de 0x6407981008167 0x3ba079c1dd0016 0xcec420809f0132) (w 0x25c07980fb004e 0x3bc3e9854c8133 0xe14123807d0956 0x19b42cb861508fe)) (q (w 0x25c013813f022e 0x1ac4040407d8166 0x734131873d0c7e 0x8cc071827d08da) (w 0x1f405784c90042 0x774085809b012e 0x181a010c0990166 0x8407d84cd044a))) (q (q (w 0xf4a010c1dd0132 0x76c090842d0022 0x340da8021024e 0xa9203ec021039e) (w 0x20619c8333103a 0x32403e800b0da9 0xfcc00c407d804e 0x61204bc0c90016)) (q (w 0x4841258281035a 0x76c01380e70a2a 0x25e04b80c90042 0x1d14005835d0101) (w 0x19b430a85970133 0x76c10580270692 0x25c03e8127015e 0x9a03ec0210192)))) (q (q (q (w 0x2bc0ed820b0132 0x165c30a8021024e 0x2c2e440978192 0x1f404b866d0986) (w 0x25e01383490192 0x21fc081876f0a79 0x25c03e82770016 0x1f606481170042)) (q (w 0x8c40a281250581 0xa54040881d06a2 0x49c013833b0022 0x9240f1800b044e) (w 0x1454090815d03b6 0x32403e81cb0042 0x8601b80188017 0x19da013c0110c2d))) (q (q (w 0x59400c40378022 0x20fc00685c680fb 0x5442e5408187b6 0x148c02486f2812f) (w 0x10941e48449030e 0x29c2e184290986 0x198c20680608133 0x170c12b82530132)) (q (w 0x9e41dd815a80c3 0x12242e184290eae 0x109423880610962 0x62439640618986) (w 0x442ea40998a06 0x152423786648137 0x56a053c66907d6 0xd5421a85a70dd2)))))) (q (q (q (q (q (w 0x56a059c5c308d2 0x1492064c3a3073a 0x21404780150c46 0x1592079c17301c7) (w 0x1542080c0dd01b2 0x15942c380db007a 0x5401e854e81b7 0x21406d80d301ae)) (q (w 0x34404f8841014a 0x3cc3a6401590b6 0x29400a80b5001a 0x3642c3401581a2) (w 0x1ab4210403d8a7a 0x21401e883901b7 0x54068808b011e 0x15da00ac0d1013e))) (q (q (w 0xe4c064403d821a 0x16608580588193 0x62079c2130535 0x6cc00c41038362) (w 0x45e08f80188217 0x6208ec11d0031 0x6e400c411f8352 0x4960dd80188243)) (q (w 0x62093c1ab0031 0x12400c4045808a 0xfe01f80188093 0x62091c1230031) (w 0x50c00c4129827a 0x4e60a080188257 0x6209ec1630031 0x59c00c413f82c2)))) (q (q (q (w 0x5060a9814c8033 0x4ba0a1c1530295 0x48400c412f82a6 0x52e02482c8828b) (w 0x720a6c0110c51 0x91c28b415388ea 0x58609280fe82bb 0x208c052870d0116)) (q (w 0xa7c42b83d70032 0x12403e408b828a 0x59618c880082c7 0x1f432381170491) (w 0xe001825c822f 0x1bb20b3c0490595 0x842e54169807e 0x2820b9c0a50043))) (q (q (w 0xbdc409417b807e 0x4ac04b82b1033a 0x152405386650b5e 0x29e21d83f307d6) (w 0x1d4049815d0c29 0x29e053866882bb 0x88c05c4185894e 0xaec31384870af2)) (q (w 0xfc420f82870252 0x12ac23f866b095a 0xd5c12385050a9a 0x13ec281837d046a) (w 0x57419f86630c2a 0xcac150801f0126 0xc2433882c9054e 0x2f425382890082))))) (q (q (q (q (w 0x61415884770b86 0x13440598620803f 0x5440c2801f080a 0x7e2e184770562) (w 0x56a059c039107d 0x2aa05cc6ef00be 0x1904142881506d6 0x2ac320815a8157)) (q (w 0x1bd405240ab8b86 0x616047820e82bb 0x34437b80530c2a 0x7c20c3c0a50142) (w 0x61c0ae41898112 0x21dc2a4415d8092 0x44024815d053e 0xfc403d866b0ca6))) (q (q (w 0x1bbc05580110cc6 0x4428940ab8172 0xa7c0ac825082bb 0x59c16680a5055e) (w 0x170c0ae83090092 0x442a480ab0172 0x2e612084ba8157 0x26a010c03f0041)) (q (w 0x1acc084415987b2 0x30c04480c10b96 0x12405080a50106 0xad4095814e8113) (w 0x172c041806c8183 0x11a43f686b106b2 0x30423883df0d42 0x994044406d884a)))) (q (q (q (w 0x5742cb83a500f6 0x1202041c1590cca 0x94407f8175024a 0xa2c0088351014a) (w 0x21411540898092 0x13f4350815f0116 0xa430a81390c9e 0x152421280c10112)) (q (w 0x9942bc85c308e2 0x194c0088049017a 0x48c0f1408980f6 0x4404485d48183) (w 0x101414f814a8113 0x22404d888d0562 0x27c02280fe8113 0x57404440c38142))) (q (q (w 0x1522041c0ab0106 0x1842ea40898022 0x20c31380110112 0x20e0ae804880c3) (w 0x226199871701dd 0x1ae2053c061014d 0x31433840ab8092 0x165c2e58813011a)) (q (w 0x7c0a882b108ee 0x189c00580610cda 0x2ea053c0b3014e 0x29c04d40b38242) (w 0x190c35b80a48137 0x19ac00580610cda 0x189c04d865300f6 0x4e40a2409b8106))))))) (q (q (q (q (q (q (w 0x198c1f885490baa 0x5e40e88116814f 0x1f4081811f0262 0x1852081c1390032) (w 0x44041809b014e 0x49406d409b8c4e 0x4e42cb80190096 0xfc42a485d5006a)) (q (w 0x19b4086866b0426 0x29e04d866300c2 0x24c09b81390dfd 0x29c11b86528213) (w 0x23c06085ca814f 0x29c1f880a1010a 0x1942047c0110cc6 0x29e2e1815b025a))) (q (q (w 0x87400f820b03b9 0xdf418b859701b6 0x1f7c09d8075011a 0xc4c053832b09a2) (w 0x15242ea8801063a 0x185404d80610cda 0x1b4200fc011011e 0x3cc27e8803019a)) (q (w 0x14640f781c30266 0x85418140a78486 0x14142a682690ece 0x34405384fb0a06) (w 0x90c05080a500ea 0x19ac2a485d50516 0x4400f865300f6 0x184336808f0c2a)))) (q (q (q (w 0x29200fc0830136 0x15400c403f807e 0x2ea02ac1f503f6 0x26408d40618216) (w 0x15c1338079026a 0x143411f81c502aa 0x1f203cc4e10a06 0x60c098405580aa)) (q (w 0x1f600881be80f7 0xa0c13e80e70c99 0x1ac40404083845a 0xa0a040c3250092) (w 0x5a40b9408f81f6 0x7fa04cc0fb0646 0x21a204dc4b3072e 0x23c04c813d0e0a))) (q (q (w 0xb7c38c809b0242 0xd9415f40a781f6 0x7fa06dc3c30782 0x36c1ca810b8716) (w 0xbf41d541178222 0xf0c07a83fb0136 0x74c01040f589ee 0x47e02480a48237)) (q (w 0x47403040f181e2 0x47602486ec80c3 0x49e09381290031 0x18a2094c00b0c1d) (w 0xac0b5412d8016 0x172a015c6e10932 0x21bc1a180870d62 0xa2a09ac473064a))))) (q (q (q (q (w 0xf2c0c541378092 0x3542c7413d8a0e 0x7fa06ac1010ae2 0x4d41d0839b017e) (w 0x34073818c8203 0x90400b86ea81cf 0x64c0a040178172 0x4d600886748173)) (q (w 0x9140a2c48b04d1 0xddc1b581fe829f 0x31606281fe82ab 0x8620acc00d02f1) (w 0x343d8415b801a 0x57e006829082bb 0x6a0b9c00d035d 0x3436f401b801a))) (q (q (w 0x38e00680e282eb 0x2006c00d0205 0x60e2806f00e2 0x1be18482ab02cd) (w 0xffa038c36d03fd 0x2433441038422 0x4408b80f482f3 0x5ea07ac4cd0632)) (q (w 0x20e04181310f1e 0x4e40fd811b00a9 0x131408b411b88f2 0x5ee074811e8263) (w 0x12a0c1c4310b09 0x3ec098418781a6 0x11602280a48317 0x1120c6c0110cdd)))) (q (q (q (w 0x60412d404581f2 0x19f207cc1e10856 0xf42c041818896 0xce0198660807b) (w 0x64633f81010cad 0x6762ca81010b49 0x68632981010cd9 0x1a603482bf1001)) (q (w 0x6a633b81010ca9 0x6ae32e81010d15 0x3b642f843101d9 0x26e06d81110135) (w 0x36e2c181010aed 0x44607680a903fd 0xc14082836500e1 0xa7c2e540718022))) (q (q (w 0x6b601088230f42 0x22a07ac6b701e9 0x15432e8149100a 0x4e423c80490212) (w 0x199400486568117 0x19520d8c08b035f 0xfbc21d859f0212 0x6cc021801e8367)) (q (w 0xb6c03940438362 0x46403a859309b6 0x75c0ec809d0a3a 0xb0c01d80d10696) (w 0x7fc19086610486 0xa7c15680630426 0x1e5c0d681c50c4a 0x1954309811d1046)))))) (q (q (q (q (q (w 0x4dc0248043003e 0x32411a885680c7 0x1ffc0b2806f012e 0x1ce0248101031e) (w 0x7c02d80630cbd 0x10e021813700e6 0x6bc02181790cb9 0x12403440438022)) (q (w 0xfbc21d85490caa 0x632031c0430022 0x10e031804307de 0x5a4047807b014d) (w 0x7fa031c121099a 0x6b415683290e2a 0x1a60248797026e 0x2140d64073803e))) (q (q (w 0x35c025407b8236 0x216c10985610b42 0x1cc30d8689008a 0x216021801f021a) (w 0x183a047c07b003d 0x129c00f808f00c6 0x186c04c862e811f 0x216042801f011e)) (q (w 0x12442a0807900fd 0x2542cc859d0796 0xf340d640798426 0x1c9c03c807f81d2) (w 0x11fc10986430076 0x23e1218043003e 0xcf4281854d08a5 0x1e9c3b8855909ba)))) (q (q (q (w 0x1243cb82a900fe 0x4340f284a70676 0x10c00f808f0486 0x47403f858e811f) (w 0x23c03186310c86 0x43404284a7003e 0x133c04d40638086 0x3a4253826500ff)) (q (w 0x190c2d082c5011f 0x7c08680630d12 0x1842031c0850086 0x216c2af8599034e) (w 0x10ec3dd83ef008a 0x10ec3de8043003e 0x1c9a042c043021a 0x84c047803b00f2))) (q (q (w 0x43400f847f0c86 0x2143de82430086 0x1e6021810d0876 0x147c39b829f0c95) (w 0x58c02a801902fe 0x11e409c8099008a 0x1bb430740198092 0x10ec00f80490032)) (q (w 0x10ec253807e8033 0x7e4055404581d2 0x434074804502d2 0x11603c8043003e) (w 0x7c022811d0b1d 0x190c3de404580f2 0x43403c8019008a 0x66031843b0086))))) (q (q (q (q (w 0x109418c813707f5 0x11603d861f0982 0x60c0b1871102b9 0x15609c80770092) (w 0x116022868b0c36 0x18e0248817003d 0x1bbc2b084330b65 0x14c2f780d706e2)) (q (w 0x18c3c385a105b6 0x1a2c02281c503ca 0x43403986890426 0x116021801f0032) (w 0x1ee2031c43b0f75 0x42a02ac43b00aa 0x1bbc2af85b30616 0x14c2f780d706e2))) (q (q (w 0x1240bd85990052 0x4343de83ef0f72 0x11402a80630876 0xa6021801f0032) (w 0x18cc156832103fd 0x12408e8797026e 0x1ee40c586e2808b 0x7c00c8029008a)) (q (w 0x4ac01883e28033 0x6600880188053 0xb2c07c84230579 0xc6409b84c100e2) (w 0x61c33f859f0092 0x216c078859b0afa 0x604109801f0896 0xc6021833b0032)))) (q (q (q (w 0x3a4022c189013d 0x604321859b00a7 0x209202ac6190676 0x15433f80710846) (w 0xc6409b82cb0006 0x7c19d80190896 0xc42cf80490086 0x19fa018c0110032)) (q (w 0x6242cd86430262 0x5a404c809f0c32 0x604018862b01f6 0x10c19d801f0032) (w 0x19541f7808a8033 0xa7c04b40318c26 0x10e158818f0296 0x641a480110062))) (q (q (w 0xd2400c403187b2 0x832031c3d900ab 0x1ce16183cb075e 0x28c03bc3ef0355) (w 0x1e600886550cc2 0x141427d80570001 0x1e411d871f0e6a 0x3740e28095017a)) (q (w 0x58404f40578422 0x1d408981ab027e 0xb6c08783ef0266 0x15c0ce8241058e) (w 0x641d680b50422 0xc40e2826507b2 0x10c00886550092 0x11a442f80cc80af)))))))) (q (q (q (q (q (q (q (w 0x15c06d86ef0d4e 0x7fa02bc0430cc2 0xb3c11d80ed073e 0xc41d6806d0266) (w 0x2d4212813708e2 0x1b61ec801901ba 0x904243813d021d 0x641b0806d033a)) (q (w 0x6ac33081c507b2 0x195402b865f07de 0x1b601880430022 0x31c06582ad0ff5) (w 0x384054809f0fe6 0x5a03cc4250222 0x36c03c819d01b2 0xfbc0d5813700da))) (q (q (w 0x195402b865f0426 0x7141ec80190cc2 0xd2402180110062 0x200bc3d90032) (w 0x93c282802509f6 0x19408182170e42 0x71404a80dd0422 0x19c0d140018486)) (q (w 0x117c23480cd02be 0x1bbc35386350f9e 0x75a012c65f007a 0x94109803b00e6) (w 0xf6400c86550002 0x90c0218011038a 0x641a48031002e 0xfbc019400187b2)))) (q (q (q (w 0x400880430352 0x5e1ec80190692 0x18c00080430c49 0x44c059802e804b) (w 0xcbc2bb853f07de 0x4402180490caa 0xf6400c847f004a 0x660e28063002e)) (q (w 0x132407380830175 0xfbc01740318242 0x12432a865f0062 0x6401280110086) (w 0x18c00b84a703ca 0x1894084860e802f 0x12400686128033 0x5c00c80110086))) (q (q (w 0x312000c00100c6 0x87a006c08d022a 0x1c409b81050716 0x7c2e883e70b3e) (w 0x15400880010692 0xf9c0d44017821a 0x400880170322 0xc0ae80a0802f)) (q (w 0xd2400f40198092 0x660008018804b 0x190c0cc800300a5 0x441a4801f0092) (w 0x412c8001002e 0x434000807d0022 0x440a340038032 0x20400080030cae))))) (q (q (q (q (w 0xc94035818c8003 0x24400083ed07e2 0xc11780a08007 0x172c0a8818c802f) (w 0x41f683f10082 0x632001c003002e 0x3f200bc3ed07e2 0x4432a40198022)) (q (w 0x442cc402f8006 0x11c07186fc8063 0xee40ff403b89aa 0xfc40018018807b) (w 0xfc401740198002 0x1061a4802f8002 0x532021c4c10979 0xdc002864301ea))) (q (q (w 0x65c18c83b90086 0xfb41f980110f0a 0x41f88019026a 0xc020801f005e) (w 0x157c01d857a8007 0x10c01b81a5030e 0xc6401a80310772 0x84c0088785032e)) (q (w 0xc0138007029a 0x4d40178041003e 0x41f883f30032 0xadc06f85ca8003) (w 0x652001c4770276 0x75425140058126 0x11b40cf40078002 0x6600081d50d4e)))) (q (q (q (w 0x1e1bc8501000d 0x1972013c0010015 0x407b402f8012 0x423d80048063) (w 0xd61c1814e800b 0x2e000800b0c49 0x64c21f83b3089d 0xab427e81430336)) (q (w 0xde213830d0ad2 0x3ba01dc0010379 0x40e540418002 0x11e00081cc8087) (w 0x78a029c00103bd 0x410240558002 0x18e000815a80af 0x942032c0010441))) (q (q (w 0x413740678002 0x1b6000826080d7 0xa4a039c00103d9 0x415140798002) (w 0x1f600080ce80f7 0xa9203fc001015d 0x40bb40818002 0x216000816a8107)) (q (w 0x4a045c00102f9 0x407540138002 0x24e0008122811f 0x18200ac0010029) (w 0x404440618002 0x25e00080c08113 0x4a204cc0010259 0x4015409b8002)))))) (q (q (q (q (q (w 0xae0f384b68003 0x5b2022c76f0089 0x11a419284450346 0x1a9c003805908be) (w 0x441bc80730032 0x2e40b78050800f 0xe435f80ff0282 0x4bc045401984f6)) (q (w 0x1ac05881710406 0x6201cc0110dc2 0x172c04882b905fe 0x2fc40783090072) (w 0x6637083690452 0x64370806f0451 0xe605b80a48033 0x146370806f02a9))) (q (q (w 0x203c0ba847d01e5 0x159202cc47f006a 0xd7402c858d015a 0xd641a7806b0dc2) (w 0x1b8419280d50fda 0x214041803880b3 0x14400b813b0006 0x5e370832502aa)) (q (w 0x224407817508f9 0x1ac34e85470d3e 0xd641a7809b0b1e 0x11fc00b87ed00b2) (w 0x5e370832500fe 0xbd4226817301fd 0x134c029849b014a 0xadc00080850106)))) (q (q (q (w 0x11dc09d8003084e 0x5c35382290032 0x1efa000c3250dc2 0x4339826b111a) (w 0x169c0ff40018022 0x17c03c808f0007 0x15dc10581370cae 0x41c01a83f107ce)) (q (w 0x4406c865508fe 0x660088440802f 0x1b1c016807b0fcd 0xc7402e820b0176) (w 0x3fc027821d024a 0x29403080750f1e 0x6402481370142 0x36400b807f000e))) (q (q (w 0x19742ca82dd0486 0x129c00086130c4a 0x11840364001803e 0x4405f808d001a) (w 0x1340498022800f 0x18407080e50312 0x12409b80450142 0x197432a83f1001b)) (q (w 0x60008011000e 0x200bc0930075 0x1652002c4a7000a 0xf9c32b400d801a) (w 0x25c0a4807d08f2 0x19541f880110caa 0x600080050022 0x16003826b0185))))) (q (q (q (q (w 0x27c43180b700f1 0x172c05b803e800f 0x1c048808700ce 0x1d4c370832502aa) (w 0x1600083f3000a 0x44003c3ef0ca9 0x60138001000a 0x222c06682af0b95)) (q (w 0x4dc42b81670666 0x660db81fe800b 0x102000c3490001 0x1840318159008e) (w 0x43403f4023824e 0x4e402b8646805b 0xd62b7857d0086 0x11a419382970005))) (q (q (w 0x19d2001c3330672 0x7a01cc01101fa 0xee00480018002 0xe201fc0110caa) (w 0x166201cc03f0676 0x15ec10a818702f6 0x4400080990036 0x4cc27e803c8083)) (q (w 0xae00085730056 0xee40f48037043d 0x166400880e90ae6 0x90c1f6866f0056) (w 0x10404c867303ca 0x4401c803f0002 0x216c02585988057 0x185c021801501e6)))) (q (q (q (w 0x404c80390056 0x16a00ac011007e 0x1b5c32e402b8012 0x242bb402b8056) (w 0xe1c0ab834a806f 0x5141b1835f07ea 0x854069880304aa 0x90c04a83ad006e)) (q (w 0xde00080f108fe 0xbc00080090019 0x794015807f006e 0x3600a83f10002) (w 0x10c00b814900d9 0xfc40088001001e 0x2a006c015001a 0x7fa005c00d0076))) (q (q (w 0xc640b383b9055a 0x3600885730332 0x117c1ae80030af9 0x3cc0448745030e) (w 0x14e428186370386 0x343d186bd0a9a 0x6c086807f08fe 0x8540c340038002)) (q (w 0x3403f8035001f 0x400d8265021a 0xe000817b0006 0x9c00180690dc9) (w 0x2c00a800107ce 0xfc400a40038022 0x541f88002801b 0x5600c81668007))))))) (q (q (q (q (w 0xc6402487910009 0xc642b983b9002a 0x3c2bf40158022 0x340bd801b0b42) (w 0xc00580010412 0x1a001c003058a 0x4400180010012 0x2003c02d0003)) (q (w 0xa000c0070082 0xc1f9800107de 0xd2400a86628003 0x400881a9021a) (w 0xf9c00883d90b3e 0x24c04086b08007 0x1e02480a10b26 0xb3405b82af00cd))) (q (q (w 0x7fc184800502ce 0x1bbc08f804900be 0x8541368106800b 0x6140a9807c8013) (w 0x4021801700aa 0xa42e5400b84ca 0x19402486b10142 0x7401880130102)) (q (w 0x3600080030cfe 0x6a4024802300ed 0xc0c880110002 0xacc0d540038002) (w 0x1600080050dde 0xfbc0d080150355 0x34400280db0012 0x90405080a500ea)))) (q (q (q (w 0x197c0d480070092 0x184c00180110002 0x167a001c00d0202 0x7fc15f87010022) (w 0x43400a83b90ae6 0x2c00180250092 0x4041d686930007 0xa2a002c027001a)) (q (w 0xed40ff888b0042 0x1c408b83950716 0x9c00186270982 0xcc0868005058a) (w 0x4001800d0202 0x4400186c4800b 0x6a2001c027000a 0x1600080110692))) (q (q (w 0x7c00283f10005 0x41f88676800b 0x6a2003c0110006 0x4008800307e2) (w 0xee408281fe8003 0x4343c280110ae6 0xc00380050002 0x22)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724459 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1478 85),(R u101 (R u85 Z2746 85) 101),Z4041⟩,⟨(R Z534 u12 12),(R Z1657 u92 92),(R u57 Z3118 57),Z4155⟩,⟨Z830,Z2009,Z3578,Z830⟩,⟨(R u85 Z1106 85),Z2389,Z3959,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,Z2811,Z4065⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R u100 Z1754 100),(R Z3207 u122 122),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,⟨Z922,Z2061,Z3756,Z922⟩,⟨Z1182,Z2425,Z3977,Z1182⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1559,Z2888,Z4089⟩,⟨Z756,(R u100 Z1848 100),Z3298,Z756⟩,⟨Z971,(R Z2218 u108 108),Z3879,Z971⟩,⟨Z1232,(R Z2484 u108 108),Z3999,Z1232⟩⟩,⟨⟨Z404,Z1603,(R u121 Z2938 121),Z4132⟩,⟨(R u76 Z804 76),(R u101 (R Z1904 u69 69) 101),Z3339,(R u76 Z804 76)⟩,⟨(R Z1036 u92 92),Z2345,Z3914,(R Z1036 u92 92)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z2643 u116 116),Z4019,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1490 85),Z2790,Z4046⟩,⟨(R u76 Z543 76),(R u37 (R u1 Z1677 1) 37),(R u121 Z3143 121),Z4163⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2043 100),Z3616,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),Z2409,Z3963,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z2839,Z4071⟩,⟨Z648,Z1765,(R (R Z3233 u59 59) u64 64),Z648⟩,⟨Z927,(R u121 (R u106 Z2100 106) 121),Z3816,Z927⟩,⟨Z1213,Z2432,Z3982,Z1213⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1580,(R Z2907 u116 116),Z4096⟩,⟨Z768,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3305,Z768⟩,⟨Z982,(R u60 (R u44 Z2229 44) 60),Z3883,Z982⟩,⟨(R u57 Z1251 57),Z2541,Z4003,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1629 u28 28) u64 64),(R u121 Z2942 121),Z4137⟩,⟨(R u76 Z810 76),(R u101 Z1934 101),Z3427,(R u76 Z810 76)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u106 Z2361 106),Z3942,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u52 Z2651 52),Z4025,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1512,Z2794,Z4051⟩,⟨(R u76 Z547 76),(R u101 (R u65 Z1703 65) 101),(R (R Z3180 u58 58) u64 64),(R u76 Z547 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2048 100),Z3663,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1142 21),Z2414,Z3967,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1544,Z2849,Z4077⟩,⟨(R Z668 u69 69),(R u100 Z1799 100),Z3259,(R Z668 u69 69)⟩,⟨Z934,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3835,Z934⟩,⟨Z1219,(R Z2459 u64 64),Z3986,Z1219⟩⟩,⟨⟨Z333,Z1585,(R Z2911 u116 116),Z4102⟩,⟨Z777,(R u101 Z1889 101),(R Z3313 u124 124),Z777⟩,⟨Z988,(R u101 Z2307 101),Z3897,Z988⟩,⟨(R u121 Z1274 121),(R (R Z2589 u116 116) u122 122),Z4009,(R u121 Z1274 121)⟩⟩,⟨⟨Z476,Z1640,(R u121 Z3036 121),Z4143⟩,⟨(R u76 Z816 76),(R u37 Z1972 37),Z3519,(R u76 Z816 76)⟩,⟨(R u85 Z1062 85),(R u106 Z2368 106),Z3946,(R u85 Z1062 85)⟩,⟨Z1386,(R u60 (R u52 Z2662 52) 60),Z4030,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1527,Z2802,Z4058⟩,⟨Z564,(R u100 Z1750 100),Z3200,Z564⟩,⟨Z903,(R u100 Z2054 100),Z3722,Z903⟩,⟨(R u85 Z1166 85),Z2418,Z3973,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1551,Z2858,Z4085⟩,⟨(R Z722 u74 74),Z1809,Z3263,(R Z722 u74 74)⟩,⟨Z967,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3873,Z967⟩,⟨Z1226,Z2476,Z3991,Z1226⟩⟩,⟨⟨(R Z347 u69 69),Z1591,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4127⟩,⟨Z787,(R u101 Z1895 101),Z3323,Z787⟩,⟨Z1016,(R u101 Z2320 101),Z3904,Z1016⟩,⟨(R (R Z1311 u28 28) u58 58),Z2594,Z4015,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z528,Z1652,(R u121 Z3040 121),Z4149⟩,⟨(R u76 Z821 76),(R u101 Z1995 101),Z3570,(R u76 Z821 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2374 106),Z3952,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1390 u92 92),(R u37 (R u21 Z2720 21) 37),Z4035,(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z2753,Z4042⟩,⟨(R u76 Z539 76),(R Z1658 u92 92),(R u121 Z3132 121),Z4158⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,Z3579,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),Z2392,Z3960,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z87 u74 74),Z1536,Z2829,Z4066⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u106 Z1755 106),(R Z3209 u122 122),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z923,Z2064,Z3762,Z923⟩,⟨Z1187,Z2426,Z3979,Z1187⟩⟩,⟨⟨(R u100 Z183 100),Z1560,Z2893,Z4090⟩,⟨Z757,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3299,Z757⟩,⟨Z972,(R Z2219 u108 108),Z3880,Z972⟩,⟨Z1235,(R Z2486 u108 108),Z4000,Z1235⟩⟩,⟨⟨Z406,Z1605,(R u121 Z2939 121),Z4133⟩,⟨Z807,(R u37 Z1913 37),Z3341,Z807⟩,⟨(R (R Z1037 u92 92) u116 116),Z2349,Z3917,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2644 u116 116),Z4020,(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z2791,Z4048⟩,⟨(R u76 Z544 76),(R u37 (R u1 Z1678 1) 37),(R u121 Z3144 121),Z4164⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2044 100),Z3618,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),Z2411,Z3964,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z2840,Z4072⟩,⟨Z651,(R u100 Z1796 100),(R (R Z3234 u59 59) u64 64),Z651⟩,⟨Z929,(R u121 Z2102 121),Z3820,Z929⟩,⟨Z1215,Z2434,Z3983,Z1215⟩⟩,⟨⟨Z284,Z1582,(R Z2908 u116 116),Z4099⟩,⟨Z769,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3306,Z769⟩,⟨Z983,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3885,Z983⟩,⟨(R u121 Z1265 121),(R u52 Z2554 52),Z4004,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1631 u28 28) u64 64),(R u121 Z2943 121),Z4139⟩,⟨Z813,(R u101 Z1936 101),Z3495,Z813⟩,⟨(R u21 Z1044 21),(R u106 Z2362 106),Z3943,(R u21 Z1044 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2652 52) 60),Z4026,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1513,Z2795,Z4055⟩,⟨(R u76 Z548 76),(R u101 (R u65 Z1704 65) 101),(R (R Z3181 u58 58) u64 64),(R u76 Z548 76)⟩,⟨Z883,(R u100 Z2049 100),Z3665,Z883⟩,⟨(R u85 Z1156 85),Z2415,Z3968,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1545,Z2850,Z4078⟩,⟨(R Z669 u69 69),(R u100 Z1800 100),Z3260,(R Z669 u69 69)⟩,⟨Z936,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3854,Z936⟩,⟨Z1221,Z2464,Z3987,Z1221⟩⟩,⟨⟨Z335,Z1586,(R u57 Z2924 57),Z4124⟩,⟨Z780,(R u101 Z1890 101),(R Z3316 u124 124),Z780⟩,⟨Z989,(R u101 Z2311 101),Z3898,Z989⟩,⟨(R u121 Z1277 121),(R (R Z2591 u116 116) u122 122),Z4010,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z1646,(R u121 Z3037 121),Z4144⟩,⟨Z818,(R u101 Z1985 101),Z3563,Z818⟩,⟨(R u85 Z1064 85),Z2369,Z3947,(R u85 Z1064 85)⟩,⟨Z1387,(R u60 (R u52 Z2665 52) 60),Z4032,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1529,Z2803,Z4061⟩,⟨(R u76 Z596 76),(R u100 Z1751 100),Z3204,(R u76 Z596 76)⟩,⟨Z906,(R u100 Z2055 100),Z3724,Z906⟩,⟨(R u85 Z1167 85),Z2420,Z3974,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1553,Z2859,Z4086⟩,⟨(R Z723 u74 74),Z1811,Z3292,(R Z723 u74 74)⟩,⟨Z968,Z2170,Z3874,Z968⟩,⟨Z1227,Z2477,Z3992,Z1227⟩⟩,⟨⟨Z401,Z1592,(R u121 Z2935 121),Z4128⟩,⟨Z791,(R u101 Z1896 101),Z3325,Z791⟩,⟨Z1018,Z2325,Z3908,Z1018⟩,⟨(R (R Z1336 u92 92) u122 122),(R u52 Z2601 52),Z4016,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z529,(R Z1653 u92 92),(R u121 Z3041 121),Z4150⟩,⟨(R u76 Z822 76),(R u101 Z1996 101),Z3572,(R u76 Z822 76)⟩,⟨(R u21 Z1077 21),Z2379,Z3953,(R u21 Z1077 21)⟩,⟨(R Z1391 u92 92),(R u101 (R u85 Z2736 85) 101),Z4036,(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1482 85),Z2764,Z4043⟩,⟨(R u76 Z541 76),Z1659,(R u121 Z3137 121),Z4159⟩,⟨(R u21 (R u1 Z842 1) 21),Z2031,Z3614,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),Z2401,Z3961,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1537,Z2837,Z4069⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R u106 Z1756 106),(R Z3210 u122 122),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,⟨Z924,(R u121 (R u106 Z2093 106) 121),Z3763,Z924⟩,⟨Z1199,Z2427,Z3980,Z1199⟩⟩,⟨⟨(R u76 Z184 76),Z1563,Z2899,Z4092⟩,⟨Z760,(R (R u100 Z1866 100) u108 108),Z3300,Z760⟩,⟨Z979,(R Z2220 u108 108),Z3881,Z979⟩,⟨(R u57 Z1239 57),(R Z2487 u108 108),Z4001,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1606,(R u121 Z2940 121),Z4134⟩,⟨(R u76 Z808 76),(R u101 Z1932 101),Z3412,(R u76 Z808 76)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u106 Z2356 106),Z3940,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1341,(R Z2645 u116 116),Z4021,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1501,Z2792,Z4049⟩,⟨(R u76 Z545 76),(R u101 (R u65 Z1692 65) 101),Z3158,Z4167⟩,⟨(R u85 (R u65 Z868 65) 85),Z2045,Z3619,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1130 21),Z2412,Z3965,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1541,Z2841,Z4074⟩,⟨Z657,(R u100 Z1797 100),(R (R Z3236 u59 59) u64 64),Z657⟩,⟨Z930,(R u121 Z2106 121),Z3823,Z930⟩,⟨Z1217,Z2435,Z3984,Z1217⟩⟩,⟨⟨(R Z297 u69 69),Z1583,Z2909,Z4100⟩,⟨Z772,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3310,Z772⟩,⟨Z984,(R u37 Z2278 37),Z3886,Z984⟩,⟨(R u121 Z1268 121),(R Z2566 u58 58),Z4006,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z1632 u28 28) u64 64),(R u121 Z2944 121),Z4140⟩,⟨(R u76 Z814 76),(R u101 Z1937 101),Z3500,(R u76 Z814 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2366 106),Z3944,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u60 (R u52 Z2656 52) 60),Z4027,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1516,Z2796,Z4056⟩,⟨Z554,Z1712,(R (R Z3184 u58 58) u64 64),Z554⟩,⟨Z898,Z2051,Z3668,Z898⟩,⟨(R u85 Z1157 85),Z2416,Z3971,(R u85 Z1157 85)⟩⟩,⟨⟨Z139,Z1546,Z2853,Z4083⟩,⟨Z671,(R u100 Z1801 100),Z3261,Z671⟩,⟨Z954,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3861,Z954⟩,⟨Z1223,Z2465,Z3988,Z1223⟩⟩,⟨⟨Z344,Z1587,(R u57 Z2925 57),Z4125⟩,⟨Z781,(R u101 Z1891 101),Z3317,Z781⟩,⟨Z990,(R u101 Z2313 101),Z3900,Z990⟩,⟨Z1288,(R Z2592 u122 122),Z4013,Z1288⟩⟩,⟨⟨Z512,Z1647,(R u121 Z3038 121),Z4146⟩,⟨Z819,(R u101 Z1986 101),Z3564,Z819⟩,⟨(R u85 Z1066 85),(R u106 Z2372 106),Z3948,(R u85 Z1066 85)⟩,⟨(R Z1388 u92 92),(R u37 (R u21 Z2710 21) 37),Z4033,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1530,Z2804,Z4063⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u106 (R u100 Z1752 100) 106),(R Z3205 u122 122),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z920,(R u100 Z2056 100),Z3726,Z920⟩,⟨(R u85 Z1168 85),Z2421,Z3975,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1557,(R u52 Z2865 52),Z4087⟩,⟨Z724,Z1817,Z3293,Z724⟩,⟨Z969,(R Z2196 u59 59),Z3875,Z969⟩,⟨Z1229,(R Z2482 u108 108),Z3997,Z1229⟩⟩,⟨⟨Z402,Z1597,(R u121 Z2936 121),Z4129⟩,⟨Z793,(R u101 Z1898 101),Z3333,Z793⟩,⟨Z1021,Z2329,Z3909,Z1021⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2641 u116 116),Z4017,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩,⟨⟨Z531,(R Z1654 u92 92),Z3105,Z4152⟩,⟨Z823,(R u101 Z1998 101),Z3574,Z823⟩,⟨(R u21 Z1080 21),Z2382,Z3954,(R u21 Z1080 21)⟩,⟨(R Z1392 u92 92),(R u101 (R u85 Z2742 85) 101),Z4037,(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1487 85),Z2776,Z4045⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),Z4161⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2042 100),Z3615,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),Z2402,Z3962,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1538,Z2838,Z4070⟩,⟨Z645,(R u106 Z1758 106),Z3211,Z645⟩,⟨Z925,(R u121 (R u106 Z2096 106) 121),Z3776,Z925⟩,⟨Z1202,Z2428,Z3981,Z1202⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1572,(R Z2906 u116 116),Z4095⟩,⟨Z767,(R (R u100 Z1867 100) u116 116),Z3304,Z767⟩,⟨Z980,(R Z2221 u108 108),Z3882,Z980⟩,⟨(R u57 Z1242 57),(R u121 Z2516 121),Z4002,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1628 u28 28) u64 64),(R u121 Z2941 121),Z4136⟩,⟨(R u76 Z809 76),(R u101 Z1933 101),Z3413,(R u76 Z809 76)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2358,Z3941,(R (R Z1040 u92 92) u116 116)⟩,⟨(R Z1362 u28 28),(R u60 (R u52 Z2649 52) 60),Z4024,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1511,Z2793,Z4050⟩,⟨(R u76 Z546 76),(R u101 (R u65 Z1698 65) 101),(R (R Z3179 u58 58) u64 64),(R u76 Z546 76)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2046,Z3620,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1133 21),Z2413,Z3966,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1543,Z2842,Z4075⟩,⟨(R Z666 u69 69),(R u100 Z1798 100),Z3258,(R Z666 u69 69)⟩,⟨Z932,(R u121 Z2109 121),Z3833,Z932⟩,⟨Z1218,(R u44 Z2442 44),Z3985,Z1218⟩⟩,⟨⟨(R Z298 u69 69),Z1584,(R Z2910 u116 116),Z4101⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R Z3312 u124 124),Z775⟩,⟨Z985,(R u101 Z2304 101),Z3896,Z985⟩,⟨(R u121 Z1271 121),(R (R Z2588 u116 116) u122 122),Z4008,(R u121 Z1271 121)⟩⟩,⟨⟨Z465,Z1634,(R (R u121 Z2945 121) u122 122),Z4141⟩,⟨(R u76 Z815 76),(R u101 Z1939 101),Z3505,(R u76 Z815 76)⟩,⟨(R u85 Z1060 85),(R u106 Z2367 106),Z3945,(R u85 Z1060 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u60 (R u52 Z2658 52) 60),Z4029,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1519,Z2797,Z4057⟩,⟨Z558,(R u106 (R u100 Z1749 100) 106),Z3199,Z558⟩,⟨Z901,Z2052,Z3719,Z901⟩,⟨(R u85 Z1159 85),Z2417,Z3972,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1550,Z2856,Z4084⟩,⟨Z713,Z1808,Z3262,Z713⟩,⟨Z959,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3868,Z959⟩,⟨Z1224,Z2470,Z3990,Z1224⟩⟩,⟨⟨Z346,Z1588,(R u57 Z2928 57),Z4126⟩,⟨Z785,(R u101 Z1894 101),Z3318,Z785⟩,⟨(R u52 Z993 52),(R u101 Z2317 101),Z3901,(R u52 Z993 52)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),Z4014,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z524,Z1648,(R u121 Z3039 121),Z4147⟩,⟨(R u76 Z820 76),(R u101 Z1987 101),Z3566,(R u76 Z820 76)⟩,⟨(R u85 Z1068 85),(R u106 Z2373 106),Z3951,(R u85 Z1068 85)⟩,⟨(R Z1389 u92 92),(R u37 (R u21 Z2716 21) 37),Z4034,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1532,Z2806,Z4064⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u106 (R u100 Z1753 100) 106),(R Z3206 u122 122),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,⟨Z921,Z2057,Z3727,Z921⟩,⟨(R u85 Z1170 85),Z2424,Z3976,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1558,(R u52 Z2866 52),Z4088⟩,⟨Z753,(R u100 Z1845 100),Z3294,Z753⟩,⟨Z970,(R Z2217 u108 108),Z3876,Z970⟩,⟨Z1230,(R Z2483 u108 108),Z3998,Z1230⟩⟩,⟨⟨Z403,Z1601,(R u121 Z2937 121),Z4131⟩,⟨Z797,(R u101 Z1901 101),Z3337,Z797⟩,⟨Z1027,Z2339,Z3910,Z1027⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2642 u116 116),Z4018,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩,⟨⟨Z532,(R Z1655 u92 92),(R u57 Z3106 57),Z4153⟩,⟨Z827,(R u101 Z1999 101),Z3575,Z827⟩,⟨(R u85 Z1103 85),Z2388,Z3957,(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R u101 (R u85 Z2745 85) 101),Z4040,(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
