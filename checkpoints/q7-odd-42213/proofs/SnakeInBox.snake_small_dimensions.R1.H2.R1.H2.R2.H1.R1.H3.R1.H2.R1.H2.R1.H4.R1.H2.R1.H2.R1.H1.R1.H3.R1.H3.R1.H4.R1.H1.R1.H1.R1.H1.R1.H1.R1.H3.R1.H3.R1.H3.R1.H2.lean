import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322021408760414342) (lf 127008023044231) (lf 2056371)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 123709085556937) (lf 141304224555201)) (node (lf 47830433718279) (lf 136902151184567) (lf 15101305037) (lf 3506497)) (node (lf 122056126677134) (lf 69823350956079) (lf 130857387475110) (lf 139647641436176))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 12175328519692063703106) (lf 17114833147)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 3691405331) (lf 14698602707) (lf 3449251)) (node (lf 14429642899) (lf 9150449853405433594008) (lf 69825364418639) (lf 3490139)) (node (lf 1335331) (lf 17114325175) (lf 13429720636300764741676) (lf 15771828248))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 15906513101) (lf 1153060609606910172)) (node (node (lf 12013723795) (lf 2031851) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 1540282755446259734) (lf 3326235)) (node (lf 101165338640532) (lf 68723570860085) (lf 17114587343) (lf 3342703)) (node (lf 99517413531813) (lf 581699) (lf 17114718439) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 15772155968) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 16040714439) (lf 1153061708313116862)) (node (lf 12147925139) (lf 1396149973036613654) (lf 14832853147) (lf 3424565)) (node (lf 121506572230805) (lf 106115557073053) (lf 1876069) (lf 3441023)) (node (lf 56628540153895) (lf 15369543813) (lf 17248919761) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 3288670217) (lf 1646665) (lf 137454121795762)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 12953460909) (lf 123709085556881) (lf 17248821441)) (node (lf 10256632912558071889926) (lf 106115288703145) (lf 123709890863261) (lf 3424585)) (node (lf 999903581216882830) (lf 106115691405495) (lf 6912811049) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 1925325) (lf 17114816699)) (node (node (lf 936828446616682632) (lf 138553498501216) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550856883) (lf 14161584277) (lf 3227913)) (node (lf 14429905047) (lf 4228341787) (lf 123710025162959) (lf 3408225)) (node (lf 811043) (lf 1441187619047702576) (lf 16980484301) (lf 10469269532))) (node (node (node (lf 13355901063) (lf 15772074038) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 15906611405) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 16913465468) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 122060220809414) (lf 3309861)) (node (lf 1269787) (lf 68723839311901) (lf 6510321745) (lf 3449251)) (node (lf 125906229469349) (lf 1630403) (lf 17114718383) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 16040714383) (lf 141304359002337)) (node (lf 99516071190661) (lf 105015642742935) (lf 14698569883) (lf 3408183)) (node (lf 121508719730829) (lf 139100905971885) (lf 125909249589412) (lf 10939924496)) (node (lf 100617059377319) (lf 56630687899719) (lf 140753462198480) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 114912455614601) (lf 2039992)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653521) (lf 14027399313) (lf 3195139)) (node (lf 118207768879251) (lf 136901614280873) (lf 16980353181) (lf 3260747)) (node (lf 4362313745) (lf 12953575607) (lf 909419) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 16644472884) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 1794243) (lf 1711436586065690716)) (node (node (lf 1543675923) (lf 16644866148) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 14094467220) (lf 3326229)) (node (lf 1677910037) (lf 16845873339) (lf 15101321423) (lf 3309923)) (node (lf 1859747) (lf 106115557171377) (lf 139104127590573) (lf 100066027552796))) (node (node (node (lf 40133852209159) (lf 12885450816) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 1695823) (lf 1720444884831944766)) (node (lf 29138736029701) (lf 828761849185206420) (lf 999917328870719638) (lf 3162411)) (node (lf 14698127515) (lf 106115557187741) (lf 123709958095056) (lf 3391869)) (node (lf 125906229436549) (lf 13758963909) (lf 131407143362735) (lf 12080930868))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 35737416572945) (lf 53331750395977) (lf 17249067233)) (node (lf 10537312389) (lf 855785096552431766) (lf 68725987057741) (lf 3359035)) (node (lf 990895282651873420) (lf 9298023808194401697964) (lf 7449927779) (lf 105562780467216)) (node (lf 127005875314855) (lf 127007486189767) (lf 140753461969072) (lf 15436374118)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (lf 828755251310133384) (lf 936859236700815496) (lf 8389615707)) (node (node (lf 11745239183) (lf 16644751446) (lf 11745239183) (lf 11745239183)) (lf 3691421747) (lf 5839151123) (lf 3293443)) (node (lf 100615582834823) (lf 136902151184537) (lf 53332690034775) (lf 3408215)) (node (lf 6509764625) (lf 17114341567) (lf 1958123) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 7315529805) (lf 141304224768221)) (node (node (lf 10403094675) (lf 16644882534) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 47834326425623) (lf 3408153)) (node (lf 101715094462601) (lf 16845856923) (lf 17114587355) (lf 3211631)) (node (lf 55528894308389) (lf 1153027620231151800) (lf 1957999) (lf 109961632350236))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 14966989007) (lf 141304358887615)) (node (lf 99516071190675) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 14698373275) (lf 139100906021021) (lf 140752589652176) (lf 3539325)) (node (lf 8412526040113556504708) (lf 13490495621) (lf 16040960209) (lf 12886237248))) (node (node (node (lf 110512261177481) (lf 2031811) (lf 110512261177481) (lf 110512261177481)) (lf 11879702697) (lf 114912858284177) (lf 141304224751841)) (node (lf 1237015) (lf 101717107974297) (lf 139103322218715) (lf 3326271)) (node (lf 12819062927) (lf 9298023808193998979228) (lf 131407143297191) (lf 123154966773776)) (node (lf 127005338427527) (lf 127007083520135) (lf 679987) (lf 16912449571))))) (node (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 1859795)) (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 14027432137) (lf 17249018081)) (node (lf 47832447000599) (lf 101717107875993) (lf 16980386013) (lf 3522881)) (node (lf 122058542629014) (lf 69823216705591) (lf 1071983720075411622) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 1695949) (lf 16980599003)) (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 14430134419) (lf 3514795)) (node (lf 118209782145171) (lf 9150418326558640242840) (lf 123710025195735) (lf 3178845)) (node (lf 303139) (lf 17114325167) (lf 16980484325) (lf 16644243480))) (node (node (node (lf 11208351879) (lf 125356540198966) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14832738501) (lf 1153060609606910140)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 101716973740181) (lf 12617996332616565440534) (lf 3293473)) (node (lf 828746454143238280) (lf 35738221977645) (lf 9371954918371161194702) (lf 3359091)) (node (lf 95119098552453) (lf 680003) (lf 16040911055) (lf 15771861020))) (node (node (node (lf 92919001325703) (lf 16644571200) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 13893165199) (lf 1148555359906676926)) (node (lf 86321931657349) (lf 101717107957927) (lf 14967070931) (lf 3506485)) (node (lf 103914386186381) (lf 139101174472877) (lf 130307497435301) (lf 3506559)) (node (lf 56628540203047) (lf 8412634141899923931268) (lf 17248919729) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 12101424440460528091144) (lf 2097401)) (node (node (lf 95118293049477) (lf 16644636744) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 14027432081) (lf 9482770506747171569856)) (node (lf 10256777027746147745798) (lf 106115288703129) (lf 139103322218653) (lf 3162443)) (node (lf 1946361873) (lf 12953575611) (lf 6778593321) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 1695939) (lf 16846119099)) (node (node (lf 936845489248256140) (lf 139653010145376) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 14832672917) (lf 3490067)) (node (lf 118209782145159) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3490145)) (node (lf 1351843) (lf 106115691421881) (lf 16980484269) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 16644489270) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14832738445) (lf 2089087)) (node (node (lf 29138736029715) (lf 17047683198) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 122060220809366) (lf 3211559)) (node (lf 1270064574820999186) (lf 68723570810925) (lf 1585320401457348688) (lf 3187075)) (node (lf 125905424130181) (lf 1728707) (lf 16040714415) (lf 11274616867))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 141304359002305)) (node (lf 10268876933) (lf 855785096552530086) (lf 9224371956933029675162) (lf 3424567)) (node (lf 846763051944411276) (lf 139100905971869) (lf 1062975421309026468) (lf 92368640737296)) (node (lf 96218610196615) (lf 47833655336967) (lf 140753462198448) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 114912455598217) (lf 17181909176)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 15101206673) (lf 3227907)) (node (lf 10268893319) (lf 136901614280857) (lf 139103053652125) (lf 3293515)) (node (lf 6509797393) (lf 140200686117047) (lf 876643) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 138550545711156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 1711436586065690684)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 120960373522580) (lf 3211543)) (node (lf 1261021641035644936) (lf 12819325083) (lf 17114603743) (lf 3342697)) (node (lf 1351717) (lf 141300197728441) (lf 130307497500845) (lf 105563585773596))) (node (node (node (lf 40133852209157) (lf 13087801408) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 7449731143) (lf 1720444884026638398)) (node (lf 29139004465157) (lf 846776247694688404) (lf 1794139) (lf 3195179)) (node (lf 120409073885339) (lf 139101174472891) (lf 140752589668572) (lf 3416479)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 140203773255855) (lf 12214255651))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (lf 11215841098488869093392) (lf 53331750363153) (lf 17249067201)) (node (lf 12147990677) (lf 855784546461073558) (lf 68725987057693) (lf 3391803)) (node (lf 990895282651824268) (lf 9298023808194401697948) (lf 61029808365607) (lf 13087408144)) (node (lf 127004935774343) (lf 113812943986823) (lf 140753327751344) (lf 1925283)))) (node (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (lf 828759099802173576) (lf 110514207752328) (lf 8389615675)) (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 1761491) (lf 3326211)) (node (lf 118207768879239) (lf 136901614182553) (lf 69825498701911) (lf 3424599)) (node (lf 6510092313) (lf 12819325111) (lf 1925347) (lf 125354526933016))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 7315628109) (lf 141304224653533)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 3490073)) (node (lf 101715094446217) (lf 9224227824150620029082) (lf 140202699579599) (lf 3244399)) (node (lf 55528894341157) (lf 1153027620231151792) (lf 69826438291535) (lf 117658213859356))) (node (node (node (lf 79791760605864921497911300) (lf 125357211287616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 16040730831) (lf 1153061709118554334)) (node (lf 10268876947) (lf 1396149973036711974) (lf 14967087323) (lf 3211569)) (node (lf 981886983818403986) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 1368103) (lf 125907571875973) (lf 16040960177) (lf 1597475))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783057) (lf 15101206735) (lf 141304224751809)) (node (lf 30238247673875) (lf 136901614297269) (lf 123709890977949) (lf 3350935)) (node (lf 14966546575) (lf 1564735) (lf 130857387704518) (lf 125353990062096)) (node (lf 127005875298439) (lf 127008023109831) (lf 1666398938913718322) (lf 16912769148))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 8486430125394151096454) (lf 1859763)) (node (node (lf 112709673787525) (lf 123158724870216) (lf 112709673787525) (lf 112709673787525)) (lf 11879686313) (lf 114912724066449) (lf 17249018049)) (node (lf 47832446984211) (lf 136901614297257) (lf 15101304989) (lf 3547567)) (node (lf 122058542629006) (lf 69823216672815) (lf 6913040457) (lf 10200834072))) (node (node (node (lf 11074084997) (lf 109963242962996) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 1679555) (lf 16980598971)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 14698569875) (lf 3547567)) (node (lf 12282159239) (lf 9150449853405433495704) (lf 140202833862875) (lf 3318163)) (node (lf 319523) (lf 9371810785588751548590) (lf 15906676941) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 15906480325) (lf 1153060609606779068)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 122609976631495) (lf 3178789)) (node (lf 101165338640520) (lf 35738221977629) (lf 1843297) (lf 3391859)) (node (lf 125905692598437) (lf 811075) (lf 16040911023) (lf 16644276252))) (node (node (node (lf 110511187370119) (lf 138551351017536) (lf 110511187370119) (lf 110511187370119)) (lf 12819226767) (lf 16040845519) (lf 141304359002361)) (node (lf 99516339658901) (lf 105015777091751) (lf 16846151899) (lf 3522869)) (node (lf 121506572230797) (lf 139101174472861) (lf 129757741859012) (lf 3539327)) (node (lf 56628540137479) (lf 1630279) (lf 15906513073) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 114912455614661) (lf 17181909176)) (node (node (lf 112710479093893) (lf 138551887888456) (lf 112710479093893) (lf 112710479093893)) (lf 106114751733905) (lf 15101206729) (lf 3162371)) (node (lf 10268893331) (lf 136902151184565) (lf 16980353229) (lf 3195211)) (node (lf 4362313753) (lf 140200686117051) (lf 197918938923048) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 1794255) (lf 9372081034554964132026)) (node (node (lf 936845489248256136) (lf 126459138850916) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 14765670596) (lf 3178773)) (node (lf 7896026202252887867526) (lf 12819341499) (lf 15101321431) (lf 3514795)) (node (lf 1368227) (lf 106115691389105) (lf 15906480301) (lf 92369446043676))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 15906480269) (lf 1720444884832075870)) (node (node (lf 29139004465171) (lf 139654889193596) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571364) (lf 118211594469526) (lf 3309863)) (node (lf 10537361555) (lf 68723570810909) (lf 141302345474257) (lf 3219847)) (node (lf 99517413499013) (lf 1859779) (lf 140203773452495) (lf 11275624488))) (node (node (node (lf 110510650499205) (lf 14362894422) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1712209) (lf 17249067257)) (node (lf 12147957909) (lf 855785096552530070) (lf 1810525) (lf 3506487)) (node (lf 990878240020267148) (lf 139100905906333) (lf 129757741613220) (lf 98965710602256)) (node (lf 127005338443943) (lf 56630687883271) (lf 130857723101360) (lf 15302156388)))) (node (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802173604) (lf 114362699792580) (lf 2056315)) (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 7084346957107568115856) (lf 1728595) (lf 3252619)) (node (lf 12282175639) (lf 106115288604825) (lf 9298167940976811278492) (lf 3342667)) (node (lf 6510092317) (lf 12953575599) (lf 1007723) (lf 109961363914776))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 1679437) (lf 1711436586065559612)) (node (node (lf 82814444134824463330082835) (lf 139653278580836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125476) (lf 14765555860) (lf 3277079)) (node (lf 84122774184073) (lf 16845889723) (lf 140202699612375) (lf 3178861)) (node (lf 29140078370853) (lf 869299194305118384) (lf 139104127393965) (lf 10469531676))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 7449862223) (lf 141304358985951)) (node (lf 10182728842672787832836) (lf 846777897163456660) (lf 6376104027) (lf 3244331)) (node (lf 12550627475) (lf 103916399665309) (lf 1153045214564942032) (lf 3441021)) (node (lf 8412490009117514285188) (lf 112713432342661) (lf 9372022478413690945710) (lf 12215148598))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 123709085573321) (lf 141304358772929)) (node (lf 12147925125) (lf 106115288719541) (lf 12839366271999406604316) (lf 3522875)) (node (lf 12819062935) (lf 9298023808194401632412) (lf 61029808136231) (lf 109960827043856)) (node (lf 100617059360903) (lf 127008023060679) (lf 1007699) (lf 2031651)))) (node (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 114362699792520) (lf 8523833435)) (node (node (lf 11745222791) (lf 139652339056726) (lf 11745222791) (lf 11745222791)) (lf 3557187603) (lf 1794259) (lf 3350935)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 69825498701903) (lf 3490135)) (node (lf 6510092305) (lf 17114325179) (lf 2056427) (lf 126454038577176))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 14027432133) (lf 141304224522429)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 1387141674136010772) (lf 1540282755446358038) (lf 3522841)) (node (lf 828746454143238280) (lf 1548349) (lf 14967038159) (lf 3285391)) (node (lf 55528894275589) (lf 1153027620231119024) (lf 69826438291503) (lf 123155772080156))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 14027448463) (lf 1153061709118554302)) (node (lf 99516339626131) (lf 1396149973036711958) (lf 14832853203) (lf 3375413)) (node (lf 1286173) (lf 106115557138589) (lf 15504023779) (lf 3383707)) (node (lf 30239724216359) (lf 15369609413) (lf 17248936145) (lf 1335363))) (node (node (node (lf 6198790635083801870468) (lf 16913031292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953460911) (lf 123709085573265) (lf 17249050849)) (node (lf 47830433718291) (lf 106115288719529) (lf 16980353243) (lf 3375425)) (node (lf 14966513807) (lf 69823350956091) (lf 130857387704486) (lf 16644177936)) (node (lf 6715398561535624495238) (lf 118211393151111) (lf 2056419) (lf 17046683683))))) (node (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 8486466157489704943750) (lf 1728691)) (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 15101206733) (lf 141303956119745)) (node (lf 47832446984199) (lf 136901614297241) (lf 139103322218701) (lf 3375433)) (node (lf 122058542596238) (lf 11732417495893935570990) (lf 6913040425) (lf 10939990040))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 1794253) (lf 17114816731)) (node (node (lf 792713258540826760) (lf 16644833376) (lf 792713258540826760) (lf 792713258540826760)) (lf 12148170899) (lf 14832787653) (lf 3383707)) (node (lf 14429642887) (lf 9150449853405299277976) (lf 15101321435) (lf 3375457)) (node (lf 417827) (lf 1581121) (lf 15906676909) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 12214689846) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 13758931085) (lf 1139548160517701820)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 122609976533143) (lf 3227941)) (node (lf 101165338624136) (lf 68723839311925) (lf 6510338141) (lf 3252619)) (node (lf 99517145063557) (lf 1614019) (lf 17114718415) (lf 138548935098396))) (node (node (node (lf 110512261111943) (lf 139650862661696) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 14966972559) (lf 17249067261)) (node (lf 10537345173) (lf 101717107859607) (lf 14967070875) (lf 3359031)) (node (lf 121508719730843) (lf 103915996946589) (lf 129757741858980) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 17248690353) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 110514274869385) (lf 17181909176)) (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 12953460905) (lf 123709085524113) (lf 3187075)) (node (lf 100615582834835) (lf 101716973658265) (lf 14832738461) (lf 3244363)) (node (lf 6509797401) (lf 106115691372719) (lf 893035) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 1925327) (lf 2072701)) (node (node (lf 936845489248239752) (lf 15772450916) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 14765670548) (lf 3277077)) (node (lf 1253401) (lf 12685107355) (lf 140202833862863) (lf 3539297)) (node (lf 1466531) (lf 141300197744825) (lf 139104127590605) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (lf 29139004497941) (lf 846777897163571348) (lf 122060220711062) (lf 3326247)) (node (lf 12550643867) (lf 106115557187765) (lf 1153045214564942032) (lf 3375485)) (node (lf 125906229502117) (lf 1613893) (lf 140203773452463) (lf 12080021539))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 53331750412361) (lf 141304358969537)) (node (lf 99516339626117) (lf 828762948696850582) (lf 68725987057755) (lf 3522871)) (node (lf 990895282651873428) (lf 7084401006900703232156) (lf 1892455) (lf 100065222246416)) (node (lf 100616656707719) (lf 118211393167559) (lf 1153052362329948336) (lf 15435874339)))) (node (node (node (node (lf 1089541) (lf 16644374568) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 936859236700815496) (lf 8523849851)) (node (node (lf 96216999387271) (lf 15772336214) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 6107619411) (lf 3260675)) (node (lf 14429659287) (lf 136902151184553) (lf 1826911) (lf 3359063)) (node (lf 4362280977) (lf 140200686117039) (lf 1941739) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 6241787981) (lf 1711436585126035516)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125460) (lf 1761367) (lf 3375385)) (node (lf 101715094462613) (lf 12550824091) (lf 14967070935) (lf 3309933)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 9298226494919463764140) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 14027448519) (lf 141304358985919)) (node (lf 86321931657363) (lf 1499191) (lf 6376087579) (lf 3309867)) (node (lf 14698111123) (lf 139100906021045) (lf 140752589668560) (lf 3506557)) (node (lf 8412526037914533249156) (lf 15369576645) (lf 17248936173) (lf 12885426211))) (node (node (node (lf 110511187435657) (lf 2031683) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 14027448521) (lf 17249050873)) (node (lf 6641530511650192507012) (lf 101717107974313) (lf 15101305051) (lf 3211583)) (node (lf 14966546583) (lf 9298010295745849426076) (lf 127008828350631) (lf 117657408552976)) (node (lf 127005875364007) (lf 118210990497927) (lf 1007667) (lf 2031779)))) (node (node (node (node (lf 4630683653) (lf 105565196386356) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 114362699776136) (lf 8523833403)) (node (node (lf 13892706439) (lf 125359358771296) (lf 13892706439) (lf 13892706439)) (lf 3959873587) (lf 1728659) (lf 3416479)) (node (lf 12282159251) (lf 9150449853405433594024) (lf 69825364451415) (lf 3539287)) (node (lf 1297071878934036496) (lf 12819292335) (lf 1941613) (lf 10201423896))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 14832771277) (lf 139104127525053)) (node (node (lf 10403111059) (lf 2031723) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 1540278906820018198) (lf 3195163)) (node (lf 84122707067016) (lf 35738222026805) (lf 17114587351) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 1153027620096901296) (lf 13503516619794991923246) (lf 125354795368476))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 14966972615) (lf 1153061709118423230)) (node (lf 10537312403) (lf 1396146124410372118) (lf 16846135515) (lf 3391797)) (node (lf 6241361941) (lf 139101174472885) (lf 8634112179769926238370) (lf 3408255)) (node (lf 30239321546759) (lf 13758931077) (lf 17248936113) (lf 1597603))) (node (node (node (lf 7379454317793297612932) (lf 17046683715) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702673) (lf 14027448465) (lf 17249050817)) (node (lf 30238247673863) (lf 106115288719513) (lf 14832853149) (lf 3408193)) (node (lf 104463940632718) (lf 69823350956087) (lf 127008761233574) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 2056403) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x52467c3e90975 0xb52468c05d00d2 0x73607781cd06ce 0x1942469c2a305d9) (w 0xe5c11948d58c2e 0x17d4328438d871a 0x194038801491af 0x236e223809091b3)) (q (w 0x1b9a46ec75d0e2d 0x1d4c3a848df8eba 0xb6a394c72911c3 0x6fc111838503ba) (w 0x1a3c34a86c50daa 0x1b16000868d0d26 0x15f2471c2690145 0x17fc32d48e58c0a))) (q (q (w 0x168c01783e291cf 0x188c32084ad095e 0x237435b48e9893a 0x19442fb82dc91d7) (w 0x1a8435187610dda 0x205a476c71b0e3a 0x174031877d04e2 0x14c4293843291df)) (q (w 0x23ce2fc84bc91e3 0x12bc01780df0029 0x17fc25748f5895a 0x190247cc64111ef) (w 0x45c26548fb8c42 0x23fe3ae875a91fb 0x3740b549018e9e 0x44c00a4903829a)))) (q (q (q (w 0xfbc2674905821a 0xf6425849078a52 0xada485c0f51213 0xc6c402490d819e) (w 0xe54119490f90c6 0x19ac32249118716 0x3b425749138c42 0x245e3a986fe922b)) (q (w 0x219248cc319121d 0x219a48dc66f0cca 0x246e48d88cd0cf6 0x1c3248ec3170c25) (w 0xc5440b491f8e9a 0x153a487c90f1232 0x1d743934919891a 0x1d0c2fd49218eb6))) (q (q (w 0xc4c40b47438d4e 0xe8c119430f861e 0x2496332860a9247 0x218a493c7490dc1) (w 0x246c46488cb0cd6 0x24a646f86dc9237 0x1b72495c3a105d9 0x1cb4395492d8d4e)) (q (w 0x24be48b86de8e57 0x1e8a498c3f50999 0x243c3c4878f062e 0x24d629684ca9267) (w 0x12b22fac5f50c99 0xc6c418493787a2 0x190a187c30f1002 0xfdc26749398c42))))) (q (q (q (q (w 0x24f61bf86509277 0x1afa49fc75d0df9 0x1acc08446bf8e9a 0x1ace07687ae8213) (w 0x12d2140c2810465 0x12342ac494187a2 0xace14c82b29287 0x19224a2c0ed1061)) (q (w 0x1c9438949478b46 0x252611184210dae 0xb3a4a5c0bb0029 0x253e070894d854e) (w 0x524a8c0e10029 0xdec176495387ee 0x255e1cc83bc92ab 0x1b66111869d0db1))) (q (q (w 0x12ea4acc49b095d 0x1894119495b91ae 0x23f629f88fc92bb 0x12ba359c0e70d65) (w 0x143c219495f8a22 0x10f420e496189fe 0x8ec11949638836 0x259e3a986de92cb)) (q (w 0x21e63fb88790029 0x144e28985a90c91 0x12d24b4c3f70999 0x25ae1e8850f01be) (w 0x254a49fc93f0eb5 0x6b410c49538792 0x168c2f4496d8356 0x25c630382ee92df)))) (q (q (q (w 0x155a36bc6d70445 0x110c21949738a66 0x235c25e497589b6 0x46c088801492ef) (w 0x25ee147821a92f3 0xc340fe822d055d 0x1d524bec1ad062e 0x18d415b8927924e)) (q (w 0x25fe06784f3069a 0x18d24b0c96111e9 0x260e15e8981924e 0x18d24a8c0f512a1) (w 0x94169498589e6 0x143421f8375083e 0x10cc00a83d1096a 0x261e303849d093e))) (q (q (w 0xa9c4c4c4df0c11 0xf641e880150866 0x25444c384b1095e 0xf4407884b4930f) (w 0x127c21980150a1e 0x25024c5c961093a 0x1274219898d8a1e 0x107c21f84b4931f)) (q (w 0x127c21988d907a2 0x16dc2f648d9893a 0x103421984fd1323 0x12c425783d107ae) (w 0x52206c3c911b2 0x103446cc0eb01b6 0x1dc09f440d8792 0x2b409c81869327)))))) (q (q (q (q (q (w 0x14524cac19d0eee 0x12bc4b083df09be 0xabc30489978962 0x126c265497992f2) (w 0x4dc08889789333 0x12c44ba84ae92f3 0x18b246cc8d912eb 0x8bc11684e50caa)) (q (w 0x267648086329337 0x1822468c14d11a1 0x8bc4cd89750586 0x268646f874e933f) (w 0x185c1bf863505b2 0x3d44cb86630f4e 0x13cc07c8121002a 0x267c3c184cb0692))) (q (q (w 0xc743d2849b12c2 0x8bc16b83a70a8a 0x126c46c84ca85b3 0x18d44d082da932f) (w 0x1e9a4cfc61706fe 0xbec3c649a18cda 0xc4c40e49a38f16 0x25e24d1c9a3060e)) (q (w 0x21240fe8997045a 0x269624d81ad060e 0x1e844b081950f05 0x151424d89a5134f) (w 0x268c1588205035a 0xabc31c8608934b 0x265c09b8111095e 0x8b411786398936)))) (q (q (q (w 0xdfc16d49a983fa 0x38c06b80149357 0x25d64ba84ca935b 0x24cc24d81ad134d) (w 0x245c3a849a78c22 0x26be0718146922f 0x117c4d8c4e70a85 0x10324d9c18702fe)) (q (w 0x15e402581ad07e2 0x26d61eb8568881b 0x26de0d981b90f36 0x1e924dcc62b0c11) (w 0x13b428682bd1302 0x26ee25884ad0192 0xf444dec483083d 0x2584079898e937f))) (q (q (w 0x7f4112822d130e 0x13cc4c082b4930f 0x185c3d3498f869a 0x26dc18e898f0cde) (w 0x1e2c14c82d7040a 0x1e2410789be9383 0x6543c749c39382 0x1e944e3c67b138b)) (q (w 0x185c4d049c39386 0x1e944db898f1393 0x198c3d349cb8cee 0x12ec28b89cd8a36) (w 0x18d43a786a70e2e 0x1e9427989cb0bee 0x1e3c3c483450cee 0x1e34180830505ca))))) (q (q (q (q (w 0x182c308878b1386 0xc4417d8986939f 0x261e30881ad061a 0x17e44dd85ff139d) (w 0xd141e889cb0bee 0x1e244db83010f1e 0x182c4e1878d060a 0x26de1f2878b0c22)) (q (w 0x1b8425d85f9056d 0x1d5435386a10e2e 0x32428d86350e9e 0x12bc3d3834d09e6) (w 0x188c26f86270f4a 0x24ca4ddc49d0c2a 0x13f43d289c1032a 0x12743058611095e))) (q (q (w 0x2ec4be89c49383 0x1824171878d1382 0x26dc219849d1376 0x262c3c189870f16) (w 0xfd41f887970c22 0x12c0d683e50792 0x26de3d085770af2 0x12b4257802f1295)) (q (w 0x151430489c70a2a 0x27324a5c15d035a 0x1c5c16d84bb06f6 0x272431a46e78dce) (w 0x13cc37386a70e9e 0x1b9e30589c70f4a 0x1b9a4ddc3011389 0x12544dd878d0532)))) (q (q (q (w 0x76c1f283c91296 0x1b9e30586110096 0xd343c7867b0f49 0x19dc305494b868a) (w 0x1e3417281889377 0x2e437082b70532 0x1d5400a86a1016e 0x12bc31a802f0192)) (q (w 0x1e9428a84f3095a 0x1b9c2ff86151376 0x100c216846308be 0x6b42a283c9096e) (w 0x252c0ae86110096 0x2dc00a40b98c16 0x12b425784cb005e 0x1b8624d84df09ca))) (q (q (w 0x25f406080bb12e9 0x1824373c2e3063a 0x269c21982050dc2 0x2e43cb83fb0936) (w 0x15e402581ad0792 0x18444db87a10aee 0x126c37340b98f16 0x7f44e3899a8dcf)) (q (w 0x19dc4d24755835a 0x1d5416b83010f1e 0x814211860b0c22 0x19bc116862c8eab) (w 0xc740fe89c70cdf 0x18243aa84cb05ce 0x269c24d82050dce 0x2e421184270806))))))) (q (q (q (q (q (q (w 0x15dc02581ad0792 0x184430589b70f42 0xc7433781fc8173 0x267c4d0466f835a) (w 0x19bc1028933068e 0x1e840ed878d0532 0x6223aac78b0f4a 0xb94336862d0672)) (q (w 0x13b4288875505ce 0x23d4216846308be 0x6b41e485ff12c2 0x182c30887a10096) (w 0x1ce23aac0b90f06 0x23d62df8421123e 0x193427884ef0702 0x1d3c3b0863511aa))) (q (q (w 0x1c5c38d86a70d42 0x1e9c28d86170976 0x100c228845f0cc6 0x182424a849b0f2e) (w 0xd1c18e82e505c6 0x12c1f283c9074e 0x1e2c3d287910f3e 0x100c24d896085c7)) (q (w 0xb9602581ad0792 0x1844353c6850639 0xb8a48fc2050c16 0x247c180878f0cee) (w 0x15dc2bc856f040a 0x26dc3aa860b0c22 0x1d8438e895a85c7 0x1bac37686a10d46)))) (q (q (q (w 0x1a861bf851b05b6 0x7c43c682991342 0x1e5c17189330f12 0x2e43c182e507f6) (w 0x1e840ed83e50f16 0x2e63058611136e 0x1c6a171c66d0c15 0x1c6e3b086a38e92)) (q (w 0x17dc2fc893d0976 0x18b2350c51b0d42 0xb6414b86090dc2 0x1e5c1fd849b0cee) (w 0x97c17187a70d42 0x268c3c781fd045a 0xac4186831105f6 0xf24308860b0172))) (q (q (w 0x12c0ed81ad07ca 0x2e63d085770af2 0x196a16cc7490e11 0x1d2437547098c42) (w 0x194416d86eb8ec2 0x1d5631686088e93 0xd5e1ab83690465 0x247e34f87510c69)) (q (w 0xad2394c7290c69 0x146c25d494b8532 0x16be2d7856492b7 0x8ca4bac29905b5) (w 0xe921acc35906da 0xe960c381810666 0x31a34dc69d0d35 0x904119469d854e))))) (q (q (q (q (w 0x234c16882cf0736 0xaa4304497d8546 0x1c76396871c9343 0x1b420f49a58dda) (w 0x253606e894c934f 0x25d24dbc2a90465 0x185c31a49c186fe 0x27161c483b89387)) (q (w 0xeea4e3c74f0c69 0x16b421949c9867a 0xf242f885eb08ae 0x17c411f85e88b5b) (w 0x27362f485b71397 0x273e12d820d03f9 0xb7a4e8c6290465 0xa6426089d3934a))) (q (q (w 0x275e28d89d58206 0x1af24ecc5451365 0xd8448846bd8d4a 0x24edc3bf077a) (w 0x16da349c6950d26 0x1a562f585f10882 0x26e24eec14f0305 0x26dc17649b98942)) (q (w 0xb324dbc1ad03ee 0x1a9437749df8546 0x27860f682328ddf 0x1b924f1c14f02e1) (w 0x73c4ef46a58d4a 0x1b5636a82228dcb 0x8ca387c70f0841 0xd5411949e5869e)))) (q (q (q (w 0x21843d989e786ce 0x27ae33688c693d3 0x233633686771199 0x14e44f6c15109d5) (w 0x1d4c35c49ef8c4e 0x90416749f18dbe 0x31606282ae93e7 0x234a4fac2fb13bd)) (q (w 0x16c42b349f785f6 0x66c0c787b293f3 0x27f62fb865093f7 0x1a36347868d0001) (w 0x12fa347c14d0305 0x16744e849ff93a6 0x2806154833a93a3 0x273a501c6210cb9))) (q (q (w 0xa6416f49cf835a 0x32427684ae940b 0x207c4eb8856940f 0xfc44c349d7906e) (w 0x261e2bb804b0792 0x7f4504c2fb0c21 0x283618886109417 0x1982507c19b1009)) (q (w 0x26ec2bc862d0cda 0xf24201845f085a 0xf842b44a118096 0x285600a89911427) (w 0xb1c5088609093e 0x6b42bb8579057e 0x97c11682251376 0x100c22b842304b6)))))) (q (q (q (q (q (w 0x12c11789870792 0x28461538a14857f 0x115c211895105a2 0x264250ac3c90806) (w 0x285e00a899183a2 0x115c2118609093e 0x285416283c90806 0x8bc12d8987057e)) (q (w 0x15e42bb89bb044a 0x12fa162c1ad0096 0x19b43164a158bf2 0x26ec15f860d058a) (w 0xf24201842d045a 0xafe025822f130e 0x2584308830d06e9 0xf2415f83fb0936))) (q (q (w 0x8944dd804b035a 0x27ea15fc22f045a 0x126c4b08611061a 0x6b402580b907f6) (w 0x285a162c22f0792 0x285e16782d5054e 0x17b2508c2c11421 0x127c2588a198ac6)) (q (w 0xb4c4c8801503aa 0x15dc2bc8a171422 0x26ec50681ad12a2 0x108c15f825b044a) (w 0xf24162840308ae 0x282c025822f130e 0xafe02581ad141a 0x1a1443089610f65)))) (q (q (q (w 0xb1602581ad0792 0xb144bf868510c9 0x1b8433742c58532 0x20dc18b86e70c12) (w 0x6b41e482c51092 0xb160cd849b0096 0x1b9c4b0831713f5 0x185430b8609118a)) (q (w 0xfec24d8611058a 0x15dc02581ad0792 0xb1615f89bb0172 0x6b41e4898b0805) (w 0x5340b7466f8096 0x1a140cd89d68dc3 0x2e40ed83e5058a 0x21c05542c5857e))) (q (q (w 0x25862fb86348dcf 0x1a7c36f8751056e 0x19bc1fa82e48d3f 0x19be0cd80b885cb) (w 0xb14337866d10cd 0x22c0b942c58d0a 0x1d4618086108dbf 0xa2c0554987858a)) (q (w 0x8cc00a808b1317 0x27640c0839b029a 0x218402581ad0792 0x22e0cc877113f6) (w 0x53c040898b0465 0xba408f8185002a 0x118c22b845f0116 0x6644fd877105ca))))) (q (q (q (q (w 0x2e402581ad0792 0x261c43082c503ee 0xb944fd408b8cda 0x261c430808b07f6) (w 0xf8425a408b8172 0x195427285428173 0xaac30442c588be 0x53406342e5893e)) (q (w 0x207a32ac0df05d3 0xafc337808b0d0a 0xafe1ce86628117 0x207c350866d1069) (w 0x22e045860a8cdf 0x18e24c3c19b103d 0x20d4350882707f6 0x7f440f8665045a))) (q (q (w 0xc6c18c8833105e 0x182c18389a30626 0xf940d681db0c22 0x4bc2bb804b0792) (w 0x1a405446398116 0x275e18386109323 0xc6c4d449d98116 0x6b41fd86110c16)) (q (w 0x22c2bb804b0792 0x18e64ec86390562 0x22c4d4c31b0c21 0x96c33b85f09417) (w 0x15e40d68a0b03fa 0x18e4201845713b2 0x5ba31cc04b0792 0x8bc2064a0b82a2)))) (q (q (q (w 0xc6c4e781fd044a 0x12c0d686390c22 0x184231cc9d90116 0x234409f4a118632) (w 0x6743bf811702fe 0x12c1e481ad135a 0x76c1f286a11136 0x98412f81950f8e)) (q (w 0x2194308831b03fa 0x213402581ad1422 0x276431c808b119a 0x97c0c346398c16) (w 0x184418d81fd04c2 0x265a468c04b035a 0x138c46c49ad835a 0xf240d689ad0a86))) (q (q (w 0x236622f85450096 0x8bc4d6c9a903f9 0x6b44ec88d111b2 0x265a468c08b0096) (w 0x1d5246cc3c907f6 0x13b43184755855e 0x1d741f0874f096a 0x146c2608717120a)) (q (w 0x185c1e483e5035a 0x265442b471781f2 0x17b42cf85b70e2e 0xf24201842308ae) (w 0x4dc02589cf0c5e 0xfec24d8978826f 0x98412f840d026e 0x273c0fe8225045a)))))))) (q (q (q (q (q (q (q (w 0x1844183831b0632 0x15dc02583c9035a 0x18bc04585450af2 0x4de46882b10c72) (w 0xcde19c83370c11 0xabc18d822d03f9 0x45408686090c22 0x117c162854309c6)) (q (w 0xb1602581ad098e 0x4dc11781151359 0x12c0d688d1058a 0xac404585450aee) (w 0xb16238854a826f 0x22744d980f913fd 0x266c304433987ca 0x5fc0c380c5098a))) (q (q (w 0x100a062c22d022e 0x12542068755085a 0x3144d98339021a 0x12c1e481ad03b6) (w 0x231c15885450aee 0x8b4112884f0532 0x273c0fe825f04c2 0x12c0d683070636)) (q (w 0x4dc31c862f0116 0x2044c840c58c22 0xcbe1978370826f 0xafa19cc16d047a) (w 0x98405142bf8c52 0x31633680c4881b 0x2362262c3130c21 0x6b4262882f022e)))) (q (q (q (w 0x131e062808b0096 0xc4c18c866f104d 0x4bc1f281db1346 0x22e26380c50116) (w 0x1842062c35b13c9 0x8a41bc408b8116 0x22c305437386e6 0xde649482b68117)) (q (w 0x1542263c2fb0c19 0x11142b345778a5a 0x22c34188aa8c73 0x1c420f466f8c16) (w 0x1d5624d84b08e2f 0x19be305866d0cdd 0xe6c08f81550311 0xc1c08a82ec91a3))) (q (q (w 0x17c422085ea91b3 0x25e604c80ac920b 0x5ca4cac55d0afd 0x128c2664997810e) (w 0x126c26649ad8246 0xd441b0823293b3 0x25461e4895093cb 0xb424ffc55d0af9)) (q (w 0x285e0748147004a 0xef2261c5f90985 0xe3c4f24a1b84fa 0x271250ec3bd077e) (w 0xa2413e823313ca 0x3b416849c5943a 0x12062408558943b 0x24b43ad4a1f8a0e))))) (q (q (q (q (w 0x208c41788f08eb7 0xefc144891091e3 0x14b42ab492d8772 0x11ec29485569443) (w 0x26be03889ae9447 0x28960a280230281 0x12d2513c0270961 0x1a0c3094a29804e)) (q (w 0xefc14389109457 0x2641354a2d8772 0xe3c1448232945f 0x28c61dc83bf0712) (w 0x1922519c1f705d5 0x53c0b74a358a06 0x28e62d18642946f 0x15fa4b2c25d12c9))) (q (q (w 0x3b42584a3b8082 0x28fe2fe865c947b 0x28f2520c60505a1 0x1a6c0004a438936) (w 0x291629184ce8d37 0x2b2523c099030d 0x7441684a49812a 0x234c12f82ee9497)) (q (w 0xfe420e48d38546 0x27ce4f982d0949b 0x2ba381c7050e05 0xa40b94a4f8926) (w 0x25f6469897c94a3 0x29a529c9d10cb9 0xef252ac03f0086 0x6bc50e4a579222)))) (q (q (q (w 0x140c2574a598356 0x16941e9856494b7 0xd8c1a9823294bb 0x894116837694bf) (w 0x29862ae857a86ef 0x5024cec99d11a9 0x185c3274a63822a 0x197c2e489d094cb)) (q (w 0x4544954a678cc2 0x248c533492b8546 0xefa491c5c1057e 0x15aa533c35b0512) (w 0x752534c6410bfa 0x238a535c0290486 0xac46d48e388d2 0x10e021840c91b7))) (q (q (w 0x802206c1ab14d5 0x6bc1574201835a 0x18b62ce862c855f 0x101a2eac5990ba9) (w 0xf2420244078792 0x157e1e6855e880b 0xf8a201c3c90805 0x6b40fe43e3878e)) (q (w 0x80e0d6820283fb 0x16da0ffc1ad03fd 0x6ac0ea45b78b2e 0x74e0d581d283ab) (w 0x7620ebc1ab03ad 0xbe449541d98356 0x25960d589649257 0x79a2d0c58f0b41)))))) (q (q (q (q (q (w 0x16442df41e7834a 0x156e2c9855a8b7f 0x27a20dfc1a3037d 0xc1430849e98fb2) (w 0x16b611585ac94d7 0x1b12474c43111d1 0x1a6400046c58346 0x1a4634880008d33)) (q (w 0x2d2000c6970001 0x1b4411140b58d56 0x88e36982228d2f 0xcaa355c6f10655) (w 0x1bd419546d18de6 0x1b4e38584208657 0x1082378c70d0841 0x1c4c21046f38e22))) (q (q (w 0x108638a84208deb 0x156a26cc72109b1 0x1d142fd455b8e62 0x1aae3ae86aa8bf7) (w 0x17ea368c7530da1 0x1cb435d45fb8ea6 0x2d639680b48d77 0xcaa26cc72d09b1)) (q (w 0x1d2c34b432b8e0a 0x1b4e3a586d28d2f 0x88a348c74d0d21 0x1d3437842238e9a) (w 0x1aa63a386a88de3 0x2363c7470d8d 0x1cf437940018e7a 0x1b0e39286c28de7)))) (q (q (q (w 0x1bd234cc7250d31 0x1bec37c46f58e4a 0x1b0637d86c08df3 0x1ac2367c6fb0d9d) (w 0x10ac00a46b18df6 0xf2e1e580148857 0x521e3c3c70029 0xf2400a46fb8fb6)) (q (w 0xf361e680148793 0x52212c4250029 0x201c00a44318862 0x1c2e43980148e0b) (w 0x52386c8690029 0x21f400a471190a6 0x1c5644080148e27 0x52390c86d0029))) (q (q (w 0x21d400a47259076 0x1cc63c980148e5b 0x5239ec8710029 0x1dcc00a47459046) (w 0x563db80148e8f 0x10ca009c0130865 0x24219474b8fbe 0x3e00784328013)) (q (w 0x157a219c7f30e95 0x68437d455f8362 0xf360d883cc8343 0x1c120d4c1a90ab5) (w 0x1fb4385455b8f9a 0x1c163f1870c8df7 0x1c4a385c7d90e21 0x1ffc38a470d8ff6))))) (q (q (q (q (w 0x1c4e3f387208e23 0x1cb238ac7d50e49 0x1e1c39847218fe2 0x1cb63f5873c8e4b) (w 0x1d1a398c7d10e89 0x1eac00a473d8ed2 0x1d164db82f0802b 0xf2a3a3c42711d1)) (q (w 0x171c3a5c00f0012 0x1d2a3a6c49f11ce 0x165c2d4874d0a5e 0x12bc47c849f093a) (w 0xf5c20f474b8a06 0x7523a9c48d0e9b 0x1d7616889f3004a 0x24007801310f1))) (q (q (w 0x43c43c47699182 0x1bbc16e47738232 0x121c2f447938eca 0x14bc00747ab8b4a) (w 0xfac34947b78a4a 0x1f6e25e84c10932 0xa8c3efc1c705a1 0xd1c1a487ae8fe7)) (q (w 0x208e23d854e900f 0x127c1e3483b8a5e 0x21a625a891510a7 0x21b608c810f0ab5) (w 0x21c608c810f0e61 0xef2439c5110c91 0xe3c1de4875872e 0x191411f895c90fb)))) (q (q (q (w 0x188432f423f8c92 0xa1c13d82329103 0x3ee07d8692850f 0x31a059c0b30295) (w 0xa9c473c4a30242 0x1df2474c0dd029a 0x25763fb88c1050e 0x1da24dbc2a105b9)) (q (w 0x18943224a6d8a6a 0x29c611d81d494df 0x1912539c0f3095d 0x143449b4a758892) (w 0x29e607a84ae94ef 0x29ee29e85370ed1 0x2400780130e15 0x29fe0ef82de94fb))) (q (q (w 0x231c004800f0e21 0x20403680ae9503 0x29260308a489507 0x29a542c3990775) (w 0x2a2604a8a87810e 0x24ea07dc0ff01f5 0x18cc461493b824e 0xf8a2cac58f0b2a)) (q (w 0x5cc25984470056 0x49c4b44a8b81e6 0x2a3629e84ce92d3 0x21e2547c61b0c69) (w 0x1da2548ca831492 0x49c43c4a9389fe 0x94c3274a958242 0x19cc542425184a2))))))) (q (q (q (q (q (q (w 0x2a661fa84c8952f 0x2a6e15182f5059d 0x2662517c39f145d 0xfd42bf4a9d8252) (w 0x2a862e085f0953f 0x12ca551c5c10cc1 0x126c5394aa58936 0x2aa601883c6954f)) (q (w 0x24009800f0df5 0x2ab624d89309557 0x29f2554c1ab1551 0x1cec2df4a7d90c2) (w 0x12c422185148e77 0xda42d58938955f 0x6040b280aa9563 0x254007853d08fe))) (q (q (w 0x11fc0554ab3824e 0xfec2354ab58136 0x14f404d847f0b86 0x2ae600983c8956f) (w 0x2aee37a87370b41 0x15f255ec7410b7d 0x7dc2be4abf8b82 0x199c5584ac18b8a)) (q (w 0x2400787129587 0x1332562c8970026 0x222a563c3f70256 0x2b2e4588ac98b16) (w 0x133a566c6250c8d 0x2a2a567ca9514f6 0x294a568c35d0a1e 0x19cc144827d071a)))) (q (q (q (w 0xd740798a9a94a7 0x2b4e28687689537 0xeea56ac5871171 0x17044824ad78526) (w 0x2b6633985c114a6 0x107254cc49b1531 0x120c3b44adb87ea 0x2b445494add88ee)) (q (w 0x2a4e1ae849b1516 0x11fc21580810155 0x2b4427f8ab30136 0x1fdc24d8a8b1526) (w 0xa4c474835d1182 0x2a462488a909527 0x1df447482931526 0x66c0cc87c510c6))) (q (q (w 0xf8a549c899031e 0x2ace25784b10886 0x2a2568c00501c2 0x190a56fc09b08fe) (w 0x162c4214ae18c4a 0x2b960078aa895c7 0x110c573c00907c5 0x223a574c4af0962)) (q (w 0x17f42be4aeb8b16 0x2bb633685c10cb6 0x2bbe32d85fd0af5 0x19b457685c10116) (w 0x231c0098a8095db 0x14dc29e8a7c9503 0x24e6332893895e3 0x8ca331c4610cc5))))) (q (q (q (q (w 0xb32144c28904fa 0xe32166c1af0356 0xc343084ab19562 0x26c22b80a895e7) (w 0x29f42648081004e 0x110c27f8af107c6 0x126c07984b112b2 0x6640cd89fb0ee2)) (q (w 0x2ae257aca9315e6 0x5aa55cc3ef07ee 0x2aa57bc2d3081a 0x237c16e4af984fe) (w 0x126c4854afb8dfa 0xf561ea841e95fb 0x2bfe1f7853d0991 0x1072580c2a505a5))) (q (q (w 0x1b420e4b0380c2 0x98c0fe4b058922 0x8ca131c57f0af6 0xa2c01889e91602) (w 0x2a4057841f0132 0x124403680ef0102 0x1c43087710f66 0x184248841c9603)) (q (w 0x216c2c3885c960f 0x157e2cd855e9613 0x2c2e20e80270829 0x24e2586c0e10961) (w 0x137c316493994ea 0x2c3e25183ca94eb 0x1c2a588c6170c99 0x23a43b88b05160e)))) (q (q (q (w 0xfdc58083c8960b 0x27ec47487d9160a 0x2bcc0cc819b031e 0x273257aca9315ea) (w 0x2240b94b018b8e 0x2c4e2e4865c960b 0x23ee2d4850d11f5 0x2c5613f80990155)) (q (w 0x2c5e2e483a30cb9 0xb3a519c39f1465 0x29a58cc0f313ce 0x181c1694b1b812a) (w 0x66c42b4b1d881a 0xc343064af595ea 0x1a145498af5163f 0xf8a549ca9315ea))) (q (q (w 0x7cc10b4af5888a 0x2c8e1f2840a9643 0x1a6407d81e505bd 0x2aa592c6d70daa) (w 0x1322593c0ad0042 0x19bc2be4b298a6a 0x2cb6325857b1657 0x18b2597c3470c65)) (q (w 0x75232bc657066a 0x1a143094b3187ae 0x2b401080929667 0x3ac0a340218156) (w 0x28a59ac0710127 0x28e0c1818104ca 0x101a59bc0db0281 0x44c2ad4b3988be)))))) (q (q (q (q (q (w 0x140c25a4b3b821a 0x2cfe2d18640967b 0xd4c52f828910f9 0x181c51e487d9462) (w 0x285e50b80271463 0x1012529c5c114a5 0x45c49a4b418082 0x28ee01f8a3a9687)) (q (w 0x247e30b891f0ebd 0x2d16279834d11aa 0x21f2335c66b1405 0x1a40a3487d8cfe) (w 0x2d2604c817e968f 0x21b25a5c67b0c1d 0x19dc307486d80d2 0x4744b884cc969b))) (q (q (w 0x2d3e336861292e3 0x10125a8c0650795 0x2d4e26684cb08be 0x43408980690ab5) (w 0x2d5e089814496ab 0x46c0a24b5980ba 0x50401e814696b7 0x2cc61ec8b3096bb)) (q (w 0x159a4abc67312ad 0x15f25afc5a7039e 0x159a5b0c57b0116 0x1a409e4b638aba) (w 0x15742b24b6581c6 0x47c092855a96cf 0x2cc659884b496d3 0x13025b5c1fb1329)))) (q (q (q (w 0xa1c4ed4b6d87d2 0x1444489435186a2 0x15745b04b6f86ca 0x3f4080869a96e3) (w 0x3f638784210fb6 0x12b25b9c3f50829 0xd445164b758936 0x28b61eb84ac86a3)) (q (w 0x2762372c3670dc9 0x8f40534b778256 0x5de0bb816c96f3 0x12fa5bdc48d0aad) (w 0x15743044b7d8206 0x12b401784ae96ff 0xb3c1538aa8805f 0xdfc4764b8185aa))) (q (q (w 0x17243304b838a36 0x3c41ec84b4970b 0x2e262498554970f 0x15ea5c5c069027d) (w 0x170432d4b8d87e2 0x23f624d88fc971f 0x271a5c5c0e31715 0xf0c14c83470e86)) (q (w 0x14bc3304743878a 0x19c44b949c78b8e 0x2e4612281d292e7 0x19825c9c3d70961) (w 0x15043304b958a66 0x144432346618b8e 0x2e5e2ae89b48c8f 0x13325ccc3d70ad9))))) (q (q (q (q (w 0x22025cdc4cb08be 0x110c2584b9d8cca 0x2abc2574443895e 0x2e7e1fa8962955f) (w 0x182a5d0c6171279 0x140425a4ba38d06 0x2e9e24d84c8974b 0x2ea626480490995)) (q (w 0xff609383fd099d 0x182a5d5c49b1751 0x12840074bad8d0a 0x258c26684cf08b2) (w 0x2ebe01f8047083a 0x159a5d8c12709a1 0x11c2664bb38b46 0x2ede2d981d2976b))) (q (q (w 0x21445dcc51b1741 0x1c6c336868510fe 0x19dc43f887b12b6 0x2eee1e183c10cda) (w 0x29da5dec299056d 0x39c4af4bbf8936 0xed25e1c49b1783 0x11dc20f4bc59222)) (q (w 0x13a427084ae978f 0x2f261fc841a89d3 0x265249dc52d1275 0x15525e5c40103e6) (w 0xd740b74bcd8a0a 0x2f462998554979f 0x12ba295c52b0a9d 0x168c570454f893e)))) (q (q (q (w 0x2f4e24f8b9295c3 0x15425eac55d0ad1 0x185c3a14bd78a62 0x12b42ff86408e87) (w 0x21da5ecc43d0882 0xdfc16e4bdb9746 0x40c5efc29917bb 0x1d0e3a1887e97c3)) (q (w 0x182a43fc4a11751 0x10fc5ec4be38cf2 0x183e189860e97b3 0x24c25f2c3470569) (w 0x2ebc2bf4be78946 0x21425d7c3f504c6 0x1d0e342866d0e86 0x1ed45f4c0e712b1))) (q (q (w 0x20843a184ed09e6 0x2f6c4378839098a 0x21aa3a1c67710f6 0x21bc41c87431776) (w 0x1a823a1c60b17b6 0x22405746a183c2 0x1842410c48b0f6b 0x66c4284839863a)) (q (w 0x2f6c437860b0d0a 0x17c23a1c7430f22 0x116c2f5486b88ee 0x1d0c43b487b8be6) (w 0x11dc1eb84148e87 0x172c2f54bbb87de 0x2fae1f8841c97b7 0x25625f6c4050991))))))))) (q (q (q (q (q (q (q (q (w 0xf5c5ba4bef81da 0x2fce25084ca97e3 0x15925fac11d1331 0x2e442b24bf78c06) (w 0x2fe63018b918ad2 0x251a5e9c0db17a5 0x199c3204bfb8cfa 0x1d0a5fec6210b46)) (q (w 0x12b25ffc87713ae 0x1044b84c018a06 0x90c0e94c03807e 0x301e0aa833a980b) (w 0x19c4211847b1601 0x302647982de9603 0x133c2658401161d 0x267c2a38748961f))) (q (q (w 0xa02605c37f0c2e 0x9e42f5428184ea 0x303632483590b8a 0x303e21d84d50841) (w 0x30461c183851291 0x904609c03103a5 0xc143094c158aca 0x8cc1ac8acc982f)) (q (w 0x3c0098724959b 0x56a60cc7a10012 0x23cc16e415b8666 0x306e46e88df0206) (w 0x92460ec32d0465 0xaba60fc6450c82 0x2ca2161c0bb0586 0x44c09f4b298942)))) (q (q (q (w 0x56e0ad81809843 0x261630b834d1309 0x24da611c34b0c69 0x29fc0df4c258a02) (w 0x1b5434c86c7020e 0x8b41b846c78dae 0x146c4bb4a7f844a 0x69c5f24c2786fe)) (q (w 0x3d43ef4be58346 0x27fa3efc2f70546 0x124c05649ff83ee 0x17d62fa84bc9853) (w 0x184a615c5a316c5 0x181c1684c2d8cf2 0x30c608182de985f 0x280a619c49b1725))) (q (q (w 0x66c3f44c358b82 0xc343eb8c379746 0x193a61cc3130f0a 0x30f61bf8c3b8dd6) (w 0x193261ccc390c21 0xb7a61fc6170a36 0x170434a4c418dde 0x30e43fa4c438ce6)) (q (w 0x311623084029873 0x3e40a04c478afa 0x312e18c87f49893 0x313661c8be50f9d) (w 0x1fd2627c3010fe9 0xc5c5994c51975a 0x313462887d69667 0x171c4354c4d92ce))))) (q (q (q (q (w 0x1f5c61b87f48b8f 0x30c43e9486b989e 0x1ba40d381a510d6 0xb8c3fa486b989a) (w 0x1f3c3eb89c10ffa 0x313437487d31872 0x21ac3c28c4b034a 0x30c418387f49863)) (q (w 0x1fd2435c86b0f0a 0x2cb2435c86b0c22 0x17fc2594c318b82 0x21ac4dd87f8986f) (w 0x312e03d813e90d7 0x1fd2626c4590ab1 0x16243f7486b90d6 0x2ddc56384010fc2))) (q (q (w 0x256401780df0342 0x1d643d489c309da 0x302c352898f0fa6 0x1ff41a38be50c2e) (w 0x1a0c33687f90fd2 0x68c0d381a50cee 0x1f3c43587e50936 0x1e120d0c60b1872)) (q (w 0x2e8c18d87e90336 0x6860d087cb0c22 0x6860d08bad0fad 0x17ca0d1c11117cd) (w 0x1fd20d2c5a9090e 0x2ffc3c841a18342 0x6a61e281a8834f 0x1fca3c2c6671869)))) (q (q (q (w 0x19c441d479185ee 0x1f2e2c78c0e8f53 0x24e23a3c4fd0e8d 0x10bc58047cf8c42) (w 0x1d2e338874a885f 0x2ac23e9c0ed10d1 0x127c56847d78ce6 0x1f3e33287ce8fc3)) (q (w 0x1df2214c42915b1 0x2b923f2c81700f2 0x6f415c47e98026 0x1fce33487088fdf) (w 0x30223fac6711711 0x2df23fcc8df11ba 0x40c09947fd91d6 0x21a64578aaa9077))) (q (q (w 0xda62d583690c91 0x12ba435c3e9097d 0x3a45a348eb92a2 0xa641a38c0a81d3) (w 0x2aae62685529273 0x2ac624385090aa9 0x2b461c882fd05e1 0xdfc14c8afb0751)) (q (w 0x9941238c1c95b3 0x60c0c0816d02de 0xb6c01b810a84cb 0x104267410b85ba) (w 0x147c32642db807a 0x11f40044ae58c3a 0x180c25944898912 0x1a360d0868c95f7)))))) (q (q (q (q (q (w 0x1a42000c1a10001 0x68434d46918342 0x1a4e0d086928d37 0x1b5a34cc1a10d31) (w 0x68436c46d78342 0x1b560d086d48db3 0x88a34bc1a10d2d 0x6843ed42238342)) (q (w 0x25260d089488fb7 0x2c9207dc1a101f5 0x68407e4b018342 0x2c960d08c1081fb) (w 0x305a0d0c1a10d8d 0x38c43c46c78cee 0xf6420d4b4781ae 0x1a6436681e696fb))) (q (q (w 0x224c0dc880a8d9b 0x91411d85ec97cb 0x6fc34c86c897cf 0x24007872c837f) (w 0x1e72364c8a50026 0x30ec4ba4bff8b0e 0x78e0f185bd070a 0x8522dec1b90571)) (q (w 0x5ca604c21b004a 0x2782607c24b0492 0x1c8c27a49e1835a 0x740df44f58da6) (w 0x4220dfc2b5056e 0x8b41b741098d22 0xbdc4ef436f844a 0xf6407584b48da7)))) (q (q (q (w 0xa6408182dc8e47 0x3046020840293bf 0x2d741678b811461 0x12c2bd4a3181da) (w 0x30d65548c1d8afa 0x30e62cd85991839 0xbba5d8c4011761 0x2dc0a34c3b823a)) (q (w 0x2c7c6094c4d828a 0x8ac34285650ace 0x22bc460859b0b2e 0x2fb624d8bec963f) (w 0x161c40a4c4f9756 0x273a58fc28f163e 0x229434386130602 0x16642be8c3916c2))) (q (q (w 0x2c7e58f88b70b36 0x130261cc1030ff1 0x191c3e14c518206 0x2c7c46047c3918a) (w 0x314e5b086c8963f 0x304e2b38c130ac9 0x31562cd85970456 0xca62bc4990bf5)) (q (w 0x15aa019c08107c2 0x41425e456b87c2 0x316e02381fc98b3 0x229434184930bd1) (w 0x166c2cb859916c2 0x317e282855098bb 0x8ac14a8c5d1181 0x1302115cb1f045e))))) (q (q (q (q (w 0xf22117c51b1706 0x317609f80e301ae 0x318615182f91439 0x16644528b611181) (w 0xd143e14c638b36 0xcf42cb859d068e 0x15f41068a2a8b3b 0x8ac2cd85991182)) (q (w 0xb8c460420d98c6 0x23fc46b88ce8457 0x24bc1d447c391ba 0x24be0cd88a4919f) (w 0x40c44b849b126a 0x20bc2ce8ad901f2 0x2c7c430884904da 0x225e34188a48b3b))) (q (q (w 0x231c5358a0d0b39 0x1e82115c8c10456 0x8ae460822b1352 0x16763058683125d) (w 0x22ba452c0770839 0x205410688b70b0e 0xc4c2ce87a0841b 0x21841068c550c22)) (q (w 0x836460822b163e 0x4fa115c11d05e1 0x2ed22cec4cd1682 0xc1c30648af8096) (w 0x165c10685ea918f 0x165e342820d8b32 0x27aa497c6770419 0x205441781e11272)))) (q (q (q (w 0xc1c18d83131092 0x16645b088b70c22 0x165c430820d0b36 0x83444b892f118a) (w 0x166e46e886a8b33 0x1e842cb819b10c1 0x83610688970b32 0x14522cbc51b0a95)) (q (w 0x166625684b101ce 0x1e4a3d0c0e70281 0x2e843c9c8ed11e6 0xad240ac37f0206) (w 0x6e415a482f9252 0x218649f83a89093 0xada435c0450809 0x146c6284897867a))) (q (q (w 0x14742dd864c916f 0x15de28285768b77 0x195234bc6970e69 0x195624f82ab023e) (w 0x1cd636a81df0d25 0x231630d83410c65 0x1b52476c0490805 0x1b2a02dc05b0d52)) (q (w 0x1b5a354c1e70446 0x2e21bec38106fa 0x174610492981e2 0x24d6276816e925f) (w 0x35249fc1070d25 0xad2346c68d0d5a 0x1a941d48975040e 0x1ad2356c7030dde))))))) (q (q (q (q (q (q (w 0x602000c10b0002 0x834460410b808a 0x1ad629987f4841b 0xbb23fac48d0829) (w 0x15fa460c2ff0726 0x187421049eb83f6 0x2c7e1c883b88c3b 0x6e414c81b50d89)) (q (w 0x13604a804c8d8b 0x6a25dac5c114c1 0x6a61f383e90dea 0x15b2628c2ff0281) (w 0xd941dd4c558b46 0x31962fb863098c7 0x250a33ac67517a1 0xa46024bd18a16))) (q (q (w 0x2d608280b4980b 0x2afa633c5c10cb9 0x17f42b24c698aba 0x1fce2e787f298d7) (w 0x74a4dbc105136d 0x8341c645b18b62 0x8ce1068232871b 0x1d12488c20d1221)) (q (w 0x8344be4745841a 0x276e10689da92fb 0xd6234ac20d0d29 0x8344f34359841a) (w 0x31610680c493cf 0x27324f2c20d13c9 0x83449649cd841a 0x248e1068922925b)))) (q (q (q (w 0x295a4b2c20d12c9 0x83452f4a57841a 0xd5e106835694bf 0x8fa004c20d0011) (w 0x834143423f841a 0x3e106800e850f 0x1eda009c20d0025 0x83457447b7841a)) (q (w 0x2b9e1068ae695d3 0xa2258cc20d1631 0x8343eb4289841a 0x294e1068a528faf) (w 0x271243ec20d10f9 0x83455c49c5841a 0xd4610683509573 0x2eba60fc20d183d))) (q (q (w 0x8341404baf841a 0x30361068c0c8503 0x1222566c20d1599 0x8341324489841a) (w 0x2f161068bc484cb 0x310a3f4c20d0fd1 0x8344f04c43841a 0x69c0588108841b)) (q (w 0x278600487308213 0x1c52636c12505e1 0x28ba637c0090026 0x28be0fb827f0b8a) (w 0x1c82638c0130e19 0x31ce0048013001e 0x2786009800f13c1 0x71463ac5a70acd))))) (q (q (q (q (w 0x24009855a98ef 0x31ee1d18b8498f3 0x61a63ec3a30465 0x56e089809f02b6) (w 0xad263fc3470c6d 0x3c6384c818bee 0x8dc1d44c718012 0x18d20dfc2b5037e)) (q (w 0x6ac16842379902 0x2640534c81835e 0x9e414282329907 0x21c0a78232990b) (w 0x321e1ac817302de 0x8ca369c1c90da5 0x52644c39f0736 0x322e0048013001e))) (q (q (w 0x1c92132c14d04c9 0x32363c180dd01de 0x6ee1a181bb0569 0x31ba1a1c00f18f1) (w 0xe241194c6f801e 0x95612a81e698f3 0x992647c60505d5 0xe3c63c4265821a)) (q (w 0x47c092872c871f 0x996008826498f3 0xad2648c5d90b01 0x19f44114c938472) (w 0x271634489c49047 0x325664489dd0465 0x31aa128c2510751 0x1752635cb3f0b46)))) (q (q (q (w 0xa241dd4c9788ee 0x49408f88789933 0x311e623857e9937 0x21e20e2c1c513f1) (w 0x15f24fcc10d0226 0x13ec3b44c9d8b8a 0x32862988768993f 0x1da2651c5311045)) (q (w 0x6643be4ca58a72 0x32a601f8878994f 0x2cfa544c05f1511 0x9740c34cab8cfa) (w 0x32be0868714995b 0x39607289e705a9 0x2a22658c6e905b9 0xc0ec4a898506))) (q (q (w 0x42e024810a9967 0x22e265ac2570c9d 0x142464f4cb78b02 0x16941e9856c993f) (w 0x149429787689973 0x32962a08ca49977 0x27941b085c90d29 0x8cc1068c9c997b)) (q (w 0x9461c08250841b 0x101a1c0c0510265 0x32fe20d841f08ae 0x1df2660c5b90b01) (w 0x53443c4cc3832e 0x1c0c35281be998b 0x32be0898cae837f 0x331e089810d0e21)))))) (q (q (q (q (q (w 0x16820bac17502dd 0xe744ee46978d2e 0x332623d876893bb 0x24064e189011771) (w 0x5b2665c4870ab1 0x27941df4ccd82a2 0x33061f28cc0999f 0x1da2668c09b0159)) (q (w 0x100c2c14cd388b6 0x173c1d18a028b07 0x9d613a823e8747 0x18141548c9d0465) (w 0x2722501cc8905e6 0x6ac5d949c986f6 0x1b160db86c499ab 0x8fa4e9c9d30979))) (q (q (w 0x1142014cd784ba 0x119423483a499b3 0x119444044698ba2 0x98a2e8c6210cba) (w 0x16e45b04c45988a 0x33762e1858099b7 0xe3266fc6c50571 0x27c40994ce18b56)) (q (w 0x338e2e185f093e3 0x15a2672c09d0465 0x17aa2d8c5650b62 0x294c2e0878519c2) (w 0x339e2c588b099c3 0x15a2674c06510f1 0x15fa675c3db03a2 0x11dc2f94047808e)))) (q (q (q (w 0x188c14483d30fd2 0x2b842fe85670aca 0x19aa676c5a31472 0x1ec4b6466b8b9e) (w 0xfc42c0496d8fc6 0xd8c1c6866a99df 0x244464c466b94be 0x9d613a83ba99e3)) (q (w 0x3372570cae10511 0xf4c2d74cdd87e2 0x338e23b8ce28b5f 0x33ce2e085c31501) (w 0x192467ac5ab0465 0x19142fe86251582 0x33e61ce823299ef 0x100a4bcc27f12f1))) (q (q (w 0x328c2c08a03024a 0x1da2501c35903ee 0x5bc0b98151011e 0x33a60388ce899f7) (w 0x17a25c6c5c31719 0x8ec2b34cfd8b96 0x76c6604cff9826 0x31f61ce8c7c9a03)) (q (w 0x280a681c3e90d41 0x280e1ac836d0b8a 0x1d12682c5871179 0x4540a24d079912) (w 0x298a685c3071a13 0x17f46094d0d860e 0xe8c1ac4d0f8c82 0x173c4ff43a38c8a))))) (q (q (q (q (w 0x34460da82b48b9f 0xa641bf88cf056d 0x345602e88789a27 0x28404e82690b05) (w 0x160e08a8cae84d3 0x2f420d2c67d0349 0x6c466a4bd18cfa 0x2d615080b4995f)) (q (w 0x25f2150c67319c1 0xf140d4497d9902 0x56e005815a8353 0x9a21e2c5cd08d1) (w 0x19cc65e426984c2 0xb3c30384ae88d3 0x32061b580f30a22 0x6a205ac4990169))) (q (q (w 0x10b40ad41a98b26 0x99606b826482b7 0x307a234c36508d1 0x20ea2c9c8810fe6) (w 0x189467a47f380b2 0xd6441dc6450c92 0x22060408c9a86b3 0xd62650c5271941)) (q (w 0x11844764cbd98f6 0x3356032841c91db 0x291e6448a471929 0x21f2670c1510305) (w 0x66c3c1487d85fe 0x17345964cf5832a 0x11f42aa4d178aba 0x32b665683a49a33)))) (q (q (q (w 0x1da268dcca10aa9 0x11d45eb447d88fa 0x157460a8b6288eb 0x168c2858c0c97af) (w 0x8ca285c67d195e 0x1ffa537c35714de 0x2afe0d681b1157e 0x3c00980090799)) (q (w 0x34764dd88a6982b 0x19f468fc5031285 0x1fda68ec19b1a3a 0x26ec3d14d219376) (w 0x205a68ecd1d1a47 0x182c4184acb9596 0x280e5018cf69a4b 0x1ef42888a2f06b1))) (q (q (w 0x280c3e24a2f8ef2 0x634517860b0a06 0x28be25b8a03832e 0x19dc67bc67d114d) (w 0x28be68e819b145e 0x1f343f6858b0fc5 0x1e523f1cd1d145e 0x1f8c3c4879b0b16)) (q (w 0xc745a647e39a3a 0xe9c3f1884b145f 0xba624f82e88fc7 0x2d3631086650745) (w 0x91431d802d1661 0x26d430585650b62 0xb459e4b3187ae 0x15741eb89b50b62)))))))) (q (q (q (q (q (q (q (w 0x168c5eb8bfa8b63 0x66c453850317af 0x1f8e69187e31376 0x2fee06f849f12bd) (w 0xfe409280610099 0x162c42d4d1d83f6 0x19ae33589129a47 0x318a489c5c50be1)) (q (w 0x1df43e283910526 0x318e3d18199031e 0x284c693c02d0969 0x19fc6314d2987c2) (w 0x26ec42587e310c6 0x34ae3408d1e98c7 0x205c5eb88b11592 0x32842a94d2d8a06))) (q (q (w 0x218c4538681143e 0xeec13d823e943f 0x218c69688a6847f 0x1f8e3f189bb18c6) (w 0x318e0d781ad05dd 0x3c40b94d079a0e 0x26c0c34d2d8102 0x2b2698c5311a5f)) (q (w 0x26c0c38d3388b2 0xee466b83be9a6b 0x302412281d8877f 0x66c43141d9842a) (w 0x1b1e3f186c719af 0x8ca569c4fd15a5 0x29ac453425d84ba 0x212a363c7e30d8e)))) (q (q (q (w 0x305a363c6c71376 0x29dc3b446798cf2 0x280a53bc5ff0c46 0x1fdc2a284b71286) (w 0x19e633c88630a06 0x19e2501c4030b01 0x2f8c42546798cfa 0x19e63f186c70cf2)) (q (w 0x3022363c67b182d 0xbac64d82a90502 0x7c417e839115a2 0x2d2a140c6c70fee) (w 0xa0442586c7862e 0x284a140c7e30cf2 0x244a33cc55d0396 0x19f41ac82910926))) (q (q (w 0x2b4621e83e29227 0x164a5a5c3d118dd 0x164e31086690a66 0x1e8a334c29b056d) (w 0x1f8c140878d14d6 0x1f8e24c86cc8503 0x1fe4604cd010be9 0x37c3704c17916e)) (q (w 0x1fdc28189128dc3 0x2f8c3be87c517c6 0x2f8c4314913831a 0x4cc02b89131a6f) (w 0x34da489c2810206 0x244c35b88df17be 0x85a489c2810206 0x1cb469cc1f30522))))) (q (q (q (q (w 0xcf40d98d2d0dc2 0x259c28882b70572 0x63437487790f7a 0x13c14c8bdf0336) (w 0x1c2a69dc1030266 0x6cc69686e11a72 0x144415b82b9067a 0x12f41c287e29a73)) (q (w 0x1d0c46e8c1b0ff2 0x34e23f1c10305ae 0x146c4fd87e30dba 0x15bc69d88590ee2) (w 0x4cc0278299040a 0x14402980570206 0x17d269ec1030266 0x216428d88b71982))) (q (q (w 0x23fc16f8bdf03b6 0x34f435b88df11ba 0xa0414c81031226 0x1fdc2c988ca9227) (w 0x33062818be30b27 0x1fac45585111699 0x6340cd87bd114e 0xdec3c288ca969b)) (q (w 0x33045a64d3d93be 0x1f3a69fc913169b 0x174429c86c9112e 0x66c4558665173a) (w 0xe8e28883a28ba3 0x219c31087d913f6 0x330469f891b10b2 0x3282332c62f1226)))) (q (q (q (w 0x1f3e2a8841f07a2 0x140c445877d091e 0x13c3328d3b17c6 0xa0408181970266) (w 0x2f7c69e4665969a 0x40c33286b711be 0xdec66085d10502 0x259c46f89df17be)) (q (w 0x40c33286b90d6e 0x305a2e8c2810532 0x146c08188dd11fe 0x66469c87708ccb) (w 0x1b74099804f13f6 0x182c48d86650d6e 0x17444318d3710b2 0xa0414c81030c5e))) (q (q (w 0x16d423e80ae8ba3 0x191448886230496 0x1fdc340823f146a 0x52405a423f8a06) (w 0x244404c86cd030a 0x237c3f182df0a2e 0x225c12686dd0dc6 0xa3411f836314be)) (q (w 0x1d0c2b787f70efa 0x13c14c820505ae 0x14c02b81030266 0x2474081813300a2) (w 0x225c13a40b58d02 0x259c46f89df06f6 0xa6405a86b90d6e 0x1a0448e85030fee)))))) (q (q (q (q (q (w 0x2d450f888a816b 0x1514340891d0a06 0x19fc13a40b5874e 0x1b8443c8a891222) (w 0x1df41b285111a5a 0x1fdc0c781990f8a 0x229a05ac0b5114e 0x1f14281823f831e)) (q (w 0x2d44658b6f0cd6 0xa042e886c70fee 0x207c0cd8828816b 0x2d441886c717c6) (w 0x16c42de88b0816b 0x259c35d87f31116 0x205c14c86e90dda 0x140c5ef859284eb))) (q (q (w 0x229a23ec10304ea 0x218c23e85938336 0xa0416b831d0c22 0xd4c144447d816a) (w 0xdec1df83bd0b63 0x140c340827513be 0x126466f42758fee 0x1d0c28d8383097a)) (q (w 0xa6416f81df05ae 0x1f1433f835083bf 0x229c0cc818f0efa 0xb5c3fb832304ea) (w 0x9d623e8281016a 0x9d41a8c67b0c15 0xb5c517427588fa 0xa0405a82751062)))) (q (q (q (w 0x1e8c13a883106a2 0xe601c84c0816b 0x2d433b860b0169 0x7b41ac87b0816b) (w 0x160213ac1ad03e2 0x17942ec82171822 0x100a140c5551046 0x324441182811966)) (q (w 0x180c25742818aaa 0xd4628883591582 0xefe42087eb0f7a 0x31ba23ec5ff14b5) (w 0xa04293843306a2 0x16a4322836d1946 0x12dc281847d0c82 0x9d43e2850b1a3e))) (q (q (w 0x2d406780c90a06 0x2d406780c9077e 0x17144728a3284eb 0x212c3fb835903ee) (w 0xc9c05a80cf0f8a 0x4c1e342818a06 0xf841ee8433001e 0x4c1e584b286a3)) (q (w 0x10cc007800915ce 0x9d414088a6877f 0x76613c81d884eb 0x12ea13accd704e9) (w 0x1cea140c3c10786 0x13042fa87db08a6 0x335c67b82748783 0x19142ff895e84eb))))) (q (q (q (q (w 0xf0e3e283650a22 0x9d405a80cf0192 0x235a13ac2750cfe 0xf042fa84bd04b2) (w 0x9d613a88308783 0x1444311849d13d9 0x30340f681d888fb 0x76633e850b06b2)) (q (w 0x346a25dc103184d 0x191428986231992 0x22c40dc82b5067a 0x19f40ec881717ae) (w 0x1c743b284bb114e 0x1ba437686ef12ce 0x1f14431851117be 0x40c14c80cf0fee))) (q (q (w 0xb5c05a83211062 0x6d40d041d984ea 0x19fc1e141a18372 0x76405a80c9019e) (w 0x1fe401c87e283b3 0x20c201cc8dd0206 0x10cc1e441d983b2 0xf641e8849f093a)) (q (w 0x107c25783f107f2 0x6b41e54275883a 0x180c24f857f1476 0x12bc25a8027081e) (w 0x1bac4bb427584ea 0x146c1bf8bdf1706 0x237447f83c08643 0x7664dd81d88783)))) (q (q (q (w 0x6821e1c49d06a1 0x68616b87430532 0x1f1433386210745 0x33c0ec87f71196) (w 0x278205ac9bb016a 0x307c29c85410a1a 0x199c3c28b8f162e 0x76441a86210fa2)) (q (w 0x9c05441d9816a 0x12ee1f183a38056 0x147c285c4970979 0x16d60d3868c8a27) (w 0x2e5c3cd40198032 0x31622e8c1b30372 0x7643d145e58932 0x42424c84bc83b3))) (q (q (w 0x7744ba41098b6a 0x26ec0ec4499870a 0x2644233855083b3 0xac1f08489077e) (w 0x12bc24e84b507be 0x190604a80a88913 0x300222dc45b0af5 0x4c21983cb078e)) (q (w 0x1d1c243800f0012 0x140c4a185591556 0x1b6455e466b8cfa 0xe3e1c787448cf7) (w 0x192431285ab19e1 0x19ac453468d8c8a 0x233c42446c79376 0x1cee14c88488dc7))))))) (q (q (q (q (q (q (w 0x2e4a3a2c1f90b01 0x1e162d183d717ee 0x1f8e18c8313103d 0x13f4411c49d0959) (w 0x233e2c4888a912f 0x1a3246bc5871161 0x26c40c3468d8a22 0x239604c8d3502fe)) (q (w 0x15e3be80571115 0x17ba489c49d0c11 0x1e6a48dc5ab047a 0xaba4a1c7890b0e) (w 0x257e30484b30176 0x306a4adc5f912b5 0x259c46f88dd03be 0xd420efc6b90d6e))) (q (q (w 0x264659f8c6b0c46 0x40c28d81df0fe5 0x26c62c2880e83bf 0x287e0d88c310fe1) (w 0x31ea292c525171d 0x297c41d4a2f8a82 0x28ce1cc86609077 0x8ca51ac4770839)) (q (w 0x18940e28c8517b6 0x15520e2c5a30bfa 0x7144c845558bb2 0x264605b80f6838b) (w 0xf2a1bcc37913bd 0xda453749df8866 0x19845178cf886d3 0xd961b2868c8cc3)))) (q (q (q (w 0x12bc09f849f16a1 0x26c010468d8e46 0x44c08683c694df 0x1a36391868d096a) (w 0x343a55ec0e70a22 0x168c4a3836306be 0x2ac1238020928f 0x29a416584b28043)) (q (w 0x4c1e685648597 0x168c1a8800f0012 0x2b9e13f823294d3 0x16d258bc0c90579) (w 0xb343e845e58bca 0x2a2c58e8172859b 0x2d3651d80ae963b 0x4f2518c30b1461))) (q (q (w 0x9642df4b6f80ba 0x9fc472464d8c9a 0x2e7603487049707 0x16d25ebc2f912f9) (w 0x41449f4bdb803a 0x344065869a927f 0x2f8e23c8cd08d37 0x10625fbc6671979)) (q (w 0x254388441987ae 0x110421e85649803 0x127c07084ae887b 0x6ac0d889b4981b) (w 0x27be24e89ee982f 0x306e20f80410829 0x22613c12505e5 0x130262cc4770906))))) (q (q (q (q (w 0x32aa080c10107da 0x19f46578503038a 0x31ae109841e838b 0x2802648c4790155) (w 0x12c20143898712 0x309a500c57b0afa 0x2c42da4c2783f6 0x158e2b182d28b6b)) (q (w 0x218a2b5c1d10ad5 0x216a651c6770cfe 0x161c45a4cb38b0e 0x162441e4cbd917a) (w 0x337e08183209983 0x22b62c4858b1159 0x1e6a678c5851161 0x40c1174cf78b0a))) (q (q (w 0x2b2e4dd8aca845f 0x227c442858b1019 0x187c1c1865099f3 0x88c19f82b49a1f) (w 0x79c36686cb037a 0x26dc16e81070376 0xa6437786a512ea 0x15ec2d68232837b)) (q (w 0x17f431386291582 0x19cc2e08a530cba 0x3d4525433f8726 0x26de2e18a608c53) (w 0x108c24185d517cd 0x169c0e94d1f844a 0x207a69ac565005a 0x34de1898319032a)))) (q (q (q (w 0x1ebc69b86831051 0x77439a47af8626 0x34e634188a88e6b 0x34ee29384f70aa1) (w 0x1d645d085471385 0x151e36e86a511fe 0x30a4199828b0465 0x25e4698809b0302)) (q (w 0x14f4202433388f6 0x3ec16f4d3d899a 0xa6406580d10e6a 0x15ec02581fc81f7) (w 0xd3c1444d3f8afa 0x295e533892d14ae 0x16ae2d583630c91 0x304a533c5851115))) (q (q (w 0x1fd26a0c5670486 0x4c00483c71572 0x13fc4f747f5801e 0x4ac09183c693df) (w 0x1db403b88248257 0x1c4086873c9a87 0x4345ce473d80ee 0x5045ae873d0eea)) (q (w 0xd8c488473d828e 0x18941a98c0686c7 0x2ed40258c6886a7 0x1dd617f89c48c4b) (w 0x110a5cec34b1a21 0x17940844c078c0e 0x7445208a128213 0xf241e584c88bcb)))))) (q (q (q (q (q (w 0x170432787109a23 0x145c5884d458b72 0xde614c83789a8f 0x35260d681b10afd) (w 0x21223f3c7e707ea 0x151e14c83470a8e 0x1b3237dc5870df5 0x93c01b80b1003a)) (q (w 0x2f7c4a582b7040e 0x1c0c37786a50752 0xa6449c8d450eca 0x34003801106fe) (w 0x1fc41a386170fba 0x287201bcba30fd6 0x160c63142078626 0x1c0088715060e))) (q (q (w 0x151c3fd4583801a 0x25b433b87eb0ab6 0x1c00886131456 0x161c2ad4547801a) (w 0x442c285470636 0x81a2a3c00d000e 0x160a103c1ab035e 0x1cc438587ff0a8e)) (q (w 0x44003800d040e 0xdc3fd454785c6 0x15f450f87ff1a42 0x1fc40d681b10fee) (w 0x1cc438585470b06 0x1c00687f7040e 0x175c30540378022 0x6ac2b381ad0afa)))) (q (q (q (w 0x302c3f545478362 0x1a0c3ff829903c2 0x182c17187150ab6 0x1c00889d71352) (w 0x168c3fd8347001a 0x1c840d881ab0ace 0x1c2c01b87ed0a8e 0x343fb82070e62)) (q (w 0xde3c38011000e 0x311a103c35107c5 0x151e0d881ad001a 0x159a2c1c43b09e9) (w 0x2fd2366c1b10356 0x1f7624d811d1a7a 0x1fb631086671471 0x1fc60a08c4b063d))) (q (q (w 0x133c05184630301 0x25b64938984899f 0xdc3c38a110fed 0x12062808480943b) (w 0x29663e8830b14b1 0xb3416880f306e9 0x302e1f384c0859b 0x182a623c5050969)) (q (w 0x10fc2a946878d0e 0x6bc11382cc9897 0x6be3e882310356 0x2fb2113c4f70aa5) (w 0x141455342cd8a46 0x2a762968a9c8fa3 0x56a553c5050959 0x148c5d4415b8a62))))) (q (q (q (q (w 0x244e313891297db 0xcb4112839706e9 0x1a24249855898c7 0x17743018b609a7b) (w 0x12c26a2c275095e 0x32c3484d4b81d6 0x23844b088488d23 0x238411b496192ce)) (q (w 0x1624447423792ce 0x353e26288349a9b 0x219a6a8c3fb136d 0x353c3d3819b15e6) (w 0x22aa6a7c8cb106a 0x232c6a78d539746 0x35565d688669a9f 0x3552502c1e11409))) (q (q (w 0x2e8c45587a70336 0xc46934d559196 0x355e1eb8bf89a4f 0x29a6acc5891179) (w 0x159222ec0af08ba 0x355c5c94d5b8b4a 0x29c06d8c009aaf 0x1dc6a64c01827e)) (q (w 0x67407c87811802 0x252c36e88df05be 0x206c0f088cd068e 0x2fca600c29910ce) (w 0xd446088d5d8a6e 0x157451d83c504c6 0x18544c74d5f87ae 0x1f2430488cd1ac3)))) (q (q (q (w 0x4fc07382c30952 0x357c183884f0532 0x331c5b8855d060e 0x182c60088bd16ce) (w 0x8a411d82450486 0xac40d981d703a6 0x1844183884f1422 0x143c56f800883af)) (q (w 0x6540ce87c90f02 0x316420f423b90ce 0x12c424e823a8587 0xc40148d2701d6) (w 0x354c50881d7004a 0x75e24d8b428053 0xa646580291aa9 0xa601489a91195))) (q (q (w 0x126c018802d0961 0x353c0148d548477 0x136c22f83508053 0x233624d8b0f099a) (w 0x11962bd84650991 0x98a5a1c4ff0f91 0x13fc0044047808e 0x14046654c018a1e)) (q (w 0x33c1a682bc9997 0x2c3624f8b0c9a4f 0x5ca39ac3410e69 0x2fca197c16d065e) (w 0x14dc1a84d4f8a46 0x352e1ec8d4a9aab 0x15a26b1c4ff095d 0x35961eb8b930c06)))))))))) (q (q (q (q (q (q (w 0x132623c0e7188d 0x2544d988e504b6 0x359e1838140809b 0x2cae2ae8b2b14c1) (w 0x35a601680bb0791 0x51c257802710a5 0x214e2828c4716ba 0x13326b5c6711541)) (q (w 0x10b428a4d6d8222 0xfbc0044d6f8846 0x1acc2574ab99572 0x2e926b8c4ed09e6) (w 0x13dc4f04ba587ba 0x23c42ab855308f6 0x2e82478c6831996 0x268c403c807123e))) (q (q (w 0x4fa48fc12f0fc6 0x4443984d7381c6 0x1243984d758236 0x35de301849f008e) (w 0x28d23d7c4ff0f5d 0x12bc3d789e107e2 0x4e46bb84431566 0x21c44d4860b0c22)) (q (w 0x11c5c988ec8f5f 0x1ebc5b8855d1aee 0x23c441488711aea 0x162c41247af9352) (w 0x12c41f083d91056 0x20063d789a91002 0xf7c391843f083d 0x2d8423089e10806)))) (q (q (q (w 0x180c24d849d008e 0x18444eb81391002 0xc4d488f11052 0x161441647af8f5e) (w 0x20ce4dd88329003 0x2c3c09381211a21 0x23b600180f690e3 0x152a4f0c40116ed)) (q (w 0x28fc5b04a358e52 0x2dde4f283ba947f 0x20c243ac875199d 0x1a146924ccf85c6) (w 0x171434a4d119062 0x2352692c9e506c2 0x5440c247938f26 0x24b413e89e49aef))) (q (q (w 0x40c3c949db93b6 0x12c4e74d798a36 0x2b826bdc57b0afa 0x5aa570c27d14be) (w 0x5743594d7d829e 0x132c27286089aff 0x182205dc0b70176 0x12c426f88cd0182)) (q (w 0x157424d80bb095e 0x36062d28b66919b 0x144664d8386a2 0x2ca443f84049b0b) (w 0x2ed4312840290ff 0x361e1bf864e9653 0x2d9a5f9c11717e5 0x115c5d34d898b4e))))) (q (q (q (q (w 0x2b8633f8ae09b17 0x8613d80990041 0x2d426c6c1171325 0x2342274b5180e2) (w 0x193632686509b1f 0x23ea328c05d0c81 0x11bc2a548fb8cce 0x19cc2ea451d8a3a)) (q (w 0x13326c8c5ed0be6 0x48c1774d938802 0x19fc41d4d958556 0x19c1f984189077) (w 0x289e0758a268833 0x1d52514c0eb1451 0x4d66ba8135004e 0x110c26d840f040d))) (q (q (w 0x1cc406d89590eaa 0x289c2668b9b0082 0x4d609a849b1332 0xf8441587af1001) (w 0x20c43aa83d9104a 0x2ba103cd7501d6 0x39c09f48018526 0x289e359813e9057)) (q (w 0x20c46bac2e31069 0x57448f86109b2f 0x20a46b88d97144e 0x20cc4cc88f10a2e) (w 0x126c09a82071062 0x266405b83c8826b 0x261a103cba71756 0x4d43c588f19a22)))) (q (q (q (w 0x4d630586831052 0x239a48fc1271b25 0x1a24665415582aa 0x27b627f89ec930f) (w 0x20c2476c00b11d9 0x13fc6664135826a 0x33360ab88e6944f 0x278a6b8c0950155)) (q (w 0x9ee13d828713ca 0x2a8a143c3e11549 0x99c38449e38ce6 0x1886310865f183e) (w 0x126c017820712b1 0x188633386208e13 0x2a8e1ec812b1559 0x307e40c831b0f49))) (q (q (w 0x14841be843b0de9 0x2c4432786330c6a 0x1a9447f875915ca 0x1a42572c6170dba) (w 0x45c0a2469181a2 0xcb411e825c9b2f 0x10e021817e84bb 0xcb6154814f05e6)) (q (w 0x198e201845f0cc5 0x2161ef8085089d 0x2622227c3f913d5 0xb9c34e44a5894a) (w 0xbca4c4c2a3059e 0x27fe0fb89ff04ce 0x48c0098a5d0805 0x15fc2be82f308c2)))))) (q (q (q (q (w 0x182419a862b0016 0x36662ae82a3093e 0xcc46cc80e11311 0x157424f8609066e) (w 0x38416943378546 0x73c2b382491313 0xa8c2ae81f70466 0x31d26ccc3370022)) (q (w 0x27fc17782330592 0xcdc00882a3016e 0xb4a63ac55d1b32 0x366e0e785670492) (w 0x16be2d786230025 0x18242d78a7511d5 0x27fc09180c30806 0x31d46cd82330b9e))) (q (q (w 0x36642bf857d08c2 0x15740058011066e 0x305c2a340c38546 0xd446ad800e8247) (w 0xbcc19a8609093a 0xa8c2bc84030092 0x15745608b5f0466 0x21e2024c5c30246)) (q (w 0xf1a19ac1fb03a2 0xcd219bc5691426 0x7ec19b85d7098e 0x157406180490afe) (w 0xcdc55485650246 0x1574024857f03f6 0xcda024c1230186 0x15ec0fd83c903a2)))) (q (q (q (w 0x48c061855d0afa 0x15942ec8414866b 0x113c67583d70792 0x157409183350092) (w 0x131c43c40498186 0xf242b2857b0bae 0x30c19b81d11552 0x131c3fb40c38aba)) (q (w 0x6b4366857d0bae 0x27aa061c55d0186 0x12406181238802 0x244c00740498aba) (w 0xd442b240c38b9a 0x23b219ac5b3035b 0x127425884ad09fe 0x6b45db8bd4866f))) (q (w 0x2592227c55d06a2 0x3246a245798552 0x1a9411b82bd09da 0x146c46a87650ebe) (w 0x2d7c6830f32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1033125766064871907334),(16,62871669760841434258440337),(20,17047003262),(23,14765670533),(25,69217054412140212074381445),(27,12886237208),(28,8376949633909195151582347344945156),(33,7600914334117092573328),(35,8523413684433464918167),(36,127008962437301),(38,5152286701149666038388835004514439),(43,1117002668414541833),(45,17613731421256547063769279142847102980),(66,8707854109071897665669),(69,1121523314164293729),(73,101165338525829),(81,8191282194922742087814),(89,1270064574820999191),(90,76473081297118850762317849),(92,125908846542981),(93,8338914727846705537171),(97,77077839584555615481380999),(98,869298644079460514),(114,55617266207344130883035289),(116,828761847507329157),(125,540419908405385789073630399235132445892629),(126,465523892125557326400555437718122614956036),(128,12618036868861837647879),(132,846779399837820634627183788036),(133,122059146608775),(145,1040455773166428295),(149,7932987261437885997188),(154,14429880372),(155,7674552683927042113669),(170,968376736168444051),(173,1013423726082072711),(186,8117427683325660815508),(187,8228238735114278961292),(208,421967749017621098016838501415330152333316),(209,1040449724912705683),(210,139103322087600),(211,548888),(212,30226798351064124178899015),(214,1062975421309206734),(215,1135012671562997812),(221,11363649248705133297709),(222,4828255632155160073100154185134072239816556584),(223,589385676195812714953657517110199597547526),(226,139103590686889),(230,828761848849604741),(233,810742502202318980),(234,1026915284316102788),(235,15101255833),(236,1139537711398584407),(239,21103644608690191010825628886476464148),(241,4686022490505305563183),(243,10847144907794660253702),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(257,1035927981531652230),(259,999917325649092740),(262,8523413677835724071074),(273,1769972931565568044),(275,140752589668571),(277,7932955736791659626649),(279,38386973832966430800666649),(281,102266259734690),(283,15385147558008749203492),(285,14429757573),(287,136354474467353),(296,115464222261428487545389103),(298,10847144917140509089798),(302,105016045478050),(305,8523413684433464918150),(306,999920074092650643),(308,8523413693230765957263),(314,1040452474161930388),(317,66498041319243261519470732),(320,188022797295683),(323,1031445275376517253),(324,106115355779234),(336,1148557008704118946),(343,837769598330101906),(345,11363464595622852853780),(351,140203706269883),(353,981895232839811205),(354,12986944728738600427593),(357,5192923327529778987905855465693365),(358,69521536649080876564021382),(364,3449161),(365,122060220211335),(369,2089209),(370,137454121574547),(372,801727055402270867),(391,101715093651496),(400,38386973832963681350492182),(405,130870721258093759498174490),(406,62266690315175158296526992),(407,623988277804270929959699251340),(409,68010268640025811493200008),(410,8449626719135353905325),(411,986396082614501511),(412,5111711971772919535662975778193548),(415,1148544911525994658),(417,981897982156013608),(424,125908712800453),(425,9334921800491271078035),(427,1139514621721690274),(428,9445872497402972487837),(433,1139516821416157346),(434,1153060605781098653),(436,9445872497403442348194),(439,864795044384989340),(441,1135012671898681500),(443,1135011022027219100),(444,26296424243129542303227924),(446,14905541226988472623148),(448,10330505457795518857223),(452,9224241334949502181530),(454,1148524020670759074),(455,69822587354720235020370070),(465,936857034120347781),(466,76774980764688875326193806),(479,68916889267324277317238932),(480,8376949633909195151592244694401028),(481,125908243038405),(482,8818584112559428124822),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,936861435924906117),(497,1026932878649892996),(510,122060220784775),(513,963883583378350214),(514,1035941177416278150),(515,1035945575865442438),(518,125355601207437),(524,8449545648294411444359),(528,15053020595190753755202),(530,923326993851793540),(532,1148544912331382946),(533,932334193106534532),(535,1148556458747240655),(536,986377388634980484),(537,119860593524899),(542,125909249695949),(545,14094540948),(551,571997517196726894896272965764),(557,1040455772763971782),(558,932341889620869256),(562,8523413693781193121990),(564,77077433585028865186873501),(570,123709823770825),(574,139103120875677),(576,140752589529289),(580,68010194821519371326857349),(588,11437553313092724973609),(594,1017935026518900883),(605,68916446482412814499717262),(609,12617996332615759978518),(610,16711590041),(611,140754199961781),(615,8191322727319388422278),(620,129661795582611912733114394),(628,14698111124),(634,262472305979671133941301526556),(645,1540282755714834454),(649,1540300897656692758),(654,12987079838376689000521),(658,9445881521098727366875),(661,9445881507354093740240),(675,127007955943587),(679,14765162643),(682,9445809456357461180636),(685,756685010740740136),(687,15436906723),(689,71637304308265030409142420),(693,1062975421308903557),(699,123709488234653),(700,860288146155643045),(705,269902968640626434001976442908),(713,136354474762265),(714,208924121587772),(715,12987079838376689066064),(716,76170591758966841065111705),(717,15237474523479968129046),(718,569517405582639575214419263636),(720,1639370194458083372),(725,1153060607593291949),(726,9445804942310728138925),(727,23478146806859152157809779381069352855533829521432),(728,1139516821281841314),(730,1033125767164584837124),(731,1135037413527748780),(733,14093884496543895789647),(734,11363649242107862130708),(735,1648378493358686254),(739,1153061706232570032),(744,69822882358438749249249304),(746,1144045712428351662),(754,1031425481885515909),(762,115465033918161135642271766),(765,1878068121400131634),(775,140754199945369),(782,123315119627687931564097602),(784,1148557008100360354),(786,140203236565127),(788,1031425481885761669),(790,1144052860663316666),(796,1031448573240713380),(800,936828446482432135),(803,1139548160517439645),(806,115465919361883271307444302),(808,936832844864520327),(810,12282208403),(811,1157563659545428159),(816,1153061706232332450),(817,77078245336349749439611014),(818,124830113842983000930181145),(820,1387141674538803220),(821,2072801),(823,1121523314164293758),(826,1148541614803255489),(828,127008962322565),(829,33551602663459632861003820),(835,16711950529),(838,990902429812990100),(839,999903581418209427),(840,14499438108649850052614),(841,1787965337157812228),(842,9445868003702573760684),(843,32947139744644019507281964),(844,1823994134176776196),(845,15089733919008555704326),(846,7748447747163028619411),(847,15385147558008749203476),(848,314467903397401868480129982505),(849,3449175),(850,3547445),(851,77682671222054630534217880),(852,262474118076930293647676858374),(853,124826092160020613624643610),(854,1072075721353374567144484126761),(856,3350805),(857,84122639171612),(858,140202833838225),(861,3514649),(862,3547417),(863,3219739),(864,3350811),(865,3318049),(866,421971238626495623837783361260723659489286),(867,2072672),(868,1008926177124515936),(870,15839568035),(871,3350823),(872,126035017979635242799349786),(873,1031427681043259561),(874,1783483730447679532),(875,1819512527466643500),(876,1842030525603495980),(879,8117414164280441471109),(880,120958896808083),(881,250083535267882063511752671273),(882,8449437548707872874653),(883,7674638263315883761806),(885,3137847),(887,3547447),(888,14499618272979467206722),(889,14794766178158820032578),(890,14942340130748496445506),(892,3350847),(893,8412372896833289904169),(897,3547457),(898,900800198816596040),(900,122060556394658),(901,864771401797632064),(902,1134987379439861884),(903,14610298737421724516418),(904,1143994578694602878),(905,963850593599782998),(906,819735405523927094),(907,936859236566245509),(909,3137879),(910,3514711),(912,1035908187637710950),(913,120959769190533),(914,684627416702812184),(916,1589839396126556220),(917,3514721),(918,1008886589873487968),(920,810728206269186100),(922,170158797070203461017491916287379673071620),(925,11363649245956488470569),(926,828746454008397840),(929,1491011),(930,1071983718196174983),(931,140754468692168),(932,38387896201690914952200230),(933,1148557008301211796),(934,125908041670792),(936,16711688375),(937,125909182521480),(938,14430011540),(941,3137845),(942,68915560935102388437680265),(948,136354073264332),(953,1116993323170717828),(954,8301904128513567596697),(962,139103590490260),(968,824258248953725061),(969,38388006882169101574660118),(976,101165607100566),(980,140202833838287),(981,1153052361860325581),(983,75264155477504775639171124),(986,7674768869354344947848),(987,1148541615004549255),(993,124826276812127629019258942),(997,15053034108739421585474),(999,9150598491436335308936),(1000,123709488013469),(1001,8117382633035467374724),(1003,9408978994413287415970),(1005,983027757818548728225922727940),(1006,8486470657789723353222),(1007,100617462030469),(1008,125357748822163),(1009,1121498022309003316),(1010,1117003217700716560),(1011,127007083225174),(1012,981897982156251301),(1014,140204712960188),(1015,11363649242107861958661),(1016,614079015092353729868959236244),(1017,84628017435285879810891796),(1018,68010121102126211715899554),(1020,15237433991081509568534),(1022,10367462027677024051225),(1024,936854835097075848),(1027,445705566935737865860366737463),(1034,38388006882169101775986713),(1040,923334691171475592),(1041,14765744324),(1045,86321931665544),(1047,1400652473018236964),(1049,136901278269492),(1052,9187343339903450939544),(1053,1139531664957227170),(1060,11363649245956354228265),(1065,8301863584571713593492),(1072,1724914395572043824),(1076,1026940575633997924),(1077,1035941177416278159),(1078,55314555042511816999641128),(1080,1040453574143000708),(1081,1153060608666992797),(1082,77380661164109754017267869),(1084,136349240836228),(1085,140753327743152),(1086,1139516820879065241),(1087,77077507502626044510847176),(1088,9150409305613543809165),(1099,16980336836),(1106,936859236700463249),(1110,126459138613289),(1111,118211594215559),(1115,103367843486942513972305945),(1120,9408708772937214402710),(1122,1711436585125765173),(1123,140754199961753),(1126,69823915677937120580886660),(1127,136352864460841),(1128,999901933895573646),(1129,828762948898250902),(1130,1720444885033271358),(1131,136354743509033),(1132,1121500773102272665),(1133,108313439240333),(1134,3383639),(1135,3383607),(1136,3416445),(1137,131401304367238),(1138,5152286701149666042906178862850184),(1139,968371786755506323),(1140,118209647976595),(1142,810733705035423879),(1143,9150274186628532019249),(1144,98962556485657),(1145,1540282755446104086),(1146,274854729019115366590001463342),(1147,16846127252),(1148,1153060608667254932),(1149,17114833101),(1150,17114521753),(1151,3383679),(1152,314474552489432276284576596023),(1153,846776246285262988),(1154,140753461944496),(1155,1013428127551529110),(1156,115462211010693),(1157,115462211281029),(1158,11363464594523139842073),(1159,101715093749800),(1160,106115691282594),(1162,120960373399705),(1163,3121473),(1164,1153045214564942025),(1165,9445872507300859060397),(1166,140754200043689),(1167,127008023134343),(1168,3137889),(1169,9445881510652762488994),(1170,17114833145),(1171,3121461),(1172,125908846616709),(1173,140200014946457),(1174,1153027620096901282),(1175,84122572824711),(1176,1040449725517078678),(1177,101709120864280),(1178,846763051944411229),(1179,120960373596361),(1180,38388006895667805359087654),(1181,123709488177287),(1182,14093884496543291547703),(1183,14647106643980540108804),(1184,120960038019220),(1185,1026913084218597400),(1186,136349710721076),(1187,9445872502353862074536),(1188,262470492037476332793191841836),(1189,1387141674270367780),(1190,846777897163399315),(1191,103366442524819),(1192,896315842521899142),(1193,7933005284632488460420),(1194,828762948696719423),(1195,140200686059696),(1196,14765711508),(1197,12618144956902162350131),(1198,1116998822943662096),(1199,619038332069011620116506788020),(1200,126035128835757662777286697),(1201,112713432350856),(1202,105015844151461),(1203,3416373),(1204,118211594494087),(1205,112713432014995),(1206,11400659863431165681693),(1207,1153060608801546448),(1208,7932991765588678590617),(1209,17114603728),(1210,1396149973036736550),(1211,115465033918152339079282710),(1212,114360954527880),(1213,869295894495019144),(1214,828762948898046100),(1215,37783433305389451108917273),(1216,1391681012522254396),(1217,37783433282875301464145940),(1218,14020097521897922011165),(1219,15101173953),(1220,846776247694688403),(1221,936843839980814476),(1222,112713432014996),(1223,37783433305389451108974621),(1224,6641530511650326749316),(1225,905307647808536721),(1226,127008962560166),(1227,8117414164280441471121),(1228,14899929238),(1229,1157563659545469103),(1230,38388007008281438160666684),(1231,314474552304843223513463930918),(1232,1126024165750956215),(1233,1121498015665127448),(1234,2810167),(1235,936859236566179973),(1236,16711491737),(1237,11437553318590417354790),(1238,118210789040275),(1239,905324690708570245),(1240,1026913080930017320),(1241,76775054650753708889129102),(1242,125909249630372),(1243,127008962633926),(1244,1017933926738911410),(1245,2072825),(1246,112713432334472),(1247,13758963848),(1248,11437553318590417379366),(1249,1711437685778513980),(1250,8301904129064732737693),(1251,1153061707440578750),(1252,1153027619290603581),(1253,140753461969069),(1254,9445868003702574022860),(1255,833265998501306502),(1256,1148555905367113890),(1257,28412966863738020437475350),(1258,28412966809694825110355993),(1259,16711606425),(1260,14430027926),(1261,1153027619828285597),(1262,1148539963320803478),(1263,65894242622850078675615876),(1264,127008022913159),(1265,1148544913472233662),(1266,869298643609600157),(1267,851279847053607069),(1268,7084401004151520624668),(1270,1126021967331868829),(1271,17114554525),(1272,1391626030229389320),(1273,828761849185280148),(1274,1121499673590669476),(1275,1121500773102297238),(1276,136349710737540),(1277,105563586043929),(1278,1720444882952634419),(1280,8781690634858846077128),(1281,71939609626716073085943942),(1282,11437445226701668032534),(1283,14093623317),(1284,16711606453),(1285,990912327162503316),(1286,16711590057),(1287,864783493941755929),(1288,16711688345),(1289,125909249327237),(1290,1540278906014556182),(1291,828761847507263621),(1292,8781681617762845589669),(1293,1153027620231119023),(1294,1335320),(1295,140204443983974),(1296,140752589611216),(1297,140752589611215),(1298,101165338640517),(1299,120407060545676),(1300,120956547833989),(1301,16711950520),(1302,125908847050953),(1303,140754602811567),(1304,106115490029721),(1305,140754602811585),(1306,37783433305411993916276796),(1307,990895284665163924),(1308,1153060609606852796),(1309,127008760733831),(1310,115461875736729),(1311,77380661416341023655182433),(1312,1022418282630906004),(1313,118210654806169),(1314,1013430327111630998),(1315,67102135271651103778979985),(1316,936859235224002695),(1317,8449437547608159715461),(1318,1040445876621869191),(1319,1013406682913538184),(1320,8117414159882394960005),(1321,1148544911525945506),(1322,792725353370058887),(1323,1153027619828441250),(1324,106113812078644),(1325,139103322128532),(1326,125909249663177),(1327,1139516821281816738),(1328,130857387729094),(1329,101167351931028),(1330,1720444885033402430),(1331,136352864460901),(1332,1139536614437535948),(1333,16711606441),(1334,9408956492909435797708),(1335,62871780490838325389918353),(1336,1026918033095172228),(1337,120960373399709),(1338,1144052860663341242),(1339,1139548711078707401),(1340,120960373399685),(1341,136354408882380),(1342,981897982156210240),(1343,1135012671898681519),(1344,1144034165945630846),(1345,7674750854955835465861),(1346,1153061705292939440),(1347,6494033123002691993736),(1348,779215654804922503),(1349,68916889231292180689494173),(1350,118211393142934),(1351,1711436584052031547),(1352,9150490380852599603345),(1353,1026920227353051161),(1354,136353871487108),(1355,140200686092464),(1356,127008492937417),(1357,106115154485405),(1358,15101255863),(1359,1040455773166575782),(1360,1153061707843240112),(1361,8523364146487838040226),(1362,120960709066900),(1363,123709152592029),(1364,108312969494662),(1365,140752589652175),(1366,127008023060630),(1367,9298167939327006572692),(1368,1153045214564819101),(1369,1026936177184374916),(1370,113811265822860),(1371,127008023109777),(1372,8043748802220925706402),(1373,269902968788186869195566759980),(1374,1139521217516249241),(1375,15503483006),(1376,127008761110703),(1377,140204712566957),(1378,981902380337037398),(1379,968389382095954055),(1380,136352864444457),(1381,139103523373224),(1382,76473265944715673285705885),(1383,1117010918779699332),(1384,1026935627428962436),(1385,139104865722574),(1386,136354877710377),(1387,1153027620231151761),(1388,38385793119740276307787798),(1389,1040449725382860936),(1390,136354073288905),(1391,113809185407112),(1392,1139536612759576738),(1393,1026920775497990185),(1394,51344007512730298545539453113579569196),(1395,837766849014022289),(1396,8412697197792869286036),(1397,1144024264971427881),(1398,1148554809681100897),(1399,9445881514501657575622),(1400,1004420928095387712),(1401,16711688373),(1402,1067478469435760772),(1403,564557484106178380711255556244),(1404,936844939492442252),(1405,124809335308436),(1406,118210990350469),(1407,118211594543305),(1408,3456759802610970293228846808983953707041439748),(1409,936859236700397703),(1410,8117490733720443977873),(1411,110514207334535),(1412,1035953271506206761),(1413,114362699792517),(1414,13154820243),(1415,8523395679379461947524),(1416,1720444885033402462),(1417,1153061709118161071),(1418,114360954527884),(1419,1387190602873348132),(1420,6789217068525882196125),(1421,792713258406576263),(1422,564567156213756615689453674644),(1423,1153027620096901303),(1424,8523188488507969568903),(1425,12101960372664677203976),(1426,2576128490155799620174094440783916),(1427,936845489248256133),(1428,9408879935014238273736),(1429,1121527164602982526),(1430,1148554810150936802),(1431,14020088513050138124341),(1432,76473745600622575629009064),(1433,16711688361),(1434,110513267875973),(1435,101165338640531),(1436,1035950524204638342),(1437,756688860172288040),(1438,139103322013844),(1439,1153060609606852828),(1440,1035941177416278153),(1441,1144035816084848668),(1442,38388006895683748747452445),(1443,1116979029519540358),(1444,855780146803818641),(1445,8043708268174743355446),(1446,69823804947911640804851847),(1447,17114800312),(1448,7785431311701242953865),(1449,8486470663288422318214),(1450,6198795142532256833576),(1451,101165338525831),(1452,101165338599559),(1453,968375085223182471),(1454,101165338624135),(1455,125909249466541),(1456,1121527164602957921),(1457,129757876101284),(1458,6789108968389319204997),(1459,129757876101316),(1460,824251100920053800),(1461,1040457421293019271),(1462,12618036868861838041110),(1463,6789090952341408063623),(1464,1121527164602982497),(1465,1040449725382860996),(1466,14765711556),(1467,77378373754329416970027165),(1468,6973648462321869226120),(1469,140752589668553),(1470,110514207260805),(1471,1126026915805282482),(1472,7268863942938726662278),(1473,628941247698933842576762085512),(1474,1153061707239112879),(1475,120959769223301),(1476,1153045214564941969),(1477,707149264204210309),(1478,127008761307337),(1479,1153061709118496990),(1480,8449626707038980866180),(1481,125908175888532),(1482,1153061708313141438),(1483,127008962584740),(1484,129757741654180),(1485,118211594543254),(1486,11363757328498919055401),(1487,1040449725181534344),(1488,14093884498192558989367),(1489,2040033),(1490,125909182554260),(1491,14899929286),(1492,122060220809351),(1493,14899929223),(1494,2040001),(1495,8523413693780588937384),(1496,1040453574143393927),(1497,139103590695076),(1498,140203236565190),(1500,115457101809195093984813111),(1501,125908511482057),(1502,1387141674270367764),(1503,139102650998985),(1504,139102315061401),(1505,139102650605721),(1506,7121289990348714901666),(1507,113812943962248),(1508,1040442027995627655),(1509,1040457422433755271),(1510,1153045214564843677),(1511,8117436686676624883860),(1512,139103322054813),(1513,125907571515539),(1514,127008962543780),(1515,824258247879999636),(1516,140754468610253),(1517,1365185175439622160390),(1518,11437553318590417354774),(1519,11437553318590417379350),(1520,93696436884977388666396697),(1521,932355635596632200),(1522,8412679160296561352741),(1523,130855843766437),(1524,120960708747417),(1525,1040445877025054856),(1526,1013430327111729287),(1527,120960708944025),(1528,125908847091913),(1529,122060489285785),(1530,122060220588185),(1531,9408979010358152020125),(1532,8449559153044570308740),(1533,16979828883),(1534,140204712960220),(1535,1035911483957256216),(1536,121509860581509),(1537,7932928714642126086279),(1538,98967322140813),(1539,13758783636),(1540,7748727289401961281181636551303190),(1541,12617996332616364138518),(1542,14765432979),(1543,1067474069576982676),(1544,963883583378350217),(1545,8707894651362471149736),(1546,124809201172684),(1547,15369576611),(1548,981897982155882520),(1549,114362699776135),(1550,130857387704455),(1551,9298280511169976664088),(1552,84122572750983),(1553,14020088513049064284205),(1554,123709152665801),(1555,1040435979809603719),(1556,1013406682913554568),(1557,139103724937380),(1558,139104932864184),(1559,950360688592978068),(1560,140204444541154),(1561,125908511432852),(1562,8781690634857704890514),(1563,138003474841748),(1564,15237433991081509568537),(1565,7932928714643804045465),(1566,11474446838077608960055),(1567,14093884498193632993367),(1568,1950088878576943126),(1569,77078319199902630703136940),(1570,591805162583386717836973244550),(1571,123708212748441),(1572,101165338624023),(1573,1153045214564851917),(1574,101165338615944),(1575,1035949974515990728),(1576,869295343665332372),(1577,616566079173800146065191190732),(1578,139103590449316),(1579,15385134050510213890067),(1580,119860794826885),(1581,819750800968704151),(1582,60150036978056947540492422),(1583,123709957996701),(1584,100617461989529),(1585,9408974489714014150812),(1586,1711436585126035507),(1587,1153061709118496958),(1588,140203236565158),(1589,7674750865952830988453),(1590,855785096552431751),(1591,981897982156128310),(1592,1135026966690889852),(1593,1035947774888738918),(1595,125909249401001),(1596,1008906931979452512),(1597,140754602934447),(1598,140200551743650),(1599,14020088505352482988085),(1600,139100570427549),(1601,792729751416569992),(1602,102266461036706),(1603,76472675441733133644497041),(1604,105015642783906),(1605,981897982155915292),(1606,6678405983748827086872),(1607,1022421581367271590),(1608,7637857366807611031692),(1609,11363685274753373192237),(1610,67102135280663800927461526),(1611,9372022476213258363054),(1612,9445602264933595562146),(1613,136351724003460),(1614,127008761045158),(1615,1117016417478754461),(1616,136354543165644),(1617,17249050688),(1618,140204377366732),(1619,136349106315289),(1620,1116984526607818884),(1621,1139548160047980764),(1622,76774980764688875527520398),(1623,16980418723),(1624,1873531533537984534),(1625,1026926275069476905),(1626,14093884496541143916583),(1627,1117023562760503398),(1628,125907840344228),(1629,1148554259522642124),(1630,1144040764491153449),(1631,8486466154740724072582),(1632,900819987944882217),(1633,136349106053145),(1634,1116979029653635204),(1635,1143998428126150782),(1636,1117016417277452492),(1637,17181712589),(1638,986406527840714899),(1639,17114234932),(1640,936862533758886024),(1641,1117024113858846924),(1642,936859236700463239),(1643,136352327540761),(1644,963883583378350223),(1645,1121523315975774305),(1646,127007486189734),(1647,38386973832963681350492185),(1648,999919526551462038),(1649,1153048512093036720),(1650,837764099563708551),(1651,136354743263273),(1652,1117003218775326857),(1653,1031448572972146821),(1654,77380587539272392754299042),(1655,1071983718800367782),(1656,136354743509065),(1657,1076487319165960318),(1658,85772108308545),(1659,1026904284836995096),(1660,1026943873765933152),(1661,74961518311344329976946836),(1662,1153051260939264175),(1663,8707894651362471190696),(1664,127001042673703),(1665,314467903397401870129397424169),(1666,1144040757645844521),(1667,1040432681274671254),(1668,101167351931016),(1669,136901479833736),(1670,136901479833748),(1671,1720444882952609847),(1672,12953485364),(1673,38385793119740276307787796),(1674,9150274191577006022788),(1675,1148554809681158351),(1676,9445746397716005118097),(1677,9445849982156702089420),(1678,1040442027123286151),(1679,9371981930072179581093),(1680,2072739),(1681,1026926273056210985),(1682,5192920850138506127530135626465437),(1683,11363757328497979400217),(1684,125909249785989),(1685,139103322054849),(1686,990895282651799685),(1687,999912929481638033),(1688,1013423728363749521),(1689,8228180198764080906376),(1690,69219341984063331256017045),(1691,9187311798757569757213),(1692,1157563659410440288),(1693,15101288656),(1694,123709823656081),(1695,8781690634856698331304),(1696,8707894651362471116941),(1697,6641516992599805034512),(1699,1720497661725876334),(1700,15503769763),(1701,115462211051653),(1702,1144024264971444265),(1703,123709756727446),(1704,127008962699471),(1705,139654687866976),(1706,1031446924644434117),(1707,8449514108251398111364),(1708,1144040757645615145),(1709,125909249663172),(1710,14698602646),(1711,4848067892789171131904153556795529),(1712,75864707303714712369528861),(1713,120410617389204),(1714,125907571605652),(1715,1121496922798080148),(1716,7342610376390283010182),(1717,1148544913673683120),(1718,968389381894381715),(1719,1135030266232430748),(1720,936845489248239751),(1721,707149264204136581),(1722,136901278285876),(1723,999919526551462030),(1724,38388006895679900456771609),(1725,8781690634856899723441),(1726,846779544820154508),(1727,86321931657268),(1728,127008962617540),(1729,1040457422635385037),(1730,8523427206779433664659),(1731,14093884496544365289527),(1732,127008962543789),(1733,122060220801231),(1734,968384431072116881),(1735,71334740861516989099909253),(1736,71335109796399012845584558),(1737,1040449725516660871),(1738,968375087236694163),(1739,118209849270408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d842d9c6030961 0x12442ee807d0046 0x21e22e7c4150836 0x3622475c0db01d6) (w 0x1c5c0e9491387ae 0x244e5cb83d71226 0x27ae1e483c70835 0x27fe21184270a85)) (q (w 0xb7a5b7c11316dd 0x2c4212ac2dd04aa 0x1da212cc8d504b2 0x270a5dbc4f70a02) (w 0xdfc1a483a9122e 0x31d613081fc922f 0x28ca6a2c14f0309 0x6ac6b44a338ce6))) (q (q (w 0x2fce29b8bf29ad3 0x17920aac2ad02a9 0xe2c1a945e581ea 0xe2e2508bec86a7) (w 0x27b25f6c4a31ad9 0x19fc67649ed893a 0xd9633f836499db 0x1192019c0f10065)) (q (w 0x11646c5446587f6 0x19ee2c8867a9adb 0x295a4a3c67f128d 0x10cc3fa4a578d12) (w 0xa0614087da8867 0x1922244c7230911 0x14c419942cb8596 0x16765cd859c8667)))) (q (q (q (w 0xe223edc0f31639 0xe2631589e502a6 0x36023fac68916f5 0x189c2924b1d87a6) (w 0x96c2be45258ce2 0x19324e8c5fd13a2 0x18743a084210a3e 0x227c2c388a08c3b)) (q (w 0x24361a6890c9b03 0x22846c4c5891109 0x3d45ea8d651b17 0x26da6b2c1d107c2) (w 0x15746ad800f07fe 0x366604381709ab7 0x366e41286830c1d 0x28822a7c0df0a9d))) (q (q (w 0x2be2625c52d1896 0x14e46704af98926 0x89e29382269b3b 0x182a6cfc20f0839) (w 0x36862a28d399a72 0x22326b9c0711ae5 0x14145c34da38b12 0x54427d84ea9b4b)) (q (w 0x127427b8a2c89d7 0x369e2ba85f489f7 0x23626d4c50f02d9 0x100c13148d98556) (w 0x19b42e08a3e9b57 0x189c29c865e947f 0x2a863398aa08cbf 0x36b608d81110e19))))) (q (q (q (q (w 0x23226d7c6111191 0x13dc48a4db18626 0x36844644db3893a 0x36c46d748a99152) (w 0x36be24689729b43 0x16da6d8c0e7028d 0x962125c24b089a 0x19c448c444d8a36)) (q (w 0x2c0e1fc8b029233 0xb726dac51b1029 0x285646f88dd142a 0xb726dbc3df0969) (w 0xa2c57344c38986 0x273623089cc95cf 0x2462c807307a9 0x126c1038ab287ab))) (q (q (w 0xfdc03b8c5c98b3 0x2fe401289b498bb 0x23c44144db98c06 0x3e426148f19746) (w 0x124420e813f07ca 0x1a8c359819d0eda 0x1d943b081950dde 0x20d428d8bb906fe)) (q (w 0x20a44eb8ccf103a 0x209c688881f1746 0x20cc478878b026a 0x304451d82628987) (w 0x20a40ce8d42903b 0x1e2c688881f1746 0x130e41284c311e2 0x1acc41687af027d)))) (q (q (q (w 0x20a417188351a06 0x209c688881f1746 0x268c3c5830f026a 0x2dc2359c4c311e2) (w 0x127c55984b11abe 0x1db4034805d0e62 0x20a4681819d105a 0x209c688881f1746)) (q (w 0xc1c187831b026a 0x4ec09c84091346 0x1acc6ba88f10f16 0x184209ac6110986) (w 0x2e8c41481351a6e 0x262a09ac8f10f16 0x10e431844c3810e 0x326221cc4f10a96))) (q (q (w 0x124452446318cfe 0x4d441846b38526 0x80e01f8202826b 0x15743158c770419) (w 0x3fe07f83808e63 0x1f4a1c0c46310d5 0x19f44b7476d942e 0x1ebe30b898e8f17)) (q (w 0x4d2062c0c50269 0x15745af435f86be 0xa7c1c186d0903f 0x58c58a461f8c3e) (w 0xc7a0c2c099030a 0x209609f814100ea 0x209e4f2827b1905 0x2792414c4ff1415)))))) (q (q (q (q (q (w 0x27920b1c1631692 0x14ec536482d872a 0x20c62ae8c768a77 0x36da419cd8314f9) (w 0x46c6c948358a02 0x12bc24e8a7c90d7 0x4d2478c0f3131a 0x1945ab460f8c1e)) (q (w 0x15d62ba88b692df 0x24224c5caf30269 0x185c4ce498f81e2 0x2e4c69a89b4933b) (w 0x99c64b4a0b87ae 0x99e1d685eb0be6 0x33fa524c3b11a49 0x249c61145db8bb6))) (q (q (w 0x161c4434a6d973a 0x25b64b68d26910f 0x422275c52709d5 0x14044a04109803a) (w 0x10525a4c0ed1283 0x2e043aa4b5787e6 0x1f7e3ef81349703 0x30460c1846702fd)) (q (w 0x315a17ac2f50269 0x1a245104c57853a 0xf41784a21891a 0x8942db4c77807e) (w 0x309624d8c248b6f 0x314608780db18a1 0x9aa54dca9b0269 0x28da04bc1f5012e)))) (q (q (q (w 0x7d613e828913ca 0x59403f81251821 0x26c55a80ad164e 0x36843d2427d88fe) (w 0x325e011842a946f 0x100447f8c3f107d 0xab415a87150dba 0x12744ca8609052e)) (q (w 0x19e40d9820b0e62 0x175c2e18567035a 0x21041a38b610b72 0x1a0c106884f109a) (w 0x20dc418866d0cee 0x15741888317026a 0x836308860b0faa 0x182c308812f0d4d))) (q (q (w 0x289c0d646a7841a 0x8dc06484f30f62 0x6cc3af8ae5057a 0x304c2b38c3f046a) (w 0x175c2e1884f1a82 0xc6441b83470cda 0x2d842dc86a70f1a 0x211c3a1855d1082)) (q (w 0x20fc10686110c16 0x182c341884d026a 0x1a0c0cd88408633 0xac418689a3106e) (w 0xc6630586110632 0x11e20080471b25 0x31bc1a88b0d089d 0x11943ea8715119a))))) (q (q (q (q (w 0x1574106849b008e 0x83411d8a12841b 0x182c33b83190aba 0x1a8c4ad82b4841b) (w 0x30fc3b287610d4a 0x275c0cd87a48477 0x1e5c6a388708633 0xd1c11b875f187e)) (q (w 0x1e5c57282bc846f 0x2aa425781230192 0x1e0c0d68655093a 0x1e9c11b84ed09e6) (w 0x4d41a381a70f3e 0xc40d981ab0092 0x18b211bc55d0ace 0x66c11b46a789ca))) (q (q (w 0x175c2b28c13046a 0xc6453589d70c16 0x16e40248c310b86 0x8344dd855d16c2) (w 0xaac2518b7e846f 0x48e2ae81231552 0x153c3b88b4d078d 0x63c3d9819909fe)) (q (w 0x233455443198fb2 0x35041f083188947 0x182c2eb85dd0aca 0x170c4eb88330f1e) (w 0x2d8453580490bb6 0x8343a882370aba 0xc6624e8a0a846f 0x2dfa2edc5f7165d)))) (q (q (q (w 0x2c3a26ec62b09ba 0xc4091812b0d4e 0x8a42d385650ace 0x1b22091c55d1862) (w 0x8cc2d282a91372 0x1246a881231826 0x1fac4dd855d1582 0x291c1b941239746)) (q (w 0x18ac4d0833b09c6 0x4ae1548c8902b2 0x118c4688d290e59 0x1de409586c908be) (w 0x15ec61382e7032e 0x16942eb82a90afa 0x2b0460982331912 0x12442c87eb0aba))) (q (q (w 0x12bc5728b168257 0x3c2be849d0b72 0x1cb40fd8b6b07fe 0xf740c687bd0a9e) (w 0x15942b381b30062 0x184409582350b4e 0x2244451886f0c16 0x30c445587990246)) (q (w 0x34e442c83470aba 0x4d43a889d71376 0x1822091cba30092 0x6cc15a8297094e) (w 0x169c53a85650ace 0x270c3ac86a50452 0x34e41a388ab09da 0x14541f8827c8257))))))) (q (q (q (q (q (q (w 0xaa42bd84dd0d92 0x32242d285d70bc6 0x1de40958c130466 0x1fac42c8123032e) (w 0x275c3058ba30f32 0x1d446188ac11376 0x83402481350aba 0x48e1068a6b046e)) (q (w 0x214a095c9a90f19 0xc043c7415981ce 0x21b40a341fb860e 0xada106c3071ace) (w 0x25843af42378bb6 0xb9e549813484fb 0x2232180c39118d9 0x65c3cc433b8b16))) (q (q (w 0x2214248877913ae 0x1cb41ec89a689c7 0x65c3bc45a79606 0x1ef432a85a70bb7) (w 0x138c4eb8799031a 0x227c2c58841110a 0x1d4442c44e38246 0x2102271c84109c6)) (q (w 0x138e271880d14d6 0x5da2d3ca090269 0x245588509011a 0x2e8c271417789d6) (w 0x1314549878c89c7 0x1a9e0918ae28bef 0x4ae353812b1005 0x1a9e3538b331005)))) (q (q (q (w 0x37c398c1950f61 0x1a9c0cd88369063 0x31ba095c4e30256 0xc72353c4770906) (w 0x31bc66e820f0bee 0x2dcc56d83d10272 0x2eb427181230d4e 0x20fc41e8aad0c22)) (q (w 0x20f441f8a990a6e 0xfc45a545f78256 0x31d2423c41f083a 0x3374235820f007e) (w 0x18441e88c6f0b86 0x20f43538847082a 0x2d4467a446b8256 0x1f54258898d093e))) (q (q (w 0x8c41883c890a7 0xfc42078c6f10a6 0x1f54423846b0082 0x1a9c2718bad106e) (w 0x1602207c12b107a 0x19c0f9841d0bba 0x39c235c3f9063a 0x153c257843101e6)) (q (w 0x2eb43ea84ff131e 0x127441e860b0c22 0x20dc20787d58e62 0x103e271812b175a) (w 0x138c5d687d5106d 0x16dc2f647d58256 0x20c64e781fd0b6f 0x3374423803f041e))))) (q (q (q (q (w 0x1f542a186a70b86 0x1844305866d13fe 0x18bc27185450246 0x17dc25b812b107a) (w 0x26ec426412b881e 0xd1c13e412b8256 0x1e6c3cb81fb187e 0x1a5213ec3070f12)) (q (w 0x1e22207c22504fe 0x1a1469145f78b16 0xba353c1230c16 0xfec2c047d59802) (w 0x37c55948478b86 0x2012429c7d50e16 0x182c34286a714d6 0x2e3460046a78256))) (q (q (w 0x21b64c78b870c06 0x1c2c68e81990ee1 0x63c3d9886d0caa 0x1a9c42a84e30256) (w 0x1842353c60b0d0a 0x7ee09586a703f6 0x7ec271819b0f29 0x138c0cd81fa8d4f)) (q (w 0x21bc2fb879a90df 0x4aa2fbc6a70246 0x275c2fb46a794d6 0x4aa2fbc12b0d4e) (w 0x275c3cb46a79412 0x1f9c55185ce91a3 0x138c25b83f513c2 0x184418289d70c16)))) (q (q (q (w 0x65c3bb45cf8256 0x21b438983f9160e 0x2f944b687bb0caa 0x138c091889b11a2) (w 0x4d40fd860b0cee 0x4ac30883050d4e 0x2aba3bbc5f70b9e 0x13a606384e90caa)) (q (w 0x347432a886d0799 0x16e43b3878316c2 0x1d64588819d130a 0x146c36e86a511fe) (w 0x19dc3d285f70eee 0x1a9c09a81fb0c16 0x21bc09589d709c6 0x180c66d827c8f77))) (q (q (w 0x48c25a84b109da 0xaf406485cf09c6 0x19dc3d283470f76 0x1e242e881fb0c16) (w 0x17dc308830510de 0x1a9c09a812b13ae 0x127c08f84e884fb 0x309c13e83d90e4a)) (q (w 0xaf442480c9052e 0xd1c2d7837b0f76 0x1e943cd87890ba2 0x275c182877710de) (w 0x48c35381350c22 0x19dc09584e30a8a 0x48e2fb81fb0c16 0x4ac43789d70f4d)))))) (q (q (q (q (q (w 0x48e305866d0246 0x98c01f85dd0839 0x157409182d7132a 0x1e40cb87808257) (w 0xc5c43389a90f4e 0xa443c041fb8c22 0xa43378217032e 0x184418b88670f4e)) (q (w 0x22aa13ec1fb1352 0x13a62a684e38336 0x1e9c305827d083a 0x184418b88671352) (w 0x179c590427d83f6 0x107420d83d913d6 0xf6441183d48b5f 0x1ffc1fc83f113d6))) (q (q (w 0x1ffc2d7827d03f6 0x7ee0fd860b0052 0x7ec2a7818d0f91 0xc5c3d3886704fa) (w 0xc720fdc6111352 0x303425780db175a 0x4fa13ec49f05ae 0xb5c18e80db198e)) (q (w 0x13a44334005800a 0x13fc4fd88aa87ab 0x10741f88a8109ee 0x3843d3844307aa) (w 0x127c5d68005098a 0x182c30881fb04fa 0x177c2c040058246 0x2e8c27143d5939e)))) (q (q (q (w 0xecc43384c50f4e 0x2a02274c60b0c22 0x7f427f850f19ba 0x18f42748a7f06e6) (w 0x9f400582d70766 0x48c305861103f6 0xdce153898884fb 0x1dc3c0819d1aa5)) (q (w 0x184416b8867063a 0x9f41b9800503f6 0x165d681230052 0x18603680610e21) (w 0x1c8c25a80f50639 0x13a60ca88aa84fb 0x9f460087c90a9a 0x106c1fc83f113d6))) (q (q (w 0x16be43387ff083e 0x11dc54084e91685 0xf442a6c54d10ce 0xf644f583f9083a) (w 0x18440fd8bad0b5e 0x1409182d70c16 0x3cc18e45cf8ffe 0x12743e484af01ce)) (q (w 0x219c23b8a8109d2 0x27ac1fc841d07a2 0x7ec5d685af07b2 0x48c16b860b0c22) (w 0x2e8c2e787ff000a 0x180c51d83ca89d3 0x48c16b84ad04fa 0x10fc2a645af8c22))))) (q (q (q (q (w 0x182c3ff84130b5e 0x2eb40fd800509d2 0x104e0cb87a683f7 0x10541fc871100e2) (w 0x1843c08bad10ce 0x7ee0fd800509d2 0xf6438880650825 0x13a4030878103f6)) (q (w 0x2bac0028bad10ce 0x1862eb8566800b 0x157459581fb8c16 0x160148005116a) (w 0x26a4209c19b0f4d 0x22ac43380051036 0x2e2c02e83ca800b 0x26c5bc44e9827e))) (q (q (w 0x1464285454d865e 0x165d180048a17 0x8942e28b710d29 0x165d680048a33) (w 0x1207ecc0b01f9 0x30046db45af85c6 0x23c0b945cf8012 0xd1c5de408f8a1e)) (q (w 0x306464289048ba3 0xc6c29c8541073a 0x17045a78aed147e 0xe762b78a1f0cda) (w 0x179e27786191469 0x6f61d4824f0379 0xad415b81070211 0x1bbc35286a317be)))) (q (q (q (w 0x2ee45a287650ec2 0x1428d837f0213 0xd1c0918299073a 0x8144998311026a) (w 0x153c2878c18849f 0x1f5443887250a6e 0x76c3c1891f108e 0xb8c0028939032a)) (q (w 0x48c12787970936 0x4d410289330f0e 0x26ec60f424f8622 0x21c2127c205049e) (w 0xc6c127439d8a7e 0x15f42dc8d86849f 0x267c3a781db11fe 0x1e622fbc6171386))) (q (q (w 0xc6c12786199746 0x13b42fb424f8c22 0x194c3758bde8cdf 0x1324266851701f2) (w 0x28443cc465386fe 0x131409a46878d0e 0x1a8e5d188588d2b 0xb8c091800506fe)) (q (w 0xa6435646a78d0e 0x9bc37185a08d5b 0x1bd447a8737043e 0x193c26a843b08aa) (w 0x270c10fc6331742 0xa6435687590eca 0x1d0c2b784c5026a 0x228c353861905ae)))))))) (q (q (q (q (q (q (q (w 0x185c091824f101a 0xb8c002868710b2 0x9bc1a3869484df 0x9be34388590c32) (w 0x9be13789bb1a71 0x1d944e18595043d 0x1d0c30b86ad0eb2 0x87e1a3829905ae)) (q (w 0x19ec47a84d70d55 0x2e8c137445588aa 0x13565c0813484df 0x1cd226bca3b1841) (w 0x165616b87430696 0x173c212860309ad 0x143c073854f095e 0xa640dc87af0f66))) (q (q (w 0x1f8c42d8865000a 0x184441989bb05c6 0x9bc21384230246 0x135e1278805006e) (w 0x15745b885c31039 0x39c09f858b10b6 0x2d143c987b301f2 0x1f8c127880505ae)) (q (w 0x1428d89bb10ca 0x2154308812305c6 0x2dfa2d0c26f10ae 0x139424e8229055e) (w 0x175c53e800b1826 0x15745b885c3188a 0x9bc127812305ae 0x182c12788051a46)))) (q (q (q (w 0x139626b8855098a 0x186642a855d1a45 0x338447089850f65 0x30fc53e81130ebe) (w 0x2d842dc85c3188a 0x16841bd84e50c32 0xb8c3f18865000a 0x48c16b86111376)) (q (w 0x135c127880504de 0x13fc13a44e590ae 0x16f44c280c90f66 0x1d7c42d86a511c2) (w 0x29f461f89130eca 0x2d845c685b90bba 0x215c26b880504de 0xb8c00289bb10ca))) (q (q (w 0x139426281350532 0x16863058123049e 0xfc466e8cd51061 0x29f42dec5c308ee) (w 0x1ecc07384af09fe 0x157442d81b90f5e 0xb5c30885a10c06 0x26ec43284d7100a)) (q (w 0xa64171800504de 0x93c27284c5026a 0x2bc426444e58246 0x2ebc1fa86030993) (w 0x93c27284d705ae 0x100442945a18246 0x1ebc3d984c907f6 0x180c2ae885b0372))))) (q (q (q (q (w 0x4d414c84d7100a 0x2194091824f098a 0xb8c002826f1376 0x29f2264c5a109ca) (w 0x13245b085c317e6 0x132613784d709ca 0x132226bc1171519 0x2eb43c744c99422)) (q (w 0x14f45d344c98992 0x2ec1e344e587f6 0x34a4023846506a2 0xb5c24d8b7512b2) (w 0x16862ae824f0246 0x267230cc49d1ac5 0x19b4002837f0a36 0xcf44f385c5081e))) (q (q (w 0x13241d3803704de 0x103e2b081230c5e 0x26c5b084bb0b65 0x143c60c85c308fe) (w 0x93c07987db1052 0x9bc0ce876719ea 0x103448145b38992 0x2c0c207872506e6)) (q (w 0xb5c308831d10da 0x13241d3824f0246 0x1d9c3c184910ac2 0x9bc3ca819d032a) (w 0x93c3c4858b0992 0x273c2f6440d8f2e 0x2c0c60c85c319ba 0x20a43088491131a)))) (q (q (q (w 0x3cc09182d70b66 0x30640408a26881f 0x11fc248848b07c6 0x13b45b085ed15f6) (w 0x279c48085c504fe 0xdc079840f067a 0x1e0c0ce8767074e 0xdfc10f8135032a)) (q (w 0x167c2b7862f0f12 0x48c127826f0992 0x1e5c2b0840d0b5e 0x103e6c18c18881b) (w 0x279c2e180f31052 0xe9c01b81950f06 0x9bc5b885c50992 0x141bf821f026a))) (q (q (w 0x10343cd855d1862 0x93c091856f0f12 0x2ba206c4c90c5e 0x311430580770bbe) (w 0x48c16b855d16e2 0x87a2d9c26f049e 0x1409a85df86fe 0x203c1718687898a)) (q (w 0x132412781230ade 0x19442d986a78c5e 0x175c6a045b3881a 0x2dc42ae860b098a) (w 0x16cc353826f049e 0x15740fd45b3881a 0x2ee20fdc26f16e2 0xad400286dd11fe)))))) (q (q (q (q (q (w 0x4d40618299068e 0xb5c11481cf055e 0x2dc42ae84c90246 0x30e0d9800b04de) (w 0x30c0e7c4c503a5 0x73a061c24f03f6 0x108c2ae8335049e 0x18e45ea41cf884e)) (q (w 0xb5c62280c3039e 0x1574206824f0246 0x2932061c26f16e2 0x19640c441cf9476) (w 0x1fa400281570a72 0x2d9c47f83d31772 0x43415a82450dba 0xfc41e481b303a6))) (q (q (w 0x73c13188e3172e 0x131409a8299068e 0x48c16b80c30c16 0x13241d38037049e) (w 0x9bc5b8855d081a 0x31141ed87168187 0x15745b880c30006 0x9bc127812305ae)) (q (w 0x67426440c3881a 0x6743bd415784de 0x132413785b30186 0x62629c8aec8187) (w 0x11fc24588690d0e 0x15bc40781570ef6 0x1324137824f0246 0x55e061840d0c5e)))) (q (q (q (w 0x9bc5b885dd0c15 0x1032061c0c302ae 0x177c0024157898a 0x18bc091856f1862) (w 0x224c2ae8157026a 0x132412780c31016 0x17c422c8ac48187 0x2bb40c485c1120a)) (q (w 0x1b8c002826d0cda 0x9bc317856f043e 0xa64127880b0186 0x55e26483470246) (w 0xdec1bf8a3f0009 0x626264826f0246 0x10340c481570d29 0x3b6076813482af))) (q (q (w 0x1d9440987030379 0x1d0c5dc8939043e 0x16bc1a3862f05ae 0x9bc12781230ade) (w 0x6240ab80c30992 0x177a061c40d0d2a 0x16dc62d41578c5e 0x11fc5cd88af139e)) (q (w 0x186460c85c3108e 0x1e0c3b380f30886 0x184424d8195033a 0x48c12782d7098a) (w 0x30c264826f0c5e 0x181433741bd8ac2 0x5ec06b88e702da 0x2c3c32880ab084a))))) (q (q (q (q (w 0xd0c5c5848b0112 0x1eb44238bf3022e 0x87c0ed87890ed6 0xe9c01b856f1272) (w 0x65414c80c30c5e 0x9bc1d4826d033a 0x6240de8135068e 0x2ae091824f0992)) (q (w 0x6ec21a825708a9 0x259c1a188d50c9e 0x1bfc4238bf311fe 0x76c40987890dfa) (w 0x185c49c821f0156 0xa641a382e3000a 0x1d0c2b781bd026a 0x18bc091824f05ae))) (q (q (w 0x62406184c904de 0x2fcc2eb81ac8157 0x211c2ae8b710c16 0x24e410f81db101e) (w 0x93c2b784c5026a 0x1324137862f0246 0x5ee05581890186 0x8cc15289b9081d)) (q (w 0x354409a8b5f0b8a 0x1e6c10f855d16e2 0xdc2b7817b0f12 0x18bc091824f074e) (w 0x62406184c904de 0x1e92055c5af0156 0x5ee05580c39376 0x2dc40c4c9bb1165)))) (q (q (q (w 0x6ee13780ab0b86 0x2ac1278acb1165 0x18ec2248598837b 0x16841a881ad0936) (w 0xe9c01b826f0a8a 0x5ec305855d0992 0x113a0e7c1bd0376 0x36ac001800f098a)) (q (w 0x93c09182d7039e 0x6f42ae81bb02f6 0x2c745988c708377 0x2dc4305812b08c2) (w 0x2ac137824f0aba 0x2ac0dd84c50312 0x2ac0c4412b82f6 0x93c26283188313))) (q (q (w 0x6242ae812b02f6 0x674328877e8377 0x26ec0fd85dd180a 0x1324055860b098a) (w 0x36ac1378b7102f6 0x10b40c4855d0376 0x48c16b824f0256 0x2d9c01884a282f7)) (q (w 0x182c02385d70ace 0x15745b8817b0942 0x48c16b812b0312 0xe9c01b826f049e) (w 0x206419d812b8992 0x5ee4dd80ab049e 0x31c20c4c485083d 0x39c30c898d0b7a))))))) (q (q (q (q (q (q (w 0x9bc16b81950f8e 0x5ec30885610992 0x26ec09587a50246 0x106a055c0ab049e) (w 0x314a095c3f91476 0x277a0bdc4830bba 0x238c1d241bb8012 0x1b609182d700da)) (q (w 0x1c343858db50e25 0x4b45b085c500da 0x2ac097812305ae 0x6343de406d800a) (w 0x1b40dec859025b 0x5ec20f81bb0a1e 0xfc44dd866d0a86 0x127c253812b04c6))) (q (q (w 0xb5c301849d0936 0x182c50680ab0246 0x2afa036c611061a 0x1c2c3968713045e) (w 0x12c4586895102f7 0x5ec1e441cf87ca 0x27ec055417b87ca 0x6f40fdc611061a)) (q (w 0xf440bd801309fe 0xfc41fa83f9039e 0x184418680ab0246 0x4b20e7c06d1216) (w 0x35ba096c0ab09fe 0x216409680131376 0x2c341e88611061a 0xf540b48ab4843f)))) (q (q (q (w 0x65c3bc814d15ee 0x2ac09182d7043e 0xa9c00581cf0c16 0xf5c096801301c2) (w 0x18441868859141a 0x2aa10fcb0d07a2 0x2bdc4fd422f8336 0x3841538611061a)) (q (w 0x2ac5068b0d07ae 0x324400940bf817e 0x18640b487710132 0x63c4fd819913d2) (w 0x2ac11780bf07aa 0x384308830d0c16 0xb5c0058b0d07a2 0x5344fd400b8246))) (q (q (w 0x38410f800b0d3a 0x1b4308830d0156 0x11e4581400b839e 0x1864287877114fa) (w 0x27ec0cc870b01e6 0x184418680ab0336 0x2e8c005806d1216 0x11dc00740bf826a)) (q (w 0x3a10fc43f02d3 0xf4401f824f99ba 0x4b410f8415083a 0x2c05f88590e5a) (w 0xc34036890b039e 0x2e5d181350c22 0xfe458385db0155 0x1274411890b078e))))) (q (q (q (q (w 0xc3442c87eb181a 0xf44127406d8c22 0x1b42bf8603095a 0x10744b18168817f) (w 0x1b603680bf007e 0x98c39686031215 0x283409182d700da 0xf6413e406d981a)) (q (w 0x1cb41fc806c817f 0x184418680bf181a 0x1b609182d7141a 0x23c43b8847904e9) (w 0x66c4fd819901e6 0x1b4308830d0156 0x2fe1e6826280db 0x4d45d1800b00d9))) (q (q (w 0x175c3668a928017 0x182c2a3857d096e 0x1cb41e683c90116 0x2d8467c406d8156) (w 0x12d420183e108c2 0x29e407a86030936 0x1b66068a0d00da 0xb5c53c860304c5)) (q (w 0x2fc0368a0d0246 0x283409182d700da 0x283467c406d981a 0x7e44f381728117) (w 0x180c1f184470afe 0x7ec0798ab3096a 0x1b4001800d0116 0x12bc16480608117)))) (q (q (q (w 0x1862ae86110c16 0x2fe2e183511ab5 0x4b630384a90ac5 0x5a625a82c917a9) (w 0x2984030849d017d 0x5a2045c06d0116 0x279a05fc61106a2 0x340fd8173193a)) (q (w 0x3c22386030096 0x127405f8cf90952 0x2834045806d07fe 0x22443fe87f2817f) (w 0x3cc0fd880d110a 0x125405f84b50192 0xf9450680ab0246 0x2fe036808b0802))) (q (q (w 0x3cc50681fb19f1 0x15f20b4c0bf095e 0x2fc0b4855d00c2 0x2e8c036808b0096) (w 0x18622b845a8097 0x12e09a800b0095 0x6b411982c109b9 0x17142eb86cd16c6)) (q (w 0x2aa036c81f0aba 0x2fe4fd808b837a 0x4d40558af31746 0x11fc04d84ba82d3) (w 0x66430187710962 0x8bc53e85c316c2 0x2c9c0bd41cf8156 0x180c6bd857b183a)))))) (q (q (q (q (q (w 0x2adc04d84bb0962 0xb5c0cb877908fe 0x73c36485c310b2 0x2ac5798ba30fc2) (w 0x2dfa0e7c6110246 0x8b4153849f14ea 0x170c60e8d3f0e5a 0xb5c4068d650d92)) (q (w 0x1b20fdc55d0246 0x73c0fd8b710b86 0x2834305866d0c22 0x3cc27f850f1746) (w 0x4d402581690a22 0x3cc09a400b8016 0x1b600781ba8097 0x157400186791b55))) (q (q (w 0x1bb435d813281e7 0x2ac30c80be82d3 0x27ec0de41bb975a 0x6ee05581bb01be) (w 0x22a0dec013175a 0x12744c785dd16c2 0x1cc00483d9083e 0x182c1fa83f902f6)) (q (w 0xb5c5d6831d037a 0x184400582b10246 0x27aa045c0ab025e 0x15fc0f9820f16fa) (w 0x2eb418e808b1a92 0x4bc09182d7037a 0x184400582b10156 0x2eb4235408b971a)))) (q (q (q (w 0x182c308812305ae 0x2c15880ab025e 0x2ac27f80be837b 0xbc0dd83c6817f) (w 0x6f45d680bf095a 0x22c30181b1182a 0x337423b8d9e8117 0xb5c5d6831d07e2)) (q (w 0xac4055812f0246 0x22e04586110016 0x2fe256850f13f5 0x6c654f820f173d) (w 0x127c22180df13f5 0x83c039857f02f6 0xf4409580ab0246 0x22c5d686110362))) (q (q (w 0x4ae04583d1137a 0x22c05583d1017d 0x2fe0958603175a 0x4ae30b8c3d17bd) (w 0xf442ed80790311 0x2ac05f808b10b2 0xb5c41c40799666 0xac4055812f0246)) (q (w 0x2e8c5d680790016 0x22e5d6885480f3 0x216205fc18f0155 0x2ac5d18bad031a) (w 0x13943ea40bf817e 0x247c38541898936 0x62424d8ab301be 0x143c53e41b180f2))))) (q (q (q (q (w 0x2f2c38588cd0a9e 0x15743088465063a 0x1f6424d81890362 0x4bc09182d70f66) (w 0x6c600582b10156 0x23342a7850f0025 0x10c43298cf28377 0x16e40dd83c9084a)) (q (w 0x175c36641bb8936 0x6b42248b74837b 0x5446683511916 0x182c23281bd0376) (w 0x2c091849b0cf2 0x6c200acbcb0aba 0x2eb405f80ab0336 0x24f43ad8bbc835b))) (q (q (w 0x316455985170192 0x1e4091849b0312 0x1430b800b068e 0x26ec69c88590fd6) (w 0x6c40c4839c8363 0x2eb45d187eb0f7a 0x5402381ba8363 0x48c16b849b0312)) (q (w 0x345c596855d0016 0x1ef43f581b10aba 0xf1a00acbad10b2 0x2dd42a7831d1796) (w 0x17dc27681890c22 0x21641a38015000a 0x4bc16b87eb0f7a 0x2ac09182990562)))) (q (q (q (w 0x2eb400589bb1a72 0x6b45d181b10aba 0x8bc4484015817e 0x215a023c0151746) (w 0x5600a8047175a 0x11e31989271779 0x2fe06789f11219 0x11e067834d008d)) (q (w 0x23c0438ab518e1 0x279456b88291222 0x6643bf82930a32 0x77c06480cf0f8e) (w 0x2194342891d1032 0x230c17180050642 0x2c69c87fb111a 0x5408180791376))) (q (q (w 0xa02047c1230156 0x1d0c36a80fb134a 0x1fcc068810305ae 0x2e745d6885510be) (w 0x2c14c86b70dba 0x2ac00a812300f2 0x146c6da8665011e 0x546bc83850706)) (q (w 0x3ee09180ab011e 0x14414089a504a9 0x280a028c10300a6 0x14e0ed85b908a2) (w 0x1d8c4ea8c3f0c3a 0x1a4c38e803507d6 0x15bc36c86d50502 0x40c25b82d70e86))))))))) (q (q (q (q (q (q (q (q (w 0x10e46bc83850706 0x1c9c28d86170e9e 0x62606880cb0cca 0x6b61a58c930c65) (w 0x15bc0c480510265 0x1b5435b851b0206 0x1b740d682230d96 0xa6430b86650e9e)) (q (w 0x21546bc8383070a 0x3ec5d68db510be 0x1e405581230016 0x228a028c08f002a) (w 0x10ec4e140799746 0x94c47088f5165e 0x4ac374851f0a42 0xd1c56c8be1102a))) (q (q (w 0x40c16b874310b2 0x1e45d18bad0c2e 0x2ac0058015011e 0x14028856f0246) (w 0x2e5d18884800b 0x4d2002c2e30009 0x57c15b40158622 0x1461a482991386)) (q (w 0x153a03cca6b0f19 0x49c385408f8a0a 0x31ac65c40ab8242 0x2e1a07dc48307a6) (w 0x2b9c59341238a22 0x57e1ae8134824f 0x12b20c4c3310c59 0xd4425641b195a2)))) (q (q (q (w 0x42e08584068377 0x5020dec50f16e9 0x39c4c641cf822e 0x7ee14987b483e7) (w 0x135a107c5411a5d 0x16c41dc421f87de 0xd84048422f877a 0x93e2138829144e)) (q (w 0x95669686e10ab5 0xa1c1ef8a27077d 0x95e6008081154a 0x283a131c7d10269) (w 0x2cec274426f975a 0x143c2e784430a9e 0x6743d6876b01ce 0x1f341378789032a))) (q (q (w 0x109c2118bad100a 0x39c0ca87ac84eb 0x1e2213ecbad100a 0x4d213ec27d04de) (w 0x14d443f42af93ee 0xf844d842c1885a 0x136c29e8342861b 0x484186855a8623)) (q (w 0x202418889991756 0x1d5413a80051022 0x1292186c27d12b2 0x2e9c2ad8ab90182) (w 0xc443e689991756 0xc3461983d90abe 0x9d4002875512b2 0x205440140c184fa))))) (q (q (q (q (w 0x206c59d8b690f12 0x4d2186c5171016 0x240440142a7854e 0xd1c2a086551036) (w 0x1dac49787888623 0x2eb4402819d0336 0x1dac09b87888633 0xc442ad819d0336)) (q (w 0x502188c45908ce 0x15041878137061a 0x6740cd876b0f12 0x119c22c83190622) (w 0x13b426d83430a2a 0x15145d688051032 0x304405827d04ea 0x2d743b68146826f))) (q (q (w 0x1f340cd8789061e 0xc4609a8bad100a 0x15041d1830d09d1 0x6540ce87ad0ed6) (w 0x119c22c826f0f12 0x12bc24e849f0686 0x20643e68137096a 0x9f413a8bad100a)) (q (w 0x18641a141378182 0xc3619c80a684df 0xd0c514802b0a99 0x12d430c855b04aa) (w 0x1e241588265125e 0x6740cd83110ed6 0x201427684f30f5a 0x9f409b8275175a)))) (q (q (q (w 0xac18643199032 0x954158855b1452 0x24bc1888265096a 0x1e240ca87ad026e) (w 0x20140ce876b0336 0x29a12ac27d175a 0x59c11e818116aa 0x1a456f4167810e)) (q (w 0x59c0b5814d0ab6 0x6543d6892f010e 0x9f409b809b04aa 0x6743b5819b0f12) (w 0x9aa0b3cbad100a 0x351411985d304fe 0x240440d816718fa 0x26c18c87cd068e))) (q (q (w 0x4dc49782011006 0x1eb440c80c11016 0x1e2413e820d032a 0x20140ce876b0336) (w 0x2cea060c005175a 0x4d4187814101d2 0x6743b5827d0182 0x2eb4402819b0f12)) (q (w 0x20140ca87ad04de 0x30613e8275175a 0x197a09bc0eb1069 0x19fc2d541678742) (w 0x83618581348403 0x4d211eca310269 0x70409a425586ce 0x9be18981348383)))))) (q (q (q (q (q (w 0x4d213ac2d10269 0xb3c09a41cd839a 0x9fe17d813484fb 0x4d2167c34f0269) (w 0xb4c09a42d186b6 0xb5616a813485a7 0x4d207bc2b101ed 0x37409a40ef81de)) (q (w 0x36606c813481bb 0x4d2070c0e10269 0xb2409a40f581ea 0xbee18481348593) (w 0x4d20e3c1c70269 0xbe409a42f785ee 0xa8e151813485f3 0x4d2152c2a50269))) (q (q (w 0x72409a430986aa 0x7460e881348393 0xc8a185c2b1064d 0xac418e430d8562) (w 0xc4e158831e8623 0xdc20e9c2b103a5 0xb1c09a43198562 0xc761b58134858f)) (q (w 0x4d218fc9150269 0x25f409a432393ea 0xcc64f38134864f 0x4d219ac4c70269) (w 0x28f409a43399256 0xd0e52181348677 0x4d21a7c9f30269 0x234c09a435586ae)))) (q (q (q (w 0xd6e525813486af 0xdda1aeca410269 0x23a409a43678562 0xdc63c8813486d7) (w 0x4d21bbc7d30269 0x2b0c09a439d8eba 0xee654581348747 0x4d21dfc7e10269)) (q (w 0x2c6409a43d59216 0x10063eb813487b3 0x4d2201c6e50269 0xac45fc440d979e) (w 0x10d657e8134881f 0x4d2224cbef0269 0x254409a40e981d2 0xdbe158836e889f))) (q (q (w 0x4d222acc8d0269 0x1b4c09a4459929a 0x396072813488b7 0x4d2232cc810269) (w 0xac405a446b99d6 0x11e6158895e816b 0x4d2165c2cb0269 0xda409a44858ad6)) (q (w 0x12562f2813486d3 0x2e42250ca570269 0xac40ec44a38562 0x129e158899083b3) (w 0xcba254c2b10fe1 0xac4403432f8562 0x131658681348963 0x4d2263c94f0269))))) (q (q (q (q (w 0x2d7c09a40498092 0xcde15883368993 0x4d226bc2b111d9 0x36cc09a44dd8c52) (w 0x13a66d0813489cb 0x4d228cc2b11b71 0x318409a4541985e 0x153651b81348a8f)) (q (w 0x20922adcbd70269 0xdcc09a45638562 0x159e50b813486e7 0x4d2158c2b11aad) (w 0x207c09a456b9692 0x4b609681348b43 0x2ba09aca730269 0x6d415e45ab8916))) (q (q (w 0x49408f8712836b 0x5a60b482de8b5f 0xb4a2d8c61712fd 0x6ea184c2a50612) (w 0x8406241bb8936 0x2e607580b88043 0x8de4b388e1046d 0x129a2d9cba310f1)) (q (w 0x16f624d8999005e 0xfdc4838a45001d 0x241c6a780128ba7 0x16ca05bcc25016e) (w 0x14b42de893b086a 0x46c2e940b7816e 0x36c50e84ad078e 0x309424d812f0e46)))) (q (q (q (w 0x2dc2468576886b 0x2de24d84af086a 0x13dc0098121120d 0x325a21ac0b70a02) (w 0xb6e255841705b6 0x126c16d89090855 0x2dc49d87f707de 0x14a45d1848d086a)) (q (w 0x2dc27b85010866 0x1fe460484c0816f 0x196a16dc8ff11ba 0x21621f7c6270a6a) (w 0x25745434417816e 0x4fa219c2290efa 0x24e221ac0650236 0x66c3cb453583c2))) (q (q (w 0x224429a883f13ae 0x19dc341889d1136 0x182c002889505c6 0x16f64058bad10ae) (w 0x174e44a80051131 0x19fc11783631259 0xd8e4d48898845f 0x183a2edc49f1565)) (q (w 0x16f444c45dd8cee 0x1a5444c436386c6 0xa9c174436386c6 0x305c5a8874c85d3) (w 0x10fc28a45bd97a6 0x110422b806c8bbf 0x180c1eb85650836 0x2f4c60b8b51093a))))))) (q (q (q (q (q (q (w 0x1941e444418b7a 0x128a2dec41f082a 0xf241e6841b00f6 0xf5c19d8bd3182e) (w 0x218a19dc4411a96 0xfdc08544a3832a 0x2f2420d84db09c2 0x10fc19d8065001e)) (q (w 0x352c2de8477145a 0x305c1eb8bd30882 0x110653485148677 0x182c3e281930ef9) (w 0x1f122dec4910bc2 0x18443d185e5831e 0xcec2de8b990426 0x1de40c587988b7b))) (q (q (w 0x123419d85bd0f7a 0x2e4c011807d0922 0x124423b8441093a 0x106c20a843f091a) (w 0x110221fc33b07ae 0x2eec1eb8bbf112e 0x123459c85568b7b 0x14645c945f78d12)) (q (w 0x1ce1eb80730046 0x212a28cc21103a5 0x232c30b80470252 0xfbc3d188c90f8a) (w 0x167c2ec85e10c16 0xb0c20f856d1332 0xcec1eb8023005a 0x129c26543ef9866)))) (q (q (q (w 0x126c619833b07de 0x32e40d9896c87df 0x189c29f80288c4f 0x16f426d85151972) (w 0x3ec0e94029816e 0x32e417186111a3e 0x1f1401488a681f7 0x9407d87a31192)) (q (w 0x14542ef8cb9083e 0xfd42de83ef09b6 0x10fc19d83d7016e 0x108c58e8406804b) (w 0x1d642cf8c7e8053 0x349c10886a50bda 0x17dc5f3886303a6 0x10440398d6f08c2))) (q (q (w 0x13b41eb8cbf080e 0xcec3d18025087e 0x3ee46481b30f8a 0x137c5c98d6916fd) (w 0xfc45db8441093a 0x9421f802901f6 0x2f9c28c85ec8053 0x2b740168461197e)) (q (w 0x1e142d18ad3016a 0x10fc1eb8029112e 0x9444c833b0f46 0x17dc0c688628053) (w 0x2e5c62a84071ade 0xf5c3d187c50052 0xa6012843f0676 0x35bc2d186770bd1))))) (q (q (q (q (w 0x101c20884611746 0x940148005197e 0x1452012c3d7087e 0x180c0338a5d0ea6) (w 0xcdc5c987850562 0xf5c012800309ae 0x34a407b40038676 0x12b425a8603093e)) (q (w 0xe19d83d70006 0x29740338bc7001d 0x180c24e840f0796 0x305c25689290a9e) (w 0x1062012c00307ae 0x1b420783cb08ee 0xa61eb8c17093e 0xb6007847716ad))) (q (q (w 0x1f4109861310f1 0x26d42b284910bc2 0xf241e6841b082a 0x305c0148b9301be) (w 0x143c27f802d0676 0xa61eb8003004a 0x13fc01480730585 0xe1eb8003004a)) (q (w 0x1b4016846b0855 0x26345c986190c06 0xc2628c170096 0x1234220402587ae) (w 0x10ac1e58415095a 0x131460b83c9084a 0xa601283d70006 0xb601684831835)))) (q (q (q (w 0x1ce235860307a9 0x1cc1eb802d0051 0x10b408540298006 0x10c45d4855d09c2) (w 0x136c2628c1700e6 0x12741eb8003095a 0x8fc3d1402d8052 0xec0c040b58f8a)) (q (w 0x136c016841b007a 0x10c424e84ad09c2 0x131460b80730052 0x2d2016c3d70006) (w 0x159416485e10c26 0x2e4c60d802d136a 0xa427d849d0862 0xc262802500e6))) (q (q (w 0xe19d83d7182e 0x9624f849d00d9 0x30e445b8da70071 0x23fc46e851b0206) (w 0xb63398b128053 0xe60ed81e1196d 0xee31e8cfd06a9 0x17d2036c3af04cd)) (q (w 0x1ce47f88dd0a36 0x317a07dc35115a1 0x19c44e3410b891a 0x12f408183868423) (w 0x23d430e84970df2 0x99e0448b148427 0x2c12158c20d039d 0x141409a42c38a1e)))))) (q (q (q (q (q (w 0xf265d18816866f 0x203440b89bb0181 0x3bc0b940c18792 0x140c55543c98102) (w 0x14c468c43d78d02 0x222c5b6889887df 0xc5618a80c087eb 0x101e6958bad1115)) (q (w 0x103e3b4800518e5 0x103a208c3171859 0x251c2c4850709f2 0x1da20e2c1c50182) (w 0xa3c0d284110e8e 0x2b2c69583d70d02 0xf5c6958407038a 0x7160c687c4834b))) (q (q (w 0xf5e03a80771595 0x237c47f8cb512e9 0x17c43c4407870a 0x95a207c0c100d6) (w 0xa6c195425781e2 0x1e603c80c08537 0x302195ca070c69 0x3044021441188b6)) (q (w 0xd8c07682b08087 0x87610e80c08563 0x30220cc15f05a9 0x181c13e41c98392) (w 0x3641538274887f 0x44408d887881b3 0x10421f84cc8883 0x1da221fc11b0286)))) (q (q (q (w 0x27e40c3445b88fe 0x12dc010812713fe 0x264167815f0562 0x1f12167c7f7018a) (w 0x28d2230c15f0326 0x11843be82cf08da 0x1f14488861709e6 0xd7c0af82d11192)) (q (w 0x146c2a287f7067a 0x1282158c8cb0562 0x227a167c20d14b2 0xac445344618676) (w 0x3144888a1a8563 0x8f4168820d14b2 0x832235c673041b 0x11ac158420d8d0a))) (q (q (w 0x836106823d059e 0x2ef2031c0630181 0x8f64b388e10656 0xac6421833b1079) (w 0x302167cca30e8d 0x13f400742198432 0x25ec060432b8a1a 0x294c22b85f088d7)) (q (w 0x19cc5da85c11652 0x8ae17f822a8907 0x61c0c180951989 0x2b4c53b8644897b) (w 0x7600e85b4899b 0xbe408a80ed0281 0x137e01f864089b7 0x13863b3819b0ef1))))) (q (q (q (q (w 0x13e60cb819d0f31 0x26412d839d014d 0x322417583d90fbe 0x29e1ad81cd0102) (w 0x259452a41cd81de 0xcc4043872d0646 0x32241cd80ef01ba 0xabc19382ef06ae)) (q (w 0x96e15187eb114e 0x2a2452a8a710645 0x11541988403010e 0xbbc1ab8c8901de) (w 0xdc3d182af064e 0xe9c151825b0336 0x136c27c84e102ba 0x1154053872484b7))) (q (q (w 0xde0ae82a3006e 0x66c3f581cd18f1 0x96c092811f006e 0xe9c15184f909c2) (w 0x20457c403789b6 0x28ac64d40a78132 0xa8c1ec40a7814e 0x73451587f6839b)) (q (w 0x250a053c037014e 0x1154392835b06e2 0x143ce8125023e 0x57426d82a30f46) (w 0x65c515877c839b 0xde01b80a7039a 0xde01b804b064d 0x31dc65080890c81)))) (q (q (q (w 0x2542618c89148e 0x1e8a053c4930fee 0x18440e6c7c5031a 0x73201bc4db006e) (w 0x96e01b827f09b6 0xdc13f84db0f45 0x291c12a83c8855f 0x137c43c4255897a)) (q (w 0x22458a83310792 0x34c464f82551942 0x95624982a305e6 0x2ad40bc8c9f02e1) (w 0xcc4043828b0986 0x5c6249839f1912 0x5c41e48c9b04a9 0x2be40448ca082f3))) (q (q (w 0x124c19881850132 0x326c6a28126830b 0x327c6508d310136 0x5ba12ac4930a12) (w 0x5e406ec14d01ba 0x1df40b8818504aa 0x65c12d803704fe 0x9fc3fb4171855e)) (q (w 0x66c453803702e2 0xde01b827f055e 0x13d20b8ca6b0181 0x19c42954179886e) (w 0xf1c5d187f6830b 0x1a140cd87d884ab 0xf1c12a872d0c16 0xf1c50e83c70fee)))))))) (q (q (q (q (q (q (q (w 0x96e690870c84ab 0x21e2157cba30e59 0x26ec3b44327975a 0x10ac21884250e1a) (w 0xab41a9425b84b6 0xd4e29e83fc855b 0x13821abc1290b5d 0x14627435b89f2)) (q (w 0xe766578cec86e3 0x173a118c2310711 0x4e42b3438981e2 0xf1e2118d828273) (w 0xb20fdc48b03f5 0x1c093402d872e 0xe5e2c78696824f 0x23d205dc0bd0175))) (q (q (w 0x163c55d40bd8b22 0x58e41681628793 0x8211bc347046d 0xe6c196402182be) (w 0x94630b8250865b 0xea1cdc4930aad 0x6dc0d0403b8c7e 0xece1d98a488343)) (q (w 0x184c18dc31b0181 0xa0e14180c087fb 0x302142c2850181 0x70406041c38386) (w 0xa3614680c08383 0x302147c28f0181 0xc5c0604305860a 0xbf617e80c0862f)))) (q (q (q (w 0x30217dc2fb0181 0x9e406042918522 0x9de13b80c084f3 0x30203ac0750181) (w 0x1bc060407b80f6 0x1ae03580c080df 0x30202fc05f0181 0x71c060406780ce)) (q (w 0xc0e18180c0838f 0x30217bc2f70181 0x7ac06041e983d2 0x7b60f680c083d7) (w 0x3020f8c1f10181 0x82c06041cb8396 0x7be0f780c08417 0x30200ac0150181))) (q (q (w 0x86c0604215842a 0x30610b80c08437 0x7fa0fec20503f9 0x8140ea41ff840a) (w 0x74e10281d283ab 0xc9210bc2050529 0x81403e4295840a 0x1fe102807e80fb)) (q (w 0xc32185c2050615 0x814188430d840a 0x81610283128623 0xbb2189c1c90ad1) (w 0x1c541ab8c89060a 0x1a9415a894b052e 0xd1c30b86330eb2 0x1a14336870b0e22))))) (q (q (q (q (w 0x12dc189860b04b6 0x6cc2b282450b3e 0x9541e688790ad2 0x1d541648610856b) (w 0x15a412282b503a6 0x9541e688790aca 0x15a412281d2856b 0x7c42bf42458aca)) (q (w 0x216c19d88548593 0xd5e5158598864b 0x82e43c820b0c21 0x7f2201c31510e9) (w 0xc6c515443784be 0x96c31782550b32 0x287421884250796 0x1bea22ac12f10f2))) (q (q (w 0x95413784bd848a 0x21e40028721079a 0xd24480445588aa 0x95422a835689b7) (w 0x10941e5825b0c5e 0x4bc43c8a1d0862 0x1a140cd870a86af 0x3dc553872d0c16)) (q (w 0x1c9424d82550eaa 0x115643c842586ae 0x6ae2b481ab0569 0xad614782fd0779) (w 0x137e34283170c19 0x1c42193c3270e15 0x1c54270cdb505c6 0xc9c1ab8725060a)))) (q (q (q (w 0x1c4c12d85b30e5a 0x1c8425e861108aa 0x21e41e68255000a 0x1f459c839a864f) (w 0x123400a841f082a 0xc9c1ab82551456 0x1c2a03ec683000a 0x1c9412d8bad09c2)) (q (w 0x54309439b86ae 0x1a0c03e87050b12 0x1c84193839b0e5a 0xcd203ec4b7000a) (w 0xcd603e8715064e 0x8b419181ff0415 0x195c316818905d6 0x6bc1e584310c12))) (q (q (w 0x9fc19a86850cda 0xf3403e87150546 0x21e4002825b0c5e 0x54308407d864e) (w 0xf3412a81aa8313 0xaba0d5c07d0e26 0xd5c39281ab05ce 0x1f6193887900fa)) (q (w 0x293a0d5c02b186d 0x82e04081af8522 0x344099801b0571 0x9561818c3a8037) (w 0x20c141806b015d 0x96e0f7807c8107 0x219213fc2910b55 0xeda157cbad1376)))))) (q (q (q (q (q (w 0x284442e42eb85f6 0x8ca191c0050f3a 0x25c219ac28504f2 0x50c5a383f703de) (w 0xe6e181807b023a 0x15b21dbc1f10435 0x17ca1e5c5a507ba 0x121c2d2828f0d12)) (q (w 0x9ee13d8d70879b 0x106220ac0f11935 0x150425944198096 0x1156011807e8863) (w 0x1f2049c06f0125 0x12f662681450232 0x12f625e8c7700f9 0x1f2270c0d700f9))) (q (q (w 0x365a27ac0f101be 0x300c27044f980c6 0x138608e81450282 0x2e1a27dc0db00f9) (w 0x43403e45079802 0x3c410341138226 0x142618d8610840f 0x145628783dd0969)) (q (w 0x284a28cc1c70a8d 0x10120e5c55d0396 0x1016211844309ae 0x512295c3e10ea9) (w 0x365a29fc063062a 0x13e22a3c2ff1806 0x347c0e944f9862a 0x86c15483348acf)))) (q (q (q (w 0x26f212ac30304aa 0xf841a143d387a6 0x15b624d8b5287c3 0x2d4c020c04113b1) (w 0x1022bfc0050936 0x72413a4041807a 0x163e18783bf054e 0x2acc031849f00f9)) (q (w 0xbbc2bc821a8b23 0x7a411942ef85e2 0xa16142821c8af3 0x5340a78ce500f9) (w 0x11822ccc183030e 0x142400288a10b0e 0x1445085091b12 0x464087807c88c3))) (q (q (w 0x46623088a6821f 0x19a2230c0750279 0x17c58d45a58682 0x1f414180870b57) (w 0xaf22d7c655148e 0x297c32145b393e2 0x8722dac5d90b8a 0x7ac01f82330382)) (q (w 0x173e1cc89e28b7b 0xb432e85c103fd 0x8ac08e88c10c02 0x1ec6cb402d8726) (w 0x17660f68c9c8457 0x175448d82170bdd 0xc601881d2842f 0x17046b589cb13a1))))) (q (q (q (q (w 0x16f62de82148bbf 0x4c007800900f9 0x2414009c47b0013 0x1704292828f1542) (w 0x1c00683268bc3 0x17de2e489048beb 0x182615580f7180d 0xb322fac0110be9)) (q (w 0xd9c2ea42cd8716 0x221b3c3bb0bde 0x332c2a9847b09ee 0x288c004438b8aae) (w 0x222a9cc4b044e 0x5da2eac2270a62 0x180c19382f301e2 0x28404e85fd0c0a))) (q (q (w 0x17140fb826b04d2 0xe442fa865516ee 0x261c2ea8556813b 0x18c03783268143) (w 0xbbc0e1825a82ef 0x96e06484608387 0x16f410e806f00f9 0x35fc072830904f2)) (q (w 0x3660e4830f01b2 0x19c4108865f0011 0x84604d800881cb 0x52c30d829f0da1) (w 0x9cc36d86bf0446 0x16941cb82368297 0x3674107800884d3 0x9ce0e08284841f)))) (q (q (q (w 0x2e1448285390011 0x171c0628c630b92 0x3160af835f0ce6 0x5da142c1190f31) (w 0x2ba086c147021a 0x86a141c0870506 0x16b210dc27903da 0xafc4918aef066a)) (q (w 0x19c429285c10a66 0x3bc52882d2853f 0xafe15289b881df 0x10da177ca250979) (w 0x2a3a184cc690c4a 0x45410743358682 0x10de1a386ac841f 0x19c429287ab0011))) (q (q (w 0x10fc26a44618b82 0x10fe22480ed0c7a 0xc9a25ec4fd0011 0x17c035816d029a) (w 0xa44410850f0112 0x1f404485aa864f 0x30226ac2570012 0x3403e44fd8392)) (q (w 0x9fa003c011000e 0x1ecc3b8800d8112 0x9fe07882868023 0x88611083c91189) (w 0x110a143c0eb06ad 0x26fa1abc49b01da 0x36540bb43c980f6 0x2b212ac1f104aa))))))) (q (q (q (w 0xa44056c8210422 0x8ba2d6c0750423 0x2218ac007062a 0xa4441080ad08fe) (w 0x134e26986f08beb 0xe5a30dc14f0085 0x1e8a1cbcb9d1092 0x15e230ec3050606)) (q (w 0xbb417882350552 0x21c63e85988af3 0x952313c0070102 0x16b43be4255800e) (w 0x1df22d6c46d08e6 0x84656e87e50422 0x17f42e5843d0011 0x1e8a21ec5f30bd6))) (q (q (w 0x26ec5e186298336 0x18e60ca87c48c5b 0x126c06d886b00f9 0x18f631686388c77) (w 0x2ee004855f0175 0x15b45cd8bbf17e2 0x126c25384d701ee 0x126c4ac802f0a12)) (w 0x13b4316863d000a 0xc5b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(1,1876169),(2,2040039),(3,163),(4,14631420108),(5,136902620217416),(6,923324245005631528),(7,119860593524871),(8,61964532417498786050572304),(9,123709689569484),(10,136901613223976),(12,1033125766064871907334),(13,93097618525725993520513029),(14,1365185175439756402694),(16,62871669760841433385934900),(18,14161658060),(20,1022576859423557065249462099972),(22,633902377068084380397011517481),(23,14765670533),(24,887303695665373225),(25,8449347462419258081413),(27,12281454644),(28,9150657026126594252839),(29,76472712488368409553420340),(32,14429528199),(33,855775748757307536),(35,37783433354930146722947097),(36,127008962437172),(37,10537312308),(38,5152286701149666038388835004514439),(40,940927521831035315783253532701),(41,69823362190001982730264615),(43,1117002668414541833),(45,17613731421256547063769279142847102980),(47,79723788034088),(48,127008761323727),(49,84121834545192),(51,110510113611816),(53,79723788017704),(54,76775497444670171669586105),(55,84121834528808),(57,15237582622516415488022),(58,84122371432488),(60,1121479873723170840),(61,110511187370024),(62,9798992004),(63,7379382251952721133609),(65,936843839980740648),(66,8707854109071897665669),(69,136902620020800),(71,15100780691),(73,101165338501160),(75,71938096854073946101915783),(78,42539981658873454058127188938500317237),(80,140752589553857),(81,8191282194922742087814),(83,614086268352128003419696930951),(85,968379483135443008),(86,8043717261627418091656),(89,1270064574820999191),(90,136354475507864),(91,15101255881),(92,125908846583941),(93,69521647311525972374888595),(94,33551455035463848864268334),(95,37780887443024900887068680),(96,792724804889280552),(97,136899399221272),(98,77076437460848884871086132),(108,8449338455220539523112),(110,990895282651815988),(112,10000425012),(114,140202833707198),(116,828746453807570996),(118,10268876852),(119,8117414167029220417588),(121,69823915655414177192132741),(122,10000310324),(123,5756068780064155664437),(125,8043721781722605985924),(126,465523892125557326400481637227177852452868),(127,10330505474288394600455),(128,12618036868861837647879),(132,1416267477408951249535312181486815401545711640),(133,123709957939357),(134,6789090952891163123752),(135,100615582834820),(137,10268893316),(140,15033639008),(145,139101711081605),(147,936850986806395013),(149,38388006954214600514904086),(150,8744788131264694026292),(154,120960373202996),(155,123708816695429),(156,689133765310586932),(165,312047864740300751804156605257785244309436035540074512),(170,118210050556051),(171,38388006918185803495940137),(172,1013411082101039257),(173,1013423726082072711),(175,106115556941876),(177,58337644395335181254402189),(179,140754602909879),(180,16624574865259053319356424),(184,16711606312),(186,8117427683325660815508),(187,689131016530862120),(188,262472305979671135590703185948),(189,38386002167939151762148302034351611929),(194,1148541614803312848),(196,16710533160),(208,51509734987502575441508606129801043986),(209,1040449724912705683),(210,16980385985),(211,548888),(212,30226798351064124178899015),(213,1130524462682316933),(214,114859316620756203868667949),(215,1013389640147730472),(216,8412706204992325353604),(218,11363464594522804396052),(221,1031445275578392782),(222,118211258908829),(223,589385676195812714953657517110199597547526),(224,95118829191208),(225,455617249196583936362812604456),(226,136349911359513),(227,90718635196456),(228,125905154768936),(229,127008962027560),(230,136349912072257),(231,118209849270420),(232,125905155432500),(233,774709854475821097),(234,1026915284114505769),(235,15101255833),(236,1139537709519003701),(239,21103644608690191010825628886476464148),(241,4686022490505305563183),(243,10847144907794660253702),(244,100617059360808),(245,96218475716648),(246,127005338427432),(247,100616522227752),(248,127005875298344),(249,112713432015001),(250,8117436684477937197204),(253,923344037020311688),(254,819750800901324841),(255,1035923583015108649),(256,139102986444973),(257,1035927981531652233),(258,9150449853405432553513),(259,999917325649158293),(261,8301741978034516303912),(262,12953264180),(263,77076548127799228436258961),(264,9150566955790159380496),(265,19184919452284423765732367536347693461026026544252730653130777),(266,828759099600830504),(267,2854841154338334020475166817121331364936941609),(268,828753601908244520),(269,1040432680737505320),(270,828759099466383400),(271,118211393167513),(272,7707625164623922361790234163109941),(273,1769972931565568044),(275,17181712603),(277,968384433152532520),(279,139101174431906),(280,8080543201829485658269),(281,102266259734690),(283,15385147566805177770004),(285,2576175537922622588514282166984740),(286,126038264890353077132386357),(287,136354474467353),(290,8449626707035758698537),(293,138554371768461),(295,8080543185334462185604),(296,115464222261430136812830767),(298,69823399011459476964679720),(299,7933027803180045574277),(300,1720444885033271343),(301,6789090952341205876757),(302,105016045478050),(305,123709487816756),(306,999920074092650643),(307,936861434180247697),(308,69292256571961900360634815544434196500),(311,136901614051380),(313,828757448319205416),(314,828760198978109492),(315,97318524297256),(316,11879702568),(317,544756488549360163585615036551),(318,846777896961998900),(319,1031445275376590981),(320,119998505593084561550655492),(321,7674624743720103247912),(322,15033171992),(323,84122639941766),(324,106115355779234),(326,106114751537192),(327,12953460776),(328,11879456808),(330,9150449853405433364521),(333,130870721258093759498199066),(335,1148544913673306152),(336,1148557008704118946),(337,12282388532),(338,12550823988),(339,12013690932),(342,139101174456467),(343,16711123008),(344,819739251532431414),(345,11363464595622852853780),(346,1153027620231110696),(351,1017933926738911284),(352,1148544363515273416),(353,923341288241266833),(354,12986944728738600427593),(355,103916265316404),(356,1040455772025577512),(357,633901773380099974109601497140),(358,8486515704233505439944),(359,139102919393344),(360,106115557072948),(361,846774597487591476),(362,846777896022474804),(364,3449161),(365,124830113842981351662739478),(369,2089209),(370,137454121574547),(371,1026874047126208537),(372,707147614802567220),(373,77378373754336014173110312),(375,7010591510956648611986),(378,106115288719412),(379,101717106917416),(380,101717107744820),(381,106115287646248),(382,106115288719400),(384,869295895434543239),(385,101717107744808),(386,136901614297128),(388,9408879935012694573097),(389,9150449853403419287593),(390,9150418326556760252457),(391,101715093651496),(392,7084382990301290471465),(393,1031448572635545640),(394,139101174177832),(395,136902151184424),(396,9298023808194401632309),(397,136901614051368),(398,139100905775156),(399,120960373170228),(400,38386973832963681350492182),(401,136896043286552),(402,864775247806136384),(403,7563872216736005005352),(405,139103053660295),(406,7600900832114504810640),(407,623988277804234892915739033653),(408,851275997957562420),(409,8301967167362673287304),(410,1711436584052023349),(411,123709152272436),(412,140200014716980),(413,15369576601),(415,1148544911525994658),(417,118210654576692),(423,828760199582089268),(424,125908712800453),(425,14430101639),(426,1139514621251829812),(427,118211258556468),(428,9445872497402972487837),(429,123155504037953),(430,1022418281489924148),(431,139101174472756),(433,14362550358),(434,139101174251677),(435,2854841154172180521002052333012859631919398965),(436,9445872497402972487732),(437,118208037281844),(439,864795044049289269),(440,1121518367436030152),(441,103365100068916),(443,8117297059693469925428),(444,26296424243129542303227924),(446,14905541226988472623148),(448,126457260597391),(452,119860593139845),(453,17181712606),(454,1148524020670759074),(455,69822587354720235020370070),(459,51177813408813617934255669873480155177),(461,74961333821382844891734056),(462,1139536613296578748),(465,140204712501300),(466,76774980764688875326193806),(473,623991603678498999639901225117),(475,8523224525002375233576),(476,68916889231292180689297460),(479,125357748543540),(480,8376949633909195151592244694401028),(481,125908243038405),(482,8818584112559428124822),(483,127008962724045),(484,112713431982120),(485,15369609380),(486,1031448023484866600),(489,125907840344200),(490,115462210887732),(491,1139536060319146121),(492,6789203555527171481652),(496,1031442522436575284),(497,1026932878649892996),(503,1153045214430617745),(506,103372308125991632708026390),(510,140754199715880),(512,9408978994413287260212),(513,633902376256351068415522447400),(514,569515894240870594043536670773),(515,15237582629110666403887),(518,8117436673482283974708),(519,1116972981668618280),(520,1031427681042202664),(521,1143997876692328513),(522,1116993323439153301),(523,968384433688936512),(524,869295894159401012),(528,15053020595190753755202),(530,9187446902900583858229),(532,1148544912331382946),(533,932334193106534532),(535,1148556458747240655),(536,8117450199125244149812),(537,74960522038528517447155728),(538,968384431072116871),(539,130870831952070099880812585),(540,114860939934234693262360653),(542,77380513783836690148098223),(543,9482765982802283536436),(544,1117010915356762244),(545,14094540948),(548,120960708714548),(550,14093884498192760496175),(551,896305396288897076),(554,7379382258549992243241),(556,846777895552704564),(557,1117012568382734481),(558,932341889620869256),(560,1148544913942257870),(562,139100570230836),(564,77077433585028865186873501),(565,869295894293446696),(570,123709823770825),(572,619038332069011620116506787893),(574,139103120875677),(576,140752589529289),(577,77077544427636639535734946),(578,1062975421308510260),(580,8302025709209892561029),(586,125906430500916),(588,11437553313092724973609),(592,1013416031379800116),(593,136352327540765),(594,1017935026518900883),(595,5756068781163868618805),(596,614079015092353715025350918197),(600,386275680263920817619081814069),(605,68916446482412814499717262),(606,139103053660364),(609,936843840786145422),(610,13154541620),(611,103366442246196),(612,125909249400884),(614,9445872512798283079868),(615,8191322727319388422278),(617,14500127188533453094978),(618,4422097670080016066441449600852008),(619,702645114753835061),(620,129661795582611912733114394),(621,314474552489432276284576555037),(622,1031425481684066356),(623,16711688232),(624,7932928714642394652804),(625,1144037459110666265),(626,123709756219444),(628,138548733771828),(629,1126023616599310493),(634,10537312390),(636,968380033025499176),(637,84122639843460),(638,8449401510561984184360),(643,113263187828869),(644,16711360552),(645,1540284404982276118),(649,1540300897656692758),(650,125907839983764),(652,824242853374230568),(654,12987079838376689000521),(658,140203236532443),(661,125908510998661),(666,314474552710815711071929016361),(669,1148554259388358860),(671,869278850789466152),(672,950360687451996212),(675,968380035038912647),(678,138546787024920),(679,14765236371),(681,17181712599),(682,9445809456357461180636),(685,824242854515867700),(687,15436906723),(689,614076294640194094596921368629),(691,628943060755671405290886438953),(693,1013422629590343732),(694,1035946125218201734),(698,6936898554770341732061924385153049),(699,123709488234653),(700,57430765657761813230886952),(703,1121514518138241161),(705,269902968640626434001976442908),(711,7379386761600534216744),(712,68916151104795462822035496),(713,136354474762265),(714,2535563662182935433296210846433284),(715,12987079838376689066064),(716,67102393526068135712702596),(717,15237474523479968129046),(718,69521167673658755832266900),(720,127008962355252),(722,1387177408666705940),(723,16711606324),(725,792713258406567976),(726,614084151735684356859524358184),(727,549700691776408438836449804328),(728,38388006895661207953580057),(729,18135842811234582790307848),(730,633901773896653850216989466786),(731,76171108312835801694470319),(733,14093884496543895789647),(734,460569311695856328558663598120),(735,1648378493358686254),(739,1153061706232570032),(743,140203236507841),(744,11363757335096324431892),(745,14362132566),(746,140752589676748),(748,127008761045032),(749,1026930676136566916),(750,139104932274228),(751,77380661425344374216720546),(752,9445881510652963987496),(754,136349911621657),(755,4612122919274396909628),(762,981871040161447976),(763,1153061706098147503),(765,1878068121400131634),(772,61964200569810828307497013),(775,140754199715892),(780,14698127508),(781,7010605012959706136720),(782,101717106819096),(783,15385156547615750807578),(784,1148557008100360354),(786,140203236565127),(787,9408839363030877872269),(788,136349643186241),(790,76472490627477285915500584),(792,9334921800491338252450),(796,136349911621697),(797,1040449721691447428),(803,1139548160517439645),(806,115465919361883271307444302),(808,936832844864520327),(810,12282208403),(811,1157563659545428159),(816,1153061706232332450),(817,77078245336349749439611014),(818,124830113842983000930181145),(821,2072801),(826,1148541614803255489),(829,4095636594410358423596),(838,990902429812990100),(839,999903581418209427),(840,14499438108649850052614),(841,1787965337157812228),(842,16711360564),(844,1823994134176776196),(845,15089733919008555704326),(847,15385147558008749203476),(848,314467903397401868480129982505),(849,136902083346496),(850,3547445),(852,262474118076930293647676858374),(856,3350805),(857,110513871790215),(858,140202833838225),(861,3514649),(862,3547417),(864,3350811),(865,3318049),(866,421971238626495623837783361260723659489286),(867,2072672),(871,3350823),(874,1783483730447679532),(875,1819512527466643500),(876,1842030525603495980),(879,8117414164280441471109),(880,120958896808083),(883,7674638263315883761806),(885,3137847),(887,3547447),(889,14794766178158820032578),(890,14942340130748496445506),(897,3547457),(900,122060556394658),(903,14610298737421724516418),(909,3137879),(910,3514711),(913,120959769190533),(916,1589839396126556220),(917,3514721),(920,819740900598489142),(925,11363649245956488470569),(926,828746454008397840),(929,1491011),(930,1071983718196174983),(931,140754468692168),(932,38387896201690914952200230),(933,1148557008301211796),(936,16711688375),(938,14430011540),(948,136354073264332),(953,1116993323170717828),(954,8301904128513567596697),(965,1139541562978214096),(969,38388006882169101574660118),(976,101165607100566),(980,140202833838287),(987,1148541615004549255),(993,124826276812127629019258942),(997,15053034108739421585474),(999,9150598491436335308936),(1006,8486470657789723353222),(1010,1117003217700716560),(1014,140204712960188),(1015,11363649242107861958661),(1018,123709957939393),(1020,15237433991081509568534),(1024,936854835097075848),(1034,38388006882169101775986713),(1040,923334691171475592),(1043,544751954929962656136533475464),(1044,120409140994196),(1045,86321931665544),(1046,869299744127860893),(1047,1400652473018236964),(1053,1139531664957227170),(1060,11363649245956354228265),(1072,1724914395572043824),(1077,1040449725516685447),(1078,127007083176069),(1080,1040453574143000708),(1081,1153060608666992797),(1084,136349240836228),(1085,140753327743152),(1086,1139516820879065241),(1088,9150409305613543809165),(1091,1026930673116053545),(1106,936859236700463249),(1108,16912449632),(1110,126459138613289),(1115,103367843486942513972305945),(1120,9408708772937214402710),(1123,140754199961753),(1127,136352864460841),(1130,1720444885033271358),(1131,136354743509033),(1132,1121500773102067859),(1133,108313439240333),(1134,3383639),(1135,3383607),(1136,3416445),(1138,5152286701149666042906178862850184),(1139,968371786755506323),(1141,136349710721158),(1143,9150274186628532019249),(1145,1540282755446104086),(1147,16846127252),(1148,1153060608667254932),(1149,17114833101),(1150,17114521753),(1151,3383679),(1158,11363757328498918924313),(1159,101715093749800),(1160,106115691282594),(1163,38388006873149807222194205),(1164,1148541614937571529),(1168,3137889),(1170,17114833145),(1172,125908846616709),(1174,1153027620096901282),(1176,1040449725517078678),(1177,101709120864280),(1178,846763051944411229),(1179,120960373596361),(1180,38388006895667805359087654),(1182,14093884496543291547703),(1183,14647106643980540108804),(1184,123708817088660),(1186,136349710721076),(1188,262470492037476332793191841836),(1189,1387141674270367780),(1193,7933005284632488460420),(1194,828762948696719423),(1195,140200686059696),(1196,14765711508),(1201,112713432350856),(1203,3416373),(1204,118211594494087),(1205,112713432014995),(1206,38388006895661207014055961),(1207,110513267875975),(1209,17114603728),(1211,115465033918152339079282710),(1212,114360954527880),(1216,1391681012522254396),(1217,37783433282875301464145940),(1218,14020097521897922011165),(1219,15101173953),(1221,16711688244),(1223,115462211084421),(1225,905307647808536721),(1227,8117414164280441471121),(1228,14899929238),(1229,1157563659545469103),(1231,314474552304843223513463930918),(1237,11437553318590417354790),(1238,118210789040275),(1239,905324690708570245),(1241,76775054650753708889129102),(1243,127008962633926),(1245,2072825),(1247,13758963848),(1248,11437553318590417379366),(1249,1711437685778513980),(1250,8301904129064732737693),(1252,1153027619290603581),(1254,77380550641284494938177735),(1255,833265998501306502),(1256,77078282337941328869294242),(1257,28412966863738020437475350),(1258,28412966809694825110355993),(1259,16711606425),(1260,14430027926),(1261,1153027619828285597),(1262,1148539963320803478),(1265,1148544913472233662),(1266,869298643609600157),(1270,137453853434013),(1271,17114554525),(1276,136349710737540),(1278,1720444882952634419),(1280,8781690634858846077128),(1282,11437445226701668032534),(1288,16711688345),(1289,125909249327237),(1290,15237402456538739040278),(1292,8781681617762845589669),(1296,123709488177345),(1298,101165338640517),(1299,120407060545676),(1300,120956547833989),(1301,16711950520),(1303,140754602811567),(1305,17114456257),(1306,37783433305411993916276796),(1308,1153060609606852796),(1315,67102135271651103778979985),(1319,1013406682913538184),(1320,8117414159882394960005),(1321,1148544911525945506),(1325,139103322128532),(1326,125909249663177),(1327,1139516821281816738),(1329,101167351931028),(1330,1720444885033402430),(1331,136352864460901),(1334,37783433282871452972195881),(1335,62871780490838325389918353),(1341,136354408882380),(1345,7674750854955835465861),(1346,1153061705292939440),(1352,9150490380852599603345),(1354,136353871487108),(1355,140200686092464),(1357,106115154288692),(1358,15101255863),(1362,120960709066900),(1365,140752589652175),(1366,127008023060630),(1367,9298167939327006572692),(1368,1153045214564819101),(1369,1026936177184374916),(1370,113811265822860),(1371,127008023109777),(1372,8043748802220925706402),(1374,1139521217516249241),(1379,968389382095954055),(1380,136352864444457),(1382,76473265944715673285705885),(1383,1117010918779699332),(1384,1026935627428962436),(1385,139104865722574),(1386,136354877710377),(1387,1153027620231151761),(1388,38385793119740276307787798),(1389,1040449725382860936),(1390,136354073288905),(1391,113809185407112),(1392,1139536612759576738),(1395,102266460979345),(1396,8412697197792869286036),(1400,1004420928095387712),(1402,1067478469435760772),(1407,118211594543305),(1408,3456759802610970293228846808983953707041439748),(1412,1035953271506206761),(1413,114362699792517),(1416,1720444885033402462),(1418,114360954527884),(1419,1387190602873348132),(1423,1153027620096901303),(1425,12101960372664677203976),(1426,2576128490155799620174094440783916),(1427,936845489248256133),(1428,9408879935014238273736),(1434,110513267875973),(1435,101165338640531),(1438,139103322013844),(1439,1153060609606852828),(1440,1035941177416278153),(1442,38388006895683748747452445),(1443,1116979029519540358),(1448,7785431311701242953865),(1452,101165338599559),(1453,968375085223182471),(1454,101165338624135),(1457,129757876101284),(1458,6789108968389319204997),(1459,129757876101316),(1463,828746454008995975),(1466,14765711556),(1469,140752589668553),(1473,628941247698933842576762085512),(1475,120959769223301),(1476,1153045214564941969),(1477,707149264204210309),(1478,127008761307337),(1479,1153061709118496990),(1482,1153061708313141438),(1485,118211594543254),(1488,14093884498192558989367),(1489,2040033),(1490,125909182554260),(1494,2040001),(1496,1040453574143393927),(1497,139103590695076),(1498,140203236565190),(1499,136354543149262),(1500,115457101809195093984813111),(1502,1387141674270367764),(1504,139102315061401),(1506,7121289990348714901666),(1510,1153045214564843677),(1512,139103322054813),(1516,140754468610253),(1517,1365185175439622160390),(1518,11437553318590417354774),(1519,11437553318590417379350),(1520,93696436884977388666396697),(1521,932355635596632200),(1524,120960708747417),(1525,1040445877025054856),(1526,118210788794515),(1528,125908847091913),(1529,14698602649),(1530,122060220588185),(1531,9408979010358152020125),(1533,16979828883),(1534,140204712960220),(1535,1035911483957256216),(1543,1067474069576982676),(1544,113812205420694),(1550,130857387704455),(1551,9298280511169976664088),(1553,14020088513049064284205),(1556,1013406682913554568),(1557,139103724937380),(1562,8781690634857704890514),(1563,138003474841748),(1568,1950088878576943126),(1569,77078319199902630703136940),(1571,123708212748441),(1572,101165338624023),(1574,101165338615944),(1576,106115154256019),(1579,15385134050510213914643),(1582,532374972757682964120619630737),(1586,1711436585126035507),(1587,1153061709118496958),(1595,855785096552194183),(1597,140754602934447),(1601,792729751416569992),(1603,76472675441733133644497041),(1604,105015642783906),(1607,1022421581367271590),(1610,67102135280663800927461526),(1613,136351724003460),(1615,1117016417478754461),(1616,136354543165644),(1617,17249050688),(1618,140204377366732),(1619,136349106315289),(1620,1116984526607818884),(1621,1139548160047980764),(1622,76774980764688875527520398),(1624,1873531533537984534),(1625,1026926275069476905),(1628,125907840344228),(1629,1148554259522642124),(1630,1144040764491153449),(1632,900819987944882217),(1633,136349106053145),(1636,1117016417277452492),(1637,17181712589),(1638,986406527840714899),(1640,936862533758886024),(1641,1117024113858846924),(1642,936859236700463239),(1643,136352327540761),(1644,963883583378350223),(1646,127007486189734),(1647,38386973832963681350492185),(1649,1153048512093036720),(1651,136354743263273),(1652,1117003218775326857),(1655,1071983718800367782),(1656,136354743509065),(1659,1026904284836995096),(1661,74961518311344329976946836),(1664,127001042673703),(1665,314467903397401870129397424169),(1666,1144040757645844521),(1667,1040432681274671254),(1668,101167351931016),(1669,136901479833736),(1670,136901479833748),(1671,1720444882952609847),(1673,38385793119740276307787796),(1674,9150274191577006022788),(1677,9445849982156702089420),(1683,11363757328497979400217),(1686,990895282651799685),(1688,1013423728363749521),(1689,8228180198764080906376),(1692,138555176222816),(1693,15101288656),(1694,123709823656081),(1702,1144024264971444265),(1704,127008962699471),(1706,1031446924644434117),(1708,1144040757645615145),(1710,14698602646),(1712,75864707303714712369528861),(1718,14430118095),(1719,1135030266232430748),(1721,905309847033135237),(1723,999919526551462030),(1724,38388006895679900456771609),(1726,846779544820154508),(1727,86321931657268),(1728,1035953273653952553),(1730,8523427206779433664659),(1733,1035951073020084265),(1734,968384431072116881),(1735,71334740861516989099909253),(1736,71335109796399012845584558),(1740,8117414164280441520273),(1741,9187491968584946090036),(1745,1135017065582485545),(1746,123708548292741),(1748,923324245609709708),(1750,9298127371192272715900),(1751,17114603721),(1752,101165607100552),(1754,38388006895679900658098201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f63d180e7095d 0x18fe0cd849b0f8a 0x13b431688c909e6 0x18f624d863c8c83) (w 0x104a321c65500f9 0x190430882e30636 0x24f411e875e8827 0xc6c0cd878d0c9f)) (q (w 0x1c243088517060a 0x1c30b83470936 0xdec2bc837c8ca7 0x194c209437d800e) (w 0xbb2209c64109da 0x1c64482330552 0x66c60f86108553 0xbb631686410826))) (q (q (w 0x104e6a883c70ed1 0x1e722bcc5891171 0x1efa316c7c101ce 0x3552320c79b01ce) (w 0x161c320853d8a7a 0x1c245ba89590c5a 0x18fc0cd8007000a 0x18fe17684ed09e6)) (q (w 0x233c320c00311ad 0x12bc017863b1172 0x1e8c17684ed0936 0x26ec45d46538336) (w 0x196632980050c7e 0x17f45d980310ac9 0x161c1764031967e 0xc6d145658cb2)))) (q (q (q (w 0x19644dd88b30bfb 0x1594176863f0ca6 0x19dc2d1803085db 0x2e8c29e889e8063) (w 0x18fe5d188a08acb 0x1c245ba85650b0e 0x193a2b2c007000a 0xc1445588410c2e)) (q (w 0x184417185171746 0x1c1a3849b0e12 0x13b44dd8d390aca 0xf4405d456585da) (w 0x3dc2b68b9b17e2 0x256401784d7094e 0x2ee002849b16ea 0x36c03e817716b5))) (q (q (w 0xc6c24d8959005e 0x135e33e8552894f 0x121c23d82cd0ed1 0x229c05b856f0aee) (w 0x21c2166c56505da 0xb3445c852d005e 0xbb4453849b09da 0x1f2166c0070aca)) (q (w 0x2ac4004457780be 0x32327c7a90ce2 0x1874270400d80ea 0x187408e8a25025e) (w 0x14b445344e1825e 0x1df2296c56505da 0x14b40c885510926 0x1f1417688a709da))))) (q (q (q (q (w 0xb02166c565059a 0x123424380090a4a 0x2ea0c2c1850f52 0x66400842c182ba) (w 0x14f4578885b0b0e 0x1442c878f10ba 0x153c2128bad0082 0x126c5ba802f0176)) (q (w 0x13b416082cd09da 0x2cfc2d1843c8023 0x13b400887088083 0x9dc6414011800e) (w 0x6d61a581b48177 0x218c13bc00706c9 0x188c02042c1859a 0x20ec1478041967e))) (q (q (w 0x1f12176c0071946 0x1e8c160823f847e 0x20b40c142c18022 0x1c090814d0dc2) (w 0xeec36f89108307 0xd9600389db0766 0x34b4040806b104d 0x58c0b6443d800e)) (q (w 0x1c06f814d0dc2 0x244453d8d768a4b 0x17c21981fb0bea 0x2a54292807d012a) (w 0x1c0cc877d087a 0x10ce1b08d9880bf 0x218c276805f114d 0x232427987c5059a)))) (q (q (q (w 0x14dc5d8405f914e 0x9ea296c49b0826 0x9ee003848b0112 0xc445852d0af1) (w 0x60c29e8aa48acb 0x9fc2b2807d01be 0x222a2b2cce704ff 0x2b522b2c565170e)) (q (w 0x126c2b2807d1762 0x13cc3e2827f1162 0x159627682cd10c6 0x29ec2c589371115) (w 0x9fc458849b0aca 0x232427987c500be 0xb3443187a30582 0x17e00884ed114e))) (q (q (w 0x181453d844708f1 0x31c0c1816d0c02 0x48432a814d02aa 0x218c276805f01be) (w 0x126c27987c5059a 0x4445382c11192 0x17e2338d328023 0x48602781fb00ad)) (q (w 0x55629185290375 0x60e00382fd1389 0x440ddc6890aa5 0x32ca0fdc2cd10c6) (w 0x1442e870902aa 0x2e8c0fd4155800e 0x13e427d40118022 0x13b424d84af005e)))))) (q (q (q (q (q (w 0xd442208b9a83f7 0x17fc311802f095a 0x9fe65184ed167e 0x12bc017863b15a9) (w 0x22c400884ed0936 0x4446481fb04fe 0x5da0fdc2cd10c6 0x243c0a381410222)) (q (w 0x1f12088c011059a 0x229c0fd84f317d2 0x13ea0fdc01109da 0x243c08884f90126) (w 0x44616688630022 0x444075863b0af1 0x7ec00880b71116 0x446276849b095e))) (q (q (w 0xd420fdc0110a12 0xfdc2c3885b059e 0x109408d89d91736 0x2dd44ac802f01b6) (w 0x1ecc27988650936 0x2164097832309da 0x440888a11059a 0x442768be903f6)) (q (w 0x7ee27684a6805f 0x7ec50884ed02a9 0xb340088111005e 0x204035845c8023) (w 0xa3404d8187152a 0x446292807c805f 0x7ee21e8155952a 0xbb42d1887b15a5)))) (q (q (q (w 0x9fe1d38ca3051e 0x22146c9811779 0x7ea160c50f09fe 0x246bb84ff012a) (w 0x7ea017ca7b005e 0x7ea166c50f04f6 0x2ad42d5800909fe 0xb340178911010e)) (q (w 0x1c14781990efa 0xbe3d188a7016a 0x335a0fdcab50ed1 0xbe45387a3005e) (w 0x2b1c57f850700f9 0x2a52166c49b0caa 0x22e45568aff0a0e 0xc458849b0b0e))) (q (q (w 0x95c27f8154859f 0x339c55b84130a5a 0x218c44585891172 0x229c16781990efa) (w 0x229c3d180b50336 0x1c1c6402f805e 0x5560038232816b 0xcc2119c0071221)) (q (w 0x1c4f24257800e 0xbb6003892c859f 0xd52198c00714bd 0x1c3a54355800e) (w 0xfde003842a871b 0xf62212c0070851 0x1c14443d9800e 0x100600384008513))))) (q (q (q (q (w 0x2ae2214c00714a5 0x1c566442b800e 0x119e0038bc488bb 0x3222227c007089d) (w 0x1c64a4479800e 0x11a60038468894f 0xd62150c0070541 0x1c5234359800e)) (q (w 0x13ee003883a89f3 0x21f227fc007190d 0x1c55e4523800e 0x14b6003868c8a53) (w 0xda21c7c007071d 0x1c3ba4369800e 0xcfe003833e8acb 0x3612199c0070665))) (q (q (w 0x1c5a845ab800e 0x188600386208c3b 0x97231dc00715c1 0x1c4e8425d800e) (w 0x18c600386308ca7 0x317232cc00715cd 0x1c4ed465b800e 0x7d600381f48cbf)) (q (w 0xeca0b1c00702c5 0x1c41643b3800e 0xdde00383768cd3 0x8ba250c0070941) (w 0x1c0ac422f800e 0xee003803a82b3 0x254a010c0070041 0x1c241466f800e)))) (q (q (q (w 0x19e60038bf68907 0x1662330c0070cc1 0x1c06c4599800e 0x16be00385ae81b3) (w 0x81a2dac0070b69 0x1c0624207800e 0x100e0038402818b 0x177a2dec0070b79)) (q (w 0x1c14f45df800e 0xbc0dd8862800f 0x1a241c883bc853f 0x1a060e6829e877b) (w 0x2f7a26bc4d7005d 0x2a7442585d10262 0x270c3ac86ef0d4a 0x4428281851196))) (q (q (w 0xa7c1a387a3005e 0xbe34084d71192 0x5da0c2c5ab00f9 0x5140e7829f81b6) (w 0x3ac29544d7822e 0x222c13f8cf08d03 0x45c4cc427f90c6 0xf744584687805e)) (q (w 0xf762868587095a 0x9fc1ee8a7b0d0d 0x135a13fc49b1172 0x35bc5a043dd921e) (w 0x110c257813f159e 0x2ef445880c90d02 0x1a9408b83dd0b0e 0x23241a689850eb2))))))) (q (q (q (q (q (q (w 0x1f14017849b04fe 0x9fe45c884b114e 0x9fc46588fd005d 0xf761ee802e84ff) (w 0x21ac20986810309 0x135e67381858936 0x222c13f83dd005e 0xbc2a387dc84ff)) (q (w 0x80656982008d03 0xa5e14b895513f9 0xa5c15d80c9039d 0x1d643a786a511fe) (w 0xbfc45388cb130a 0xbc5fa8517023a 0x19cc01641cf869a 0x6e410088c9039e))) (q (q (w 0x151c0c28b9b1162 0xe3c12a87c50936 0xbc08e82ff0d02 0x218c0dd886304fe) (w 0x3340698000805b 0x18e401640018532 0x1a9400085d0805b 0x267c3ac81e50dde)) (q (w 0xa641a2837f1386 0xb601688a68003 0xb601681d7005d 0x4bc499802f0456) (w 0x190401640cd805e 0x22c2066c0cd1172 0x1c42b340d38006 0x33208ec3d31972)))) (q (q (q (w 0x2b6a066c8a70c72 0x35744988add0c3a 0x3340c2c1a3022e 0xb405b802f005a) (w 0x50406b8176805b 0x19cc20140cd828a 0x29ec0a684ce8347 0x143c2b1817700c6)) (q (w 0x45c31e84e1027e 0xb4017812f01ce 0x45c2ce4063874e 0xb401780e70936) (w 0x2dbc5b28878839f 0xbc073802c8457 0x29ec52e88d684ab 0x53447380a30c0a))) (q (q (w 0x9544c9843510f2 0xb408b821f1ae6 0x22e401781cf07ba 0x19bc4b18ace8147) (w 0x45c2548d7301ae 0x1ec1cd802f005a 0x35e1d3802d005e 0x313420e89af0cdd)) (q (w 0x6743be80770922 0xbc01682d7040a 0xb340164255874e 0x28c06b82551096) (w 0x222a016c8a7039e 0x2dc0e740a38af2 0x18c1ee402d805a 0xbc26b802c80c7))))) (q (q (q (q (w 0xb2031c88b00c6 0xb60178063030a 0x1012017c35307ed 0x18e0048b750a1e) (w 0xa3411e81311961 0xd1c14c861706fe 0x4c6280800881af 0x46e1fb811b1735)) (q (w 0xd1c21b87591385 0x5c441b418586fe 0xaac252842a839f 0x9fe05b88aa84ab) (w 0x210214bc0b70f31 0x14f44cc42ab816e 0xd4e29587550156 0x81c29e81bd15e1))) (q (q (w 0x21942d887b306a6 0x73c26f82991376 0x1e3c42c84df10ce 0x21920decba309be) (w 0x1d521a9c9bb09be 0x81c6b6809b0976 0x1352103caf106e2 0x108c213832701be)) (q (w 0x6643b88291040e 0x24cc43385b10f66 0x18440168299062e 0x37e01681bd06a6) (w 0xb406f84df039d 0x37c26f86a281bf 0x80c10e40df805a 0xb8c06f41bd842a)))) (q (q (q (w 0x2eb401640df805a 0x80e2c4885c839f 0x73c42a80df000a 0x80c42a40df805a) (w 0x34e406b8840839f 0x26ec182819b1156 0x35e5d1849b0c22 0x6fc5ef80b10ba1)) (q (w 0x8f43ac86e90d4a 0xa641bf89c303ca 0x1e341a389390c2e 0x18444dd8305183e) (w 0x1e740d385610936 0x1e9c5d18799000a 0x14f403140b181ae 0x26644ec8d5d1736))) (q (q (w 0x126c30883110252 0x18e05883a7000a 0x1e5400285850f39 0x2c603180d70f36) (w 0x37a0dfc9bb0059 0x353445e42038336 0x228454e8844840f 0x6fc69c81850b12)) (q (w 0x8f601680050022 0xc5e5158a9d0621 0x2c41d3823d110a 0x80c06f8011005a) (w 0x22ac3418552847b 0x80e101802d047a 0x3246ae8b9b15d1 0x185c3c689830252)))))) (q (q (q (q (q (w 0x6fc3d283470a6a 0x6e43d380050f3a 0x18c101879b0162 0xb424d801101be) (w 0x18c18b879880c7 0x37c10180b1074e 0xb41718011005a 0x26644b58af080c7)) (q (w 0x1ecc28380ab00fa 0xa642d8896915fe 0xabc0b8849b106e 0x2ae0168bad10ce) (w 0x26b42a7896b04a9 0x25b43d9898f00fa 0x216c18881b9158e 0xc24d86110abe))) (q (q (w 0x2ac1578bad000a 0x18c0168bad10ce 0xb40318bad082e 0x266c0ff82f28157) (w 0x3dc30482e50cae 0x2455789bf0046 0x2bfc16689991aba 0x157c30589bb0252)) (q (w 0xc4456380050006 0x8e24d8bad0c22 0x4405580d7016e 0x72055c02d00c6) (w 0x267c5ef894b03ca 0x1e3414c80010ba2 0x69c25b802302e2 0x1a9437780050f3a)))) (q (q (q (w 0x185c1a386350eb2 0x1e3c4dd87a50a8a 0x2ac14b87a7175a 0xb8c01680630022) (w 0x16242844001805a 0x2844002885d10aa 0xdbc0548216803b 0x2f642568649088e)) (q (w 0x1433b832b0b52 0x8e22180e71422 0x81a031c1950f8d 0x342c03187310962) (w 0x3c22180e70046 0x15fc5cd85170702 0x126c4cc89d90ada 0x45c284801d000a))) (q (q (w 0x55c45d400f97e6 0x2282011c845003b 0x2e8c6c540a98b12 0xb8c0078509000a) (w 0x2408e8cb2801f 0x2174284821f17e6 0x2ae0078a11000a 0x107c32d83db1b59)) (q (w 0x1f1c03b8491114a 0x6740ca88b30efe 0x32f2058c8bb0b0e 0x87c5f98009023a) (w 0x26ec00280b1030a 0x2c628480ab001e 0x210c6c681b9162d 0x240ce811d0ede))))) (q (q (q (q (w 0x1d6410f8bf30d4a 0x213430b83470c6a 0x275c05580b1109e 0x3c4dd80050a12) (w 0x2c650884168157 0x26ec69c818504fd 0x142400780ab0162 0x3c05589d70556)) (q (w 0x44016800105c6 0x3e0c5877c8003 0x229a008c14f02a9 0x1542016c51b0216) (w 0x6c07e40ab9942 0x1bb44b386bb0e3a 0x17e42cd40b18dd2 0x9dc11f40b78d6e))) (q (q (w 0x35e43187a3034a 0x6c2b98c571601 0xa6416f8d0f035a 0x6e58888e10c2e) (w 0xe1c2fa84d30ded 0x4cc2d2804f00b2 0x304404b801081bf 0x130c5938c9b10f2)) (q (w 0x289a008c47f0136 0xed43b48c9b02c6 0x162417e8327087a 0x37c06480110582) (w 0xa4c00d884b0caa 0x16ec3be85b906f6 0x6642268b1111aa 0x238439387630872)))) (q (q (q (w 0x1f1437786bd0d4a 0x1c7c38c88dd0e3a 0x21dc28d83f5031e 0x185c3d18863117e) (w 0x226445c80d71192 0xd9a04bc88b0002 0xdec276849307de 0xde4146859f00ae)) (q (w 0x33c1a68047017e 0x232446586170f8a 0x162414782990d12 0x226445c888b0f46) (w 0x27245de40df8002 0x1ae435b8967142a 0x11ec68d40f78266 0xf3467840fd8846))) (q (q (w 0x222c2c486891a36 0x289c0d589ec8217 0x121c6508769049e 0x15c07b80c90216) (w 0x1e8c2c4828f07d2 0x3f400088991116 0x42a08ec6890a0a 0x37c282811d0926)) (q (w 0x2dc09940df9172 0xef417e8059017e 0x2264067800f0526 0x2de3d180011116) (w 0x2dc3e280a30305 0x25c45380df1096 0x22e406b88c910c6 0x32845c440979196)))))))) (q (q (q (q (q (q (q (w 0x1ad205bc0570242 0x3c0c788a7176e 0xc9c65340d78f46 0x3dc5ca80c9114e) (w 0x1da416781210b92 0x35c3e289ef152e 0xfa43d18589051e 0x19cc44580011132)) (q (w 0x1e8a06bc3991466 0x121c33a40df831e 0x329a085ca33176e 0xb041c4887904f6) (w 0x229c06f87c50caa 0x212c0b387690216 0x25c3398a3301ae 0x25e3d188631172))) (q (q (w 0xb7c4e984970161 0x10e407f81ad0d52 0x1d3c35b86dd0e4e 0xa642b781df05b6) (w 0xe0c1c2851b0c2e 0x14c58840b19af2 0xfac3b189d50c9a 0x1a4c3a0871d006a)) (q (w 0x6b436a86d90502 0x32c1e0874f0dba 0xe141c180b101a2 0x15bc30b851b1af2) (w 0x11a454240358532 0x232c33984830852 0x212c0c787c5006a 0x1e8c44588bf10ee)))) (q (q (q (w 0x444c81d91192 0x7c464782c8806b 0x1134109405385fa 0x1cbc2d2843912ee) (w 0x238446e88ff00e6 0x1ae435b86bd12ce 0xf9c02980590266 0x146c30b856f07ca)) (q (w 0x16417e83b680a7 0x1c7c35e8133009e 0x1df414980530982 0x218c45f88770332) (w 0x76446487a31116 0x444c88cb0a36 0xc04035807c80a7 0xa4c17e81f1076e))) (q (q (w 0x193438d85128163 0x1a4434d87390842 0x19ea06bc3e707d6 0x15242378c23066a) (w 0xb0425a83cf0816 0x113458885b90022 0x35c260871d0ec6 0x1c9c21c80b100b2)) (q (w 0xa4c1e0874f0e0e 0x14c3be80c901a2 0x63c3e286550332 0x21dc46586170a36) (w 0x15bc3d1888b117e 0x444c81d91192 0x218c04b80350722 0x25c4318035067e))))) (q (q (q (q (w 0x167c24985f2806b 0xa6405f804700ae 0x6b435440478f46 0x259c47084070b4a) (w 0x4cc1f586b90d6e 0x141405b80f702d2 0x226445f80470f8a 0xa6400086891116)) (q (w 0xa3c30b87a31096 0x22640ec88c90ade 0x197c3e240478002 0x222c02c830d017e) (w 0x14e3d1884b0532 0x2c614781cb06c9 0x2ac45c4824f0ed1 0x2de344850501fa))) (q (q (w 0xecc2f9824b02e5 0x328429383c7090e 0x197c28280b1016e 0x1e8c06480cf0f8a) (w 0x1a24000889903b2 0x11c46540b1851e 0x232402980b10bc2 0x1a24000889903b2)) (q (w 0x15ec5db8554808f 0xf942ae89b716c6 0x6e425f85171162 0x349c2fc88f30366) (w 0x76446487a3121a 0x1ae44b380011132 0xcb2029c6b711ba 0xa240fa80fd082a)))) (q (q (q (w 0x404e85050526 0x14c099409d8d12 0x16404e87c5019e 0x1a240238391056a) (w 0x218c04b8035114e 0xed201ac7a31116 0x7a42f28047859e 0x3e414782fd05e2)) (q (w 0xd4081884b0722 0x444c88630f46 0x1da413d887880a7 0x55204bc2c10712) (w 0x10cc0bf80990462 0x25e160809702a2 0x222c45c858900a5 0x53c608832c80a7))) (q (q (w 0x2c61c882930512 0xe4404b85c30021 0x1e8a008c0b10caa 0x443be80978332) (w 0x3e402980df0f8a 0x1e8c01a81031096 0x4643180011132 0x14e3d18d31001d)) (q (w 0x2edc69e800f0f45 0x28c04e87c500a6 0x444538689056a 0x40c425839101f2) (w 0x444c87a3006a 0x664108400f90c6 0x402008c7a3085a 0x2c0434c86ed0e3a)))))) (q (q (q (q (q (w 0x1d3c36e81ad0dae 0xa6406880cb0052 0xe0c1c2851b0c2e 0x92c6c840299af2) (w 0x1f9424880af12f2 0x1e8c00881990efa 0x1f1413b8003051e 0x218c00787a3031e)) (q (w 0x22e4007800311ae 0x1a2424680a0806b 0x218c01a8053914e 0xdec6bc4035801e) (w 0xecc54b83bb1196 0x2a4204ec8c90cbe 0x664160877d0dc2 0x1f145de8011067a))) (q (q (w 0x4642587a3031e 0x12444148979059d 0x6643be82110fca 0x199436e80110192) (w 0xa3c04e86731196 0x212c0c787c50006 0x444c87a303b2 0xcf414983b48023)) (q (w 0x1b740cc88490efa 0x232c6bc866506f6 0x44186865f0ce6 0x63c3e280031162) (w 0x23243d1884b0532 0x14c000889903b2 0x460078863006a 0x55201aca910ef9)))) (q (q (q (w 0x17b42e185c519f6 0x5cc56e814f0496 0x276001882902de 0x1f1432a80970069) (w 0x1e8c008800f031e 0x441498ca68023 0x3c02988630f46 0x120c673400f90c6)) (q (w 0xd632088b88023 0x17ac2f98bd919a5 0x329433c40538e8e 0x103c2fa409791f6) (w 0x1e8c2c9800e8143 0x2c6314800e815f 0x1da205bc1cd001d 0x3f46658ca108fa))) (q (q (w 0x232405b867d0a06 0x27bc32740bf815e 0x91c18c40cf8a0a 0x27b451388290c56) (w 0x25e464d84a681a3 0x6b40a540d78506 0x94c4b388e10196 0x2b6409586e906f2)) (q (w 0xa640818be106fe 0x282065c617068e 0xe9c064865501a2 0x94436c40df801e) (w 0x1c042d287cb0472 0x259c34f823711fe 0x16cc35c86b70d76 0x16ba07bc3470266))))) (q (q (q (q (w 0x3e4041c4f90106 0x32c42580df01ee 0x22fc43b851f0a42 0x2fc31780011132) (w 0x124c05b815d0a2e 0x1e8c0cb877d015e 0x19c45e640df801e 0x82c06b40fd8926)) (q (w 0x37c065804f1096 0x124c07e88cb0a3e 0x226445f81970efa 0x2bc00787a30002) (w 0x2dc0ae8517017e 0x37e2c4815681af 0x185c4e185830c65 0xcbc44084f881ff))) (q (q (w 0x21403f4101874e 0x2b404d80950ed2 0x40414586e7181e 0xe9c064850501a2) (w 0x1df424985170c5e 0x212c05780b7032e 0x222c05f80d701be 0x1da2042c7a3001e)) (q (w 0x5b401381511b1e 0x327c22a807f181e 0x1b9c043809b149e 0x13e405380278516) (w 0x212c04280f701f2 0x65c3be849301be 0x22fc43b8521016e 0x2fc05780011132)))) (q (q (q (w 0x1e8c44580590a2e 0x3c1d380d70616 0x35e07e8cc2810b 0x1e8c04288cb016e) (w 0x21628b80af001e 0x47c64d840f0415 0x208432a840e81bf 0xa4406f80831942)) (q (w 0x212c0cb877d0926 0x1e8c0008899102a 0x2dc042800f017e 0x14cc06b4083815e) (w 0x1e8c04188cb01af 0x20e05b80af001e 0x10ec12c81b904d1 0x8dc47f81b5057a))) (q (q (w 0x1ae435b89670d3e 0x124c01340f7868e 0x328413381fe804f 0x11e427c8d0705e2) (w 0x3f624980a7004e 0x5b207bc0f70265 0x53c07b80c90a0a 0x9c0408b1502aa)) (q (w 0x3f407c81251936 0x2dc0cb877d0926 0x444c88151096 0x21405f80af0f46) (w 0x3c1d380830616 0x3c06b87a2804f 0x9c46580af0107 0x149c27c4027816e))))))) (q (q (q (q (q (q (w 0x17d414180df01af 0x226440a884b016e 0x21400780bf0002 0x124c4458059009e) (w 0x2bc3d1802700ae 0x208465d8bcc810b 0x2144658671016e 0x15c02c84930522)) (q (w 0x222c0578027009e 0xb444c40278f46 0x401380b70a2e 0x229c2828918805b) (w 0x2dc01688cb0162 0x35a016c0270a2e 0x1df424682110506 0x1663be87e501be))) (q (q (w 0x29c042cda50c85 0x212c02c830b0efa 0x444c88cb102a 0x2fc01687a3032e) (w 0x9c05b80b1114e 0x21202cc00f074e 0x20544258059024a 0x9c05888a7016e)) (q (w 0x232c01680011132 0x3e00787a3017e 0x2c44538083016d 0x18643b4400f801e) (w 0xb62888096804f 0x1664d9846319b1 0x5140a380eb13f1 0x218c18a800e8107)))) (q (q (q (w 0x25e2d18052810b 0x29e4458ce70c76 0x9ac01c804500f9 0x14b41d885c501b6) (w 0x133411784fb0e46 0xdec0ed8cdd15a6 0x22e446f82dd05be 0xa6439d85870dba)) (q (w 0x11600188b1001e 0x29c02285231095 0x23246518085001e 0xb1405e404590c6) (w 0x1304289825908a6 0x23fc039872b07ea 0x26143a7875711ba 0x146c445887709e6))) (q (q (w 0x2be00088991196 0xaec06a857118ad 0x2c9421082390d62 0x18cc46a8b110b76) (w 0x1c7435288e10ec6 0x21dc1fa871f0e32 0x146c007812f117e 0xa6430b80011132)) (q (w 0x8741678a508163 0x13c405888b90436 0x5c46584ed09de 0x4f408a884b13f2) (w 0x255c05787c501ce 0xf02058c00f051e 0x18d43a788dd07ea 0x4f44fc80170162))))) (q (q (q (q (w 0x226428d888b10ee 0x39c46586170002 0xa3c4ab80af0f8a 0xd8446d40b1801e) (w 0x127c37084b302da 0x13b451a40b7829a 0x1d43be8473016e 0x222c07380b102ee)) (q (w 0x185c00088990a36 0x255c05787c51196 0x68a058c00f051e 0x1ec04140bf851e) (w 0x3c48780b101af 0x265a058c04510c6 0x1e843e240df8756 0x232a07bc00f0326))) (q (q (w 0x3f628b851b0b9e 0x22c432e81b91ac1 0x19cc24185c10732 0xa642c488b9015e) (w 0x222c00782ff1096 0x10e41cb41018002 0x1d3c36e87270c66 0x19ec2788a6c8217)) (q (w 0x142c2608453017a 0xe0c08588dd00e6 0xa6430b8793070a 0x111456885ee8217) (w 0xb043b48c3707be 0x10a432e80e713de 0x28cc24185c10732 0x1f1408588cb0ce6)))) (q (q (q (w 0x22e407e88770202 0x3c17f884b0b12 0x40600088991116 0x444c80fd0af1) (w 0x47e2c4810a823b 0x48602381f70af1 0x8ac021814f0512 0x4541c8865505e2)) (q (w 0x1f14073811f1096 0x3c43b88cb015e 0x444c8101023a 0x10a445c40439116) (w 0x4040218957119e 0x259c39d80d28087 0xbfc4258a050dd2 0x2be45c8043001e))) (q (q (w 0x3f445c86410085 0x278a069c0011132 0x3f61cc8425194a 0x212c2b7810b1196) (w 0x226443b82ff015e 0x2be069800f0002 0x1c43be89f901ed 0x2bc007808300ee)) (q (w 0x2cdc43c40438086 0x20c4b7807113f2 0x11402180b08107 0x23ac09e404390c6) (w 0x218c18a88c8808b 0x1d405b40af801e 0x1f14073813d02ee 0x2c600784ed09e6)))))) (q (q (q (q (q (w 0x11cc15b825b0ef9 0x1d5c352872b0a96 0x146c30b86350eb2 0xa6414789571196) (w 0x2c400088991116 0x3e4007890f015e 0x11205bc8630086 0x1f140c9877d00ea)) (q (w 0x7bc0f4828f008e 0x2dc425839105e2 0x243c02180f910c6 0x35c0074045801e) (w 0x116007890f008a 0xcc205bc8e509fd 0x34e1498ad711ca 0x8cc100847f19a1))) (q (q (w 0xf5a069c29301a6 0x1df414980d3012e 0x1f142a2800f0326 0x25e00088c904ee) (w 0x32945698c7b09f5 0x328c04b88fb1466 0x2324021886301f2 0x13ec2da8744812f)) (q (w 0x106c56e84ab0c46 0x3ac03e83f919aa 0x338a069c13f01b6 0x14b41568ad30512) (w 0x1c4032813b10f2 0x22c46518ad501a6 0x3e446480970006 0x10c0078863008a)))) (q (q (q (w 0x2cc30f875e80cb 0x2c944a486c111aa 0x1d7c32640718842 0x6a437a85fb0e7e) (w 0x8ea04bc3e70972 0x1d240db8385017a 0x170c3878039127e 0xa6445f887708a2)) (q (w 0x185c00088990a36 0x93c1a840b39172 0x34e2ae80f3048a 0x16422b83af0be1) (w 0x25c06985c30166 0x13c40fa858b1162 0x3e445f887709da 0x179c05286170532))) (q (q (w 0x64c3e280e708e6 0x232c28d85891172 0xbfc425888b0a8a 0x2960008899001e) (w 0x11cc05287290b2d 0x185c00088991116 0x23fc32640a59196 0x1bd439d873f0dba)) (q (w 0x25e14c83e7012e 0xd4404a815102fd 0x2cc079824500fa 0x25c2a280f900b2) (w 0x21dc45f851b0c2e 0x444c888b1196 0x35e45c855d1096 0x339a06fc0df0465))))) (q (q (q (q (w 0x39c29280df01ae 0x13bc27884f30f8a 0x2943be80f909da 0x3c17f888b0b12) (w 0x252c68786c4814b 0x1d3c37786a511fe 0x29406bc6350eb2 0x21dc465851b0c2e)) (q (w 0x212c0838105117e 0x444c800f05fe 0x2a5c2fb82ce814b 0x39c4f781f50ed2) (w 0x19cc27684f30f8a 0x260439d40eb9466 0x120c63388b10c2a 0x3ac2bc86730002))) (q (q (w 0xbfc42580a50732 0x10c022888b001e 0x272052c06510c6 0x22c42c388b90766) (w 0x1f1400180e703ea 0x18bc00784ed09e6 0x252c68781a0813b 0x1bbc35288ff080e)) (q (w 0x27431a87590e9e 0x226445f851b0c2e 0x3c17f884b0002 0x232c07e8034813b) (w 0xbfc4258105013a 0x29400780011132 0x114021886300ca 0x3cc08880d2806b)))) (q (q (q (w 0x2cc2c088b1007e 0x22e416b80f90b16 0x146c2c48617012e 0x222c0738877117e) (w 0x171400780011132 0x162445c8059008e 0x7d427884ef0a8a 0x1f14073813d09da)) (q (w 0x232c11788c909e6 0x3c00080f91116 0x7742288070808f 0x19a43a4823519f6) (w 0x39c023837b0466 0x13bc27884f30f8a 0xa6445f887709da 0x8bc46486170a36))) (q (q (w 0x444c88cb001e 0x232c28d861701ae 0x41c08288bf10ee 0x444c822f1192) (w 0x255c2148578808f 0x2322023c88b008e 0xbc202cc8630a46 0x39c1c881f50242)) (q (w 0x16427684f30f8a 0x222c43180471096 0x10c07c8045006a 0xca41114065801e) (w 0x125c26c8739046a 0x22e405e85bf071e 0x165c28e84710b12 0x1cac46a8b1104b2))))))))) (q (q (q (q (q (q (q (q (w 0x18d43a7875711fe 0x146c02c861700ca 0x3c45f88771196 0x444c888b01f2) (w 0x11401a80471096 0x15e2032c8630086 0x23041c9860118ce 0x11c42580650ce6)) (q (w 0x3e4431800f1116 0x10e01a80450086 0x10c01a8083001d 0x243c65180a6806b) (w 0x1662021c00f10c6 0x33ec3b4808d13f2 0xdec59284510a86 0x5cc46588bf10ee))) (q (q (w 0x11bc00f840a808b 0x1540db82b907ce 0x165435282d91292 0x4143b2876103ba) (w 0x1143c988d50e92 0x21dc27684ef09e2 0x185c14c851b117e 0x39c414834b0682)) (q (w 0xcf4007834d0f8a 0x226446585451116 0xb6c393401f8002 0x67c28d84730b2e) (w 0x22e41c286d70d86 0x222c45f85890f26 0x1932022c8cb0a36 0x11cc2c485971242)))) (q (q (q (w 0x1340aa40478a36 0x1df406f808700ba 0x1a6400b807d008e 0x21dc36c86d70e82) (w 0x222c0738545117e 0x1262026c8cb1132 0x166202ac44d0dd6 0x11442a18cfb0466)) (q (w 0x5cc0b7814f009a 0x39c41485450dc2 0x22fc36b8699002e 0x8cc0bf404d90ee) (w 0x2ad4043809b02ca 0x1144023877d0526 0x1b643a0804d0582 0x3e4082810700aa))) (q (q (w 0xd2c3e2801f008a 0x232430b834d0682 0x243c17f884b0086 0x218c007812f117e) (w 0x232c4458035067a 0x2c2021c0011132 0x16b42cb84ed02ea 0xd343e280e71052)) (q (w 0xdec46a87630e56 0x218c147800f076a 0x146c0218035067a 0x232c44580851192) (w 0x11a026c0011132 0x119c3be8cfb08a2 0x185c37081f50456 0x222c073822f1192))))) (q (q (q (q (w 0x2ad4043846680cb 0x1144023877d0526 0x3e43a080650582 0x1543e280450db2) (w 0xd341a0834b003e 0x22fc11788c90c2e 0xcf4431800f025e 0x2264465888b006a)) (q (w 0x7e02680430002 0xed4149861b0511 0x1f141c8811505e2 0x7c4258059069a) (w 0xcf4431800f0086 0x28c042401f806a 0x7c43188c90542 0x233c00888b88087))) (q (q (w 0x10c1a687c5017e 0x3c000888b003e 0x36c2008c03510c6 0x1f14008890f00f6) (w 0x2fac45c401f869a 0x18c41568ce90b0e 0x11dc1ce88b1001e 0x338c56a4043899a)) (q (w 0x13341768043075a 0x2324651839d1162 0x218c01a833d0022 0x7c01a4043815e) (w 0x310200fc043001e 0x193466e876503b6 0x114414c85871172 0x92c5c6806c808b)))) (q (q (q (w 0x31c0b58c110c0a 0x4fc674814d093e 0x20a43b4804501f2 0x39c0f980831162) (w 0x218c465800f0006 0x1f143178011067a 0x1d0430b851b069a 0x232c00f80550db2)) (q (w 0x22fc1a580011132 0x7e01a80430682 0xbfc6288ce91a11 0x218c008801f1096) (w 0xb04607401f801e 0x10a462185eb0b8e 0x22c42c388b90b82 0x19cc05f800301ce))) (q (q (w 0xd343e2801f001e 0xd400880430c5e 0x64205401190c6 0x1f0c36e87070566) (w 0x270200cc37f07d2 0x163200fc299105e 0x7c0f386cf0e66 0x158406081b30032)) (q (w 0x127425983cf07c6 0x17d412f808108da 0x2dc12680bb12f2 0xa4427f800d00ea) (w 0x146c097819d0efa 0xc84083810501f2 0x1f1446480e70a22 0x22642a2888b032a)))))) (q (q (q (q (q (w 0x3c46580110002 0x660ce877c801b 0x1b8441481770bea 0x39c288800d067a) (w 0x440ca87c51192 0x74c615400d801e 0x13fc5b283d7044a 0x64073813d0a22)) (q (w 0x3468182051172 0xc8407c81950f8a 0x22641d3800f1116 0x2324465801105ae) (w 0xfcc66a400d8002 0x22e200cc3c9004a 0x7cc0128587171a 0x21e43018add0032))) (q (q (w 0x48c5e08bfb0c32 0x22c40ca87c501ce 0x3c464800d0006 0xd1c084400d8022) (w 0x4bc14c837f001a 0x232c28d8011001e 0xa1a006c0011132 0x7e04a801981b6)) (q (w 0x345201ac1950021 0x2b7c160404380d2 0xa2c41081fa808b 0x3c0738a27065e) (w 0x1361cf8b82808f 0x11a02ac51109fd 0x11600883a7008a 0x55404a814f02fd)))) (q (q (q (w 0x204043887908f2 0x10c0268055008a 0x1df408a80e70caa 0x34425800f033a) (w 0x1f1400885450002 0x11fc537400d806a 0x27bc03a85f4808f 0xd43e2800d001e)) (q (w 0x156008819d0efa 0x99432c8ab50581 0x39c313822b13ba 0x1a4040804480b3) (w 0xb40ce877d001e 0x3401a87c50022 0x32940448da8805b 0x27e443c8059029a))) (q (q (w 0x3c0738b6f005a 0x1df401a87c5001a 0xe9c02a8205033a 0xb432140458022) (w 0x83c24580890ca2 0x1f14022800d0742 0x440ce877d006a 0x640a3400d801e)) (q (w 0x640a0401196b2 0x243c04989f90a7e 0x33ba016c00f10c6 0x7c2b140358b9a) (w 0x7e14880751852 0x25cc66582271991 0x2edc2a840458ce2 0x30a400f817d0136))))) (q (q (q (q (w 0x1df4249829100ea 0x229c01683a70322 0x154200fc00f001a 0xac6508a271992) (w 0x39c6238505026e 0x20ac04781768057 0x34453802b13f2 0x7e00f87c5001e)) (q (w 0xc0c531829f1a11 0x60200fc00f003e 0xe2a016c161013e 0x229c34489871942) (w 0x23bc6894055801a 0x5140a080c90032 0x1544318205068a 0x3c425801f0f8a))) (q (q (w 0x2aac01284ae8033 0x5041028689130e 0x7c00c850501ce 0x66007800d114e) (w 0x23244b388e100a1 0x218c5ee866b0dd2 0x3445387c500aa 0x2aac01340518532)) (q (w 0x39c2828689130e 0x9c1028158804f 0x7c00c80f900a2 0x3c00688a71096) (w 0x3402288a68033 0x2d1a00cc0191196 0x15e400f4027805a 0xa4c1de402d9116)))) (q (q (q (w 0x2d8c0d8405185fe 0x1dcc1c782410492 0x2aac2ac8a29004a 0x1a2458f8d09130e) (w 0x229c007801905fe 0x26dc6734059801a 0x7c1c58bb708be 0x3445386891116)) (q (w 0x644431405980b2 0x1663be805900cb 0x2ac034c3c719cd 0x222c00f84931a76) (w 0x229c3e2802d00b2 0xa6c33d406d801a 0x299411a814904a2 0x11e40c0870311fe))) (q (q (w 0x26c3ac874f06f6 0x270c22885311a62 0x45403684ed176e 0x185c02c805110c6) (w 0x15bc36388c9069a 0x229c00788cb005a 0x1463e28019001a 0x14bc23d85df171d)) (q (w 0x229c016867100b3 0x1b2028c051001a 0x344538051176e 0x34423d80fa80a3) (w 0x311c073802b0aa2 0x14433580190aca 0x66007800d114e 0x149c01680691115))))))) (q (q (q (q (q (q (w 0x34453801f1942 0xb42828018805b 0x6600688a700a2 0x9e07189f9004d) (w 0x1df40c8805510c5 0x1fd4032402d8f8a 0x33a41bd868e80a3 0x454381813f0752)) (q (w 0x270c013884b0eb2 0x327c1388347030a 0x1fd42a8886309da 0x2f44464848d003e) (w 0x3c00c800d114e 0x9c0f98ca0804f 0x229c016877d1196 0x9e0078019001a))) (q (q (w 0x34f4400844b1941 0xb603b848f0fea 0x7c01682050021 0x229c013801900ee) (w 0x2eda00fc00f001a 0x1dc00f81150666 0x3445380270032 0x1dc24787cf001e)) (q (w 0x3445380270032 0x229c00c8daf001e 0x275c422400d801a 0x1d418d8010801f) (w 0x340ca83228023 0x4600887708033 0x7e3d2833b1165 0x332013c3630f2d)))) (q (q (q (w 0x49403e402d821a 0x19618d802c80ab 0x574002879d0c5a 0x196073806480d3) (w 0x32a036c2b10f19 0x1c640a851f032e 0x3400084df10ad 0x20451385f480eb)) (q (w 0x66c03a408380d6 0x1d45d1889080eb 0x220a03ac001001a 0x224c042c5890006) (w 0x3403a8005112a 0x1444a85870002 0x1d6000800d00ea 0x1fe2046c3050c19))) (q (q (w 0x146c46e80730aea 0x24e157800c80e7 0x1b7437787630035 0x1c7c38c871d0d6e) (w 0x78c08188b700e6 0x25e305800c8037 0x6e30b851b0035 0x87402681c30551)) (q (w 0x1ac2bb404d8522 0x20c03e404d809a 0x19543b8804d024a 0x154026406b8f66) (w 0x19543b8806b01e2 0x20dc18281990f66 0x214400083e90036 0x34002885d10be))))) (q (q (q (q (w 0x216403a8867031e 0x4cc3f7805a80ab 0x1adc36e8199035a 0x1cc1c183ed0e9e) (w 0x35e4014801b03c6 0x216c41b82990206 0x15442a800302e2 0x217442f88670c2e)) (q (w 0x19b4342885910a2 0x1d40068005012e 0x6e0068ba30126 0xa64268cdf1a71) (w 0x63445180711081 0x19dc00d80290336 0x3403a80970d06 0x1a0c336801b09c6))) (q (q (w 0x340b8800d012e 0x5e00b807c8037 0x1842014c5890035 0x6c0068bad0622) (w 0xc45a4055825e 0x1d4442e405b911e 0x66c006800500aa 0x15600680050c7e)) (q (w 0x1444439836d0061 0xc62d1800d0cee 0x6a014c02900a9 0x154001885b0b0e) (w 0x340148bad10aa 0x1c64dd800c80d7 0x2a035c19b00d5 0x2e8c44f400b8006)))) (q (q (q (w 0xa403585870016 0x6e006801b00aa 0xa600282e31179 0x1f0202ac58700b5) (w 0xc8c034806b832a 0x1a6006801b000a 0x6c49986130019 0xb6073802c80e7)) (q (w 0xb43d981930021 0x24cc00686850f1e 0x252a008c0730036 0x1ce14c82b717b6) (w 0xd6413c804119ed 0x341fe87830a22 0xd1c03940418036 0x41c36e80410f4a))) (q (q (w 0xc840ca87c3020a 0x2343c6851b06fe 0x1a400683fd0f4e 0x400d80270022) (w 0x307c01680628083 0x19dc00d80638f4a 0x1b740394075801a 0xc843e18105020e)) (q (w 0x146c0ca834706fe 0x20e000801b004e 0x20c3c680650f61 0x19600d800d032a) (w 0x194041c5090f4d 0x440208075001a 0x5a032c01b00d2 0xaf414e80d5024a)))))) (q (q (q (q (q (w 0x8e40d686af06fa 0x8844a486f30dea 0x16ec12888d509de 0x1d8c4e186330872) (w 0x1c0c35288e10e4e 0x1c7c38c88dd0e3a 0x341828347034e 0x400d80270a36)) (q (w 0x1341ad40178c2e 0xfa42a284c101f2 0x161400b404d8a36 0x6543c18655009a) (w 0x275c182879f0f4e 0x34020807500ca 0x6c013801100d2 0xb43d840178002))) (q (q (w 0x342c48322805b 0x236417740418036 0x13608a8b4506f6 0x1e72020c041002d) (w 0x3400280658b12 0x2bd2034c01b002e 0x4fc47c84b51452 0x1f0431680310a22)) (q (w 0x2114190819501f2 0x5c2048677118e 0x400d80270082 0xc6006800500d2) (w 0xc1c026862d1a19 0x1401880231176 0x9c28d8041002e 0x3403480010036)))) (q (q (q (w 0x5c6ac80170b12 0x34171800d000a 0x8e2ed807c802f 0x9c006851b0105) (w 0x1e6a018c0010036 0x18a020c7950006 0x3400d801100e2 0x1d943528072809b)) (q (w 0xc845d08105020e 0x6c01387a7032a 0x3428483470002 0xc6018804d0022) (w 0xc6c4eb81950059 0x34008803100f2 0x4600682e30036 0x1428d80551179))) (q (q (w 0x34000801b004e 0x3400d80c2805b 0xc8c2c383248063 0x6c0068bad009b) (w 0x6429487c080c7 0x3400288891176 0x14443df40198036 0x1cc19e8a390c8a)) (q (w 0x1ba430a8967032a 0x26ac1f68749020a 0x16c350837f0642 0x6c0138299002e) (w 0x19dc00881e10002 0x18c00c8587001a 0x5c008802d0062 0x22342c3801e8003))))) (q (q (q (q (w 0x4401880190002 0x2132000c0170036 0xc4000807113ae 0x14d43d34001801a) (w 0x34002879d0f1e 0x6c02640198036 0x660068bad0032 0x34002801d1179)) (q (w 0x7429a8054803b 0x10200cc62f0032 0x6c002879d0b0e 0x14007401d801a) (w 0x161c4eb806c801f 0x400c801d001e 0x4400d8017001a 0xa12000c00d05c6))) (q (q (w 0x4006801b1746 0x3624380128003 0x1f2007c50d0979 0x12042ea40119506) (w 0x1acc008401396f6 0x22008c4910526 0x11d447b802509d6 0x33a00bc5051282)) (q (w 0x13dc09840198a66 0x6e0018919085e 0x76338805908c1 0x7e59e83c314b5) (w 0x9641482c30011 0x2eca016c05d00f9 0x40e4830f06ba 0x3b42c7811a8063)))) (q (q (q (w 0x41f0849b0676 0xfec5f6807c8083 0x9bc21f404d90d6 0x233a02ac0010c1e) (w 0x13445c80410676 0x126c224800f07c2 0x4274800100aa 0x418e86468083)) (q (w 0x15418e812c80ab 0x434a40558002 0x4076803080b3 0x42ee888a8063) (w 0x3742e28c3480b7 0x4288831d08ba 0x16846158b670c72 0x340c2d188b90aba))) (q (q (w 0x4018833b00b6 0x18e00085dc80bb 0x212c00080490af1 0xcec02d806300ba) (w 0x28bc00740318062 0x199c3f68bfd06aa 0x401880631196 0x17624289f88063)) (q (w 0x56a018c03106c5 0x23dc05c837700aa 0x140c00f8b3d14b6 0x407680310232) (w 0x7c4dd8862803f 0x410684e90082 0x55400082be803f 0x35442ec831306a2)))))))) (q (q (q (q (q (w 0xc6000855d0b42 0x22ea020c0010311 0x232402080050bfa 0x1a607a852a80ab) (w 0x7e431801f0c51 0xd4423d85cb0f15 0xda42ff86230596 0x140c2d1867d1956)) (q (w 0x4464801f114e 0x328c31d8052803f 0x7c1d380030b46 0x7e02a89bb1192) (w 0x406c84c906e9 0xd7416a8275054a 0x7c31780ed061e 0x1e8c00080538392))) (q (q (w 0x1b600084a080ab 0x154038c20d0f45 0x1341a840558002 0x126c435807d0b56) (w 0x28c00083e10686 0x13602a83630676 0x116a039c00105d1 0x32b40a889791042)) (q (w 0xca03ac181074a 0x3192019c00103a2 0x167c0a789ab126a 0xffc2f486590072) (w 0x9423f83c500be 0x192c2a2868b05ae 0x11b459140398c5e 0x25e410483cf0b02)))) (q (q (q (w 0xea42b485c503f2 0xe419e82c704ae 0x7c32582d700ea 0x157419d888b06fe) (w 0xcc03e80950456 0x407680730086 0x340c0ca88b90f8a 0x1c0c37788e105b2)) (q (w 0x1d84445877d01f2 0x6743c987650ebe 0xcec28d837f1772 0xdda019c863003e) (w 0x15742828929183a 0x17465640398002 0x1df404d80470bc6 0x1f1465085570322))) (q (q (w 0x15742e185a10072 0xb5c23d85891172 0x2e9427280090c96 0x222c019811901da) (w 0x13443180010676 0x3332019c7a300aa 0x57c0124039854e 0x1c401940478002)) (q (w 0x83402940338002 0x1104265404d8002 0x126c1ab83e10a76 0x284a029c001004e) (w 0x2aba02ac00103a2 0x1544fc887900e6 0x2ca4331842d0bfe 0x15745da86250612))))) (q (q (q (w 0x7c31785891172 0x232c44580ed05ae 0x114000833b096e 0xcc02688cb00a6) (w 0x38413a40338f46 0xbec20c4045854e 0x4034404d8002 0x229c0cd803280a7)) (q (w 0x2a5453d818680bb 0x85424a839504c2 0x218c17d828f037a 0x7241e582d700ba) (w 0x13f2018c0010062 0x402780570522 0x218c0e28032809f 0x226401882630376))) (q (w 0x402240318002 0x8746548214808b 0xbec022828f092a 0x15e43180010392) (w 0x394465405d80ba 0x28202fc37b06fe 0x402583731052 0xd3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,1876169),(2,2040039),(3,140203236532264),(4,14631420108),(5,136904566374472),(6,15101280465),(7,16980353230),(8,905329638510837905),(9,17181712585),(10,136901613223976),(11,123708548292756),(12,17114603677),(13,1148556458545889481),(14,140203236565217),(15,1876092),(16,7674764375102713897012),(17,1026930676136460420),(18,927844887868637329),(19,14362001432),(20,16711139430),(21,1117016413183352965),(22,689131017068421252),(23,118211392716932),(24,1117018607441076264),(25,136354810224664),(26,1148544912465666214),(27,12281454644),(28,986406525827440692),(29,9335047911177784369204),(32,2039848),(33,1116976830026489993),(34,12349374611),(35,927847636647706769),(36,127008962437172),(37,10537312308),(38,106113879220264),(39,74961850325703955430187017),(40,9150598492535375765521),(41,15369691269),(42,15369781381),(43,136354810298408),(44,2039961),(45,139101643939912),(46,1117018616702099496),(47,9150598482630644588599),(48,127008761323727),(49,16980582553),(50,1035911482078208024),(51,110510113611816),(52,9150431827460374011944),(53,1035913683048079425),(54,15101075640),(55,84121834528808),(57,86321730322579),(61,110511187370024),(62,9798992004),(63,7379382251952721133609),(66,1031441969324933161),(69,136902620020800),(71,15100780691),(84,1035951066040573993),(86,8043717261627418091656),(90,140200686117036),(98,9408744807232529891380),(116,828746453807570996),(118,10268876852),(119,8117414167029220417588),(122,10000310324),(126,140204377432257),(127,63140905975320217622819762066220875804),(135,100615582834820),(137,10268893316),(147,936850986806395013),(154,120960373202996),(156,689133765310586932),(170,12483674284),(173,1013423726082072711),(175,106115556941876),(188,262472305979671135590703185948),(189,38386002167939151762148302034351611929),(215,1013389640147730472),(224,95118829191208),(226,136349911359513),(227,90718635196456),(228,125905154768936),(230,136349912072257),(231,1035937878343417897),(234,1026915284114505769),(235,15101255833),(245,96218475716648),(246,127005338427432),(247,100616522227752),(249,112713432015001),(254,819750800901324841),(262,12953264180),(266,828759099600830504),(268,828753601908244520),(269,1040432680737505320),(281,12953575596),(293,138554371768461),(299,103915527053364),(302,12819341489),(305,123709487816756),(311,136901614051380),(313,828757448319205416),(314,828760198978109492),(315,16980123805),(318,846777896961998900),(322,15033171992),(327,12953460776),(328,11879456808),(330,9150449853405433364521),(337,12282388532),(338,12550823988),(352,14832746653),(353,923341288241266833),(360,106115557072948),(361,846774597487591476),(362,846777896022474804),(369,2089209),(371,1026874047126208537),(373,77378373754336014173110312),(378,106115288719412),(379,101717106917416),(380,101717107744820),(381,106115287646248),(388,9408879935012694573097),(391,101715093651496),(399,120960373170228),(411,123709152272436),(412,140200014716980),(423,828760199582089268),(427,118211258556468),(431,139101174472756),(437,118208037281844),(441,103365100068916),(454,140204712927380),(465,140204712501300),(476,68916889231292180689297460),(479,125357748543540),(484,112713431982120),(485,15369609380),(490,115462210887732),(492,828760199649271860),(497,1026932878649892996),(512,1148557006153965620),(518,8117436673482283974708),(519,1116972981668618280),(520,1031427681042202664),(521,1117019716550607063),(535,1148556458747240655),(536,8117450199125244149812),(551,109411407282228),(556,846777895552704564),(562,139100570230836),(565,869295894293446696),(577,9408879935014238224577),(580,8302025709209892561029),(592,123708011642932),(593,136352327540765),(605,68916446482412814499717262),(610,13154541620),(611,103366442246196),(621,314474552489432276284576555037),(622,1031425481684066356),(626,123709756219444),(634,10537312390),(650,125907839983764),(652,824242853374230568),(662,120959769190548),(672,950360687451996212),(678,138546787024920),(685,824242854515867700),(693,1013422629590343732),(712,68916151104795462822035496),(713,136354474762265),(720,127008962355252),(723,16711606324),(731,76171108312835801694470319),(734,56221839806623085169639464),(745,14362132566),(754,136349911621657),(775,140754199715892),(780,14698127508),(784,140204712902876),(786,140203236565127),(796,136349911621697),(799,136904633532512),(809,9408970011955728621740),(816,140754602811564),(817,77078245336349749439611014),(821,2072801),(842,16711360564),(880,120958896808083),(883,7674638263315883761806),(926,828746454008397840),(929,1491011),(969,38388006882169101574660118),(987,1148541615004549255),(1034,38388006882169101775986713),(1040,923334691171475592),(1044,120409140994196),(1045,86321931665544),(1072,1724914395572043824),(1078,127007083176069),(1084,136349240836228),(1091,1026930673116053545),(1108,16912449632),(1110,126459138613289),(1127,136352864460841),(1130,1720444885033271358),(1135,3383607),(1136,3416445),(1143,9150274186628532019249),(1149,17114833101),(1151,3383679),(1163,38388006873149807222194205),(1170,17114833145),(1184,123708817088660),(1186,136349710721076),(1207,110513267875975),(1212,114360954527880),(1219,15101173953),(1221,16711688244),(1228,14899929238),(1249,1711437685778513980),(1254,77380550641284494938177735),(1255,833265998501306502),(1276,136349710737540),(1280,8781690634858846077128),(1290,15237402456538739040278),(1292,8781681617762845589669),(1296,123709488177345),(1301,16711950520),(1330,1720444885033402430),(1331,136352864460901),(1341,136354408882380),(1354,136353871487108),(1357,106115154288692),(1369,1026936177184374916),(1370,113811265822860),(1380,136352864444457),(1384,1026935627428962436),(1386,136354877710377),(1387,1153027620231151761),(1390,136354073288905),(1412,1035953271506206761),(1413,114362699792517),(1418,114360954527884),(1427,936845489248256133),(1434,110513267875973),(1435,101165338640531),(1454,101165338624135),(1457,129757876101284),(1476,1153045214564941969),(1477,707149264204210309),(1478,127008761307337),(1489,2040033),(1490,125909182554260),(1494,2040001),(1496,1040453574143393927),(1498,140203236565190),(1499,136354543149262),(1521,932355635596632200),(1535,1035911483957256216),(1544,113812205420694),(1550,130857387704455),(1569,77078319199902630703136940),(1571,123708212748441),(1572,101165338624023),(1595,855785096552194183),(1616,136354543165644),(1619,136349106315289),(1632,900819987944882217),(1642,936859236700463239),(1643,136352327540761),(1646,127007486189734),(1651,136354743263273),(1656,136354743509065),(1664,127001042673703),(1665,314467903397401870129397424169),(1666,1144040757645844521),(1724,38388006895679900456771609),(1726,846779544820154508),(1727,86321931657268),(1728,1035953273653952553),(1741,9187491968584946090036),(1746,123708548292741),(1751,17114603721),(1754,38388006895679900658098201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x147c034833d01fd 0x6446587930a42 0xb5c3a181cd031a 0x1d3c2a288bf025e) (w 0xfa450a81970efa 0xc400f81031116 0xf2c02f80330006 0x66000805d0392)) (q (w 0x1c1c31b81790815 0x16041f28a150e9e 0xcf412b81ed009e 0x14145c480690bae) (w 0x65c0e6818d0efa 0x1e4c28b85210a3e 0x15a42cf88cb079e 0x22e42ae8b63003a))) (q (q (w 0x7c1e5805f0032 0x72409782d70e86 0xc4081888b117e 0x1742a280330006) (w 0x233c00cc0570002 0xe403e401d8006 0x2a545d884d1089e 0x126c20980550a6e)) (q (w 0x7445c80010aba 0xffc2c0401d9132 0x2b2018c07f007e 0x6643be829308fe) (w 0x286201ccdb510c6 0x198c02284c50ca6 0xc2414a806102f6 0x232c2418625176a)))) (q (q (q (w 0x170c02a80310072 0x157416b801f0b42 0x222c00c85891172 0x151428a86190012) (w 0xcc097801d096e 0xfe000804b0006 0xc42be897903f9 0x92018ca01183a)) (q (w 0xc42e285c304ae 0xb5c0cb877d0926 0x157402a804b025e 0x22e401f88a7096e) (w 0x64019801d0b12 0x7600080031116 0x17c427385c30011 0x24414984931712))) (q (q (w 0x1a240af840d02e6 0x168402a801d10c6 0x642c488b90aba 0x2e9428280031116) (w 0x4025803f114e 0x124c0108ad6803b 0x229c344818b0efa 0x218c2d08233031e)) (q (w 0x22e400e87c5031a 0x64001888b0b12 0x218c4c380010066 0x1f140c788a7031a) (w 0x31da00cc033003a 0xbdc10a821904ba 0x137443c800103de 0x72417b8411008a))))) (q (q (q (q (w 0x400c884b0546 0x417a84a0803b 0x222c2c4801c8043 0x212c02488b90006) (w 0x1e5200cc0010032 0x7600080190d2a 0x4002869500c9 0x76001801c804b)) (q (w 0x7400c80250081 0xdac01782c0803b 0x96000849b026a 0x1aa017c19b1109) (w 0xbc0548589004a 0x14c0208003000a 0x9600c8ba30032 0x2252017c0410031))) (q (q (w 0xbc00c8005010a 0x73a00ec01d004a 0x640018005175a 0x1cf200ec01d005e) (w 0x4681879504de 0x9bc6248792804b 0x1402580250f3a 0x428d819d06fe)) (q (w 0x340c0ca87b8804b 0x96002802500d6 0x1e52018c001066d 0x1a0c307879d0b12) (w 0x40028025050a 0xce0058018804b 0x1401985890c7d 0xbc00180251af2)))) (q (q (q (w 0xdfc00e801f0032 0xb8c34a87a6803b 0x7e00e80010032 0x7c2c4819b0015) (w 0x640148019005e 0xc660400b803a 0x140058845005e 0x262c42e400b8032)) (q (w 0xc017808b0b12 0x40058019000a 0xc2d380188007 0x3a403e40038002) (w 0x2e0008d7f16ba 0x9f200cc00104e9 0x4168401d8002 0x9600082d2803f))) (q (q (w 0x12a017c00105a9 0x407a40338002 0x11600082a4807f 0xc7a024c00106bd) (w 0x44a2404b8002 0x14e0008256809f 0xd3a02ac0010671 0x41d140578002)) (q (w 0x17e00083b880bb 0xf52030c001077d 0x417340658002 0x1ae00083d880d3) (w 0x1162038c0010801 0x413140758002 0x1fe00084c680f3 0x1502041c0011b35)))))) (q (q (q (q (q (w 0x42d340858002 0x236000854c8117 0xdca048c0010ab5 0x409c40938002) (w 0x25e000856a812b 0x119204ec0011535 0x4272409f8002 0x28e00080ec8143)) (q (w 0x9ba052c00105f1 0x46bf40a78002 0x2ae000815e8153 0x5201dc0010075) (w 0x410640158002 0x2be000830e815b 0x71a058c00105f5 0x401b40b38002))) (q (q (w 0x2de00081c0806f 0x31205cc00105d5 0x413940bb8002 0x2fe00085bc817b) (w 0x1462060c0010861 0x407740c38002 0x60008356818b 0x2a409f8b8b0059)) (q (w 0x44c59b807c805b 0x28aa054c96f166a 0x2c403640c7802a 0x326055801c80db) (w 0x552005c00b0ef9 0x20c44540cb808a 0x2e3400440838f2a 0x45c53d8998819b)))) (q (q (q (w 0x66c01387a30002 0x11aa000c8a710c6 0x19fc05c40cf8162 0xba024c049051e) (w 0x7ac067402f8166 0xfc01740cf80ce 0x33c0aa402f80fa 0xcc00e8045016e)) (q (w 0x1d402680b300fa 0x32200ec0b10156 0x1fc017403f8066 0x1e8c03488a6805f) (w 0x60018001015a 0x2ffc3cd40458082 0x14053806900eb 0x184400180450002))) (q (q (w 0x35f409340698002 0x1fe27a807d0102 0x400280691b01 0x1e8a000c003008a) (w 0x128c3e24045815e 0x1a60468045013e 0x2b7420e89cd0011 0x27e001807b0792)) (q (w 0x27c030819d0015 0x2e00180a30c32 0x2c3e284f309b5 0x1e8c3178001008a) (w 0x1a4317868b10c6 0x32c035400b8c96 0x2a034c21b017a 0x28c048400b99ae))))) (q (q (q (q (w 0x212c3d180c3021e 0x2e0208cd70016 0x7f4012822503a9 0x33201dccd50076) (w 0x12d4301849d07a2 0x2c2c01d404b8096 0xfc45c684770c0a 0xc025800f19ba)) (q (w 0x22c42c388b90077 0x22c4564800305ae 0x212a025c003009e 0x1e8c0258091806e) (w 0x335c005808d10c6 0x3e4039802c8097 0x6741bf877d0f26 0x6543e287a3009e))) (q (q (w 0x218c00080910a36 0x1e6a016ccd70096 0x752025c00300c6 0x16403a405780ae) (w 0xb40058003000a 0x140058b090336 0x1792005c003005a 0x2b43d188c904ee)) (q (w 0x2b43d1402d8016 0x2cc3038ab280c7 0x134019801d007e 0x2c4031818f0f8a) (w 0x2a00ec0030016 0x44653403f80c6 0x752026c0ab0dc2 0x2ad404986e70102)))) (q (q (q (w 0x1df414980110136 0x2b7402682c10332 0x1f1401980ab1052 0x3042008c003031e) (w 0x12ec01e84b502ca 0x2ad401c847f00fe 0xa4c02382c30136 0x4403081990efa)) (q (w 0x1f1405580331052 0x40c3c9837b031e 0x4005851b007e 0x6001801d005a) (w 0x18c425809d0bc9 0x2c5d6800b0002 0x2e00188b08003 0x228444f85870081))) (q (q (w 0x229c0018001000a 0x2e8c45840018002 0x44a008c0030002 0x2bc0a0814700de) (w 0xcc00b401d8146 0xb60eb8000802f 0x9c0168ba30f45 0x1b400040278002)) (q (w 0x240a9816e805b 0x17142e1805302aa 0x208412580870bda 0xc1488493035e) (w 0xf603c80008073 0xfe5108ac900d9 0xf401f81c510c5 0x2e8c00880270002))))))) (q (q (q (q (q (w 0x161c06340278002 0x401388990ba6 0x743d140278022 0x1b842078038803b) (w 0x3fc0cb833d0efa 0x21dc45f85450e9e 0xcc282815d1192 0x340453240398002)) (q (w 0x237c47f8a1505c2 0xf401c81c4807b 0x22e440a85210a3e 0x222c00b81cc8073) (w 0x4bc00880010b0a 0xe61bf81030072 0x42a2866b1151 0xf43178038807b))) (q (q (w 0x760488027003a 0x7600e802d10c5 0x2a40a080950045 0xc051814716ba) (w 0xb6303805e804f 0x9a01cc0a3027d 0x90c0ea4027814a 0xcc0b980c5004a)) (q (w 0x19ac00040258006 0x1df403b8be2807b 0x13b448b805104da 0x14b465080090f8a) (w 0x2b44318097002e 0xfe00080a10146 0x23bc46a833d10c1 0x181c4158517004a)))) (q (q (q (w 0x27e4568807d0aa2 0xac2828c470062 0x403080ad10c6 0x12244fc40258006) (w 0x270c02184ed0072 0x1d7c0c888e10efa 0xd24051800111aa 0x2c9a015c0ad10c6)) (q (w 0x9c4011877d0136 0x2edc48b815b04da 0xac28b855109da 0x18401287c5001a) (w 0x405180a1007e 0xdfc00e803d011a 0xc3d180ad10c6 0x363d180271096))) (q (q (w 0xc029802d00d5 0xf8c0ea80c08047 0x26458a81270112 0x124c0118225045a) (w 0x141401981970efa 0xa540e68003002e 0x4bc00e8001074e 0x4c564400d801a)) (q (w 0x218c0088689003a 0x62006c001001a 0x218a008c00300ae 0x340008021006e) (w 0x218a000c0011746 0x54022400d80c6 0x2cc04280648027 0x2bc03d814313f2))))) (q (q (q (q (w 0x14e43104015809e 0x174330800f0012 0x446588fb0cce 0x543d1400f9192) (w 0x5e0058a67002b 0x1f44a087b70035 0x164c6d2808f0066 0x5c465800f0c5e)) (q (w 0x5c09781cd0002 0x1642007c00b14ce 0x28c009806900de 0x3c45c80150f46) (w 0x4e0cd86390006 0x232c00780071171 0x1040008013114e 0x3e00088ca800f))) (q (q (w 0x2e403380bd0169 0x19cc14780bb005e 0x1c431888b0162 0x1c40244013801e) (w 0x5e0018cf0802b 0x7c05b80bf005d 0x5c45c8c430452 0x218c058828f002a)) (q (w 0x4c001800f000e 0x16446540078082 0x22c2007c0010f4e 0x4e001808d0096) (w 0xea00ac587000d 0x1e8c02d88b90146 0x1c009808d002a 0x4c492808c8027)))) (q (q (q (w 0x540054013801e 0x7f44e785b68017 0xfc43028cd50022 0x244368b8d006a) (w 0x18640f985c115ba 0x18bc005888b1172 0x1e8c00380030066 0x229c31c800c8017)) (q (w 0xb8c00780130016 0x3c02a800b801e 0x2e005808b0f46 0x25c004838d085d) (w 0x2c05180a10106 0x1e8a004c003001e 0x26007800905c6 0x22d446580051a09))) (q (q (w 0x2e0018001000e 0x2b52004c19b0011 0x22c4004886301fa 0xc003800b05c6) (w 0x2417188a68013 0x221c01440098016 0x36bc005400d9116 0x4003800d0012)) (q (w 0x22b400340018006 0x1a002c0050006 0x4002800319ce 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h120 h122 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z986,Z1811,(R u121 Z2941 121)⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,Z1219,Z2048,Z3306⟩,⟨Z521,Z1427,(R u106 Z2366 106),Z3618⟩,⟨(R (R u79 Z772 79) u80 80),Z1562,(R (R Z2645 u116 116) u123 123),Z3917⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1251 57),(R u121 Z2102 121),Z3333⟩,⟨(R u79 Z551 79),Z1443,Z2399,Z3739⟩,⟨Z830,(R u79 Z1598 79),(R Z2776 u56 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z446 65),(R Z4157 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1316,(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨(R (R Z614 u80 80) u108 108),Z1507,(R u79 Z2428 79),Z3825⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3954⟩⟩,⟨⟨⟨Z174,Z4074,Z174,Z174⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R Z3262 u123 123)⟩,⟨(R u106 Z495 106),(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3566⟩,⟨Z704,Z1540,Z2541,Z3883⟩,⟨Z945,(R u106 Z1758 106),(R u120 Z2899 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u52 Z1008 52),Z1818,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,(R u120 Z1223 120),Z2052,(R u120 Z3310 120)⟩,⟨(R Z533 u15 15),Z1431,Z2370,Z3654⟩,⟨(R u79 Z776 79),Z1580,(R u52 Z2657 52),Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u121 Z3144 121)⟩,⟨⟨(R Z401 u80 80),Z4139,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1274 121),(R u106 Z2152 106),Z3353⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),Z2413,Z3759⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1628 u28 28) u64 64),(R u120 Z2793 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R Z3210 u122 122)⟩,⟨⟨Z459,(R Z4165 u60 60),Z459,Z459⟩,Z1328,(R (R Z2217 u108 108) u123 123),Z3495⟩,⟨Z618,Z1516,(R u16 Z2450 16),Z3861⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120),Z3960⟩⟩,⟨⟨⟨Z178,Z4080,Z178,Z178⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z3293⟩,⟨Z499,Z1384,(R u101 Z2320 101),Z3574⟩,⟨Z717,Z1544,(R (R Z2591 u116 116) u122 122),Z3899⟩,⟨Z967,Z1773,(R u120 (R Z2906 u116 116) 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,Z1851,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1227 120),(R u120 Z2056 120),Z3319⟩,⟨Z542,Z1435,(R u106 Z2374 106),Z3666⟩,⟨(R u16 Z791 16),(R u79 Z1585 79),(R u37 (R u21 Z2716 21) 37),Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4145 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3420⟩,⟨(R u16 Z566 16),(R u85 Z1482 85),(R u79 Z2417 79),Z3773⟩,⟨(R u85 (R u65 Z875 65) 85),Z1643,Z2797,Z3945⟩⟩,⟨⟨⟨Z150,Z4065,Z150,Z150⟩,(R u21 Z1131 21),Z1958,(R (R Z3234 u59 59) u64 64)⟩,⟨Z473,(R Z1338 u122 122),(R Z2222 u123 123),Z3517⟩,⟨(R u79 Z648 79),Z1529,(R (R Z2483 u80 80) u108 108),Z3874⟩,⟨Z929,(R u106 Z1749 106),Z2851,Z3984⟩⟩,⟨⟨⟨Z182,Z4086,Z182,Z182⟩,Z1199,Z2022,(R u120 Z3298 120)⟩,⟨(R u106 Z503 106),(R Z1392 u123 123),Z2343,Z3589⟩,⟨(R Z721 u80 80),Z1548,(R u52 Z2595 52),Z3903⟩,⟨Z971,Z1797,(R u120 (R Z2910 u116 116) 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u116 116),(R Z1867 u116 116),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z334 79),(R Z4130 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3325⟩,⟨Z546,Z1439,Z2383,Z3718⟩,⟨(R u16 Z795 16),(R u79 Z1589 79),(R u101 (R u85 Z2742 85) 101),Z3931⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u37 Z1908 37),Z3187⟩,⟨⟨(R u65 Z437 65),(R Z4151 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u28 28) u58 58),Z2185,Z3433⟩,⟨Z599,(R u85 Z1493 85),(R u79 Z2424 79),Z3820⟩,⟨Z898,(R Z1655 u80 80),Z2806,Z3949⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z3246⟩,⟨Z488,(R Z1362 u28 28),Z2299,Z3525⟩,⟨(R u79 Z660 79),Z1536,(R (R Z2487 u80 80) u108 108),Z3879⟩,⟨Z934,(R u106 Z1753 106),(R u120 Z2888 120),Z3988⟩⟩,⟨⟨⟨Z186,(R Z4098 u60 60),Z186,Z186⟩,(R u120 Z1215 120),Z2044,Z3302⟩,⟨Z512,Z1423,Z2358,Z3612⟩,⟨(R u79 Z764 79),Z1552,Z2639,Z3909⟩,⟨Z981,Z1801,(R u57 Z2928 57),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,Z1813,(R u121 Z2942 121)⟩,⟨⟨Z285,Z4104,Z285,Z285⟩,Z1220,(R u120 Z2049 120),(R u120 Z3307 120)⟩,⟨Z522,Z1428,(R u106 Z2367 106),Z3619⟩,⟨(R (R u79 Z773 79) u80 80),Z1566,(R Z2646 u123 123),Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u121 Z3137 121)⟩,⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),(R u121 Z2106 121),Z3337⟩,⟨Z554,Z1444,Z2409,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1599 79),(R u120 Z2790 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1317,(R Z2196 u59 59),Z3473⟩,⟨(R Z615 u108 108),Z1511,Z2429,Z3833⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u120 Z2838 120),Z3956⟩⟩,⟨⟨⟨Z175,(R Z4076 u60 60),Z175,Z175⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R Z3263 u123 123)⟩,⟨Z496,Z1369,(R u101 Z2313 101),Z3569⟩,⟨Z705,Z1541,Z2586,Z3885⟩,⟨Z954,Z1761,(R u120 Z2900 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,(R Z1840 u44 44),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z290,(R Z4111 u60 60),Z290,Z290⟩,(R u120 Z1224 120),(R u120 Z2053 120),Z3313⟩,⟨(R Z534 u15 15),Z1432,Z2371,Z3661⟩,⟨(R u16 Z788 16),(R u79 Z1582 79),(R u52 Z2663 52),Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R u121 Z3150 121)⟩,⟨⟨(R Z403 u80 80),Z4140,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),(R u106 Z2161 106),Z3408⟩,⟨Z558,Z1470,Z2414,Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),Z1633,(R u120 Z2794 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z3211⟩,⟨⟨Z462,(R Z4166 u60 60),Z462,Z462⟩,Z1331,(R (R Z2219 u108 108) u123 123),Z3500⟩,⟨(R (R Z640 u5 5) u15 15),Z1518,(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),(R u120 Z2842 120),Z3981⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z1180,Z2009,Z3294⟩,⟨(R u106 Z500 106),(R Z1389 u123 123),Z2325,Z3575⟩,⟨(R Z718 u80 80),Z1545,(R Z2592 u122 122),Z3900⟩,⟨Z968,Z1774,(R u120 (R Z2907 u116 116) 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1029,Z1857,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),(R u120 Z2057 120),Z3321⟩,⟨(R u79 Z543 79),Z1436,Z2375,Z3668⟩,⟨(R u16 Z792 16),Z1586,(R u37 (R u21 Z2719 21) 37),Z3927⟩⟩,⟨⟨⟨Z87,Z4048,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1309 u28 28),(R (R u106 Z2168 106) u122 122),Z3424⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),(R u79 Z2418 79),Z3800⟩,⟨Z883,Z1645,Z2798,Z3946⟩⟩,⟨⟨⟨Z156,Z4066,Z156,Z156⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z476,(R Z1339 u122 122),Z2276,Z3519⟩,⟨Z654,Z1530,(R (R Z2484 u80 80) u108 108),Z3875⟩,⟨Z930,Z1750,Z2852,Z3985⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,(R Z1205 u56 56),Z2029,(R u120 Z3299 120)⟩,⟨(R u106 Z504 106),(R Z1393 u123 123),Z2345,Z3591⟩,⟨(R Z723 u80 80),Z1549,Z2607,Z3905⟩,⟨Z972,Z1798,(R u120 (R Z2911 u116 116) 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u116 116),(R (R Z1868 u108 108) u116 116),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2093 106) 121),Z3327⟩,⟨Z547,Z1440,Z2388,Z3719⟩,⟨(R u16 Z796 16),(R u79 Z1591 79),(R u101 (R u85 Z2745 85) 101),Z3932⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z3198⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1313 u58 58),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z605,Z1496,Z2425,Z3821⟩,⟨Z901,(R Z1656 u80 80),Z2823,Z3951⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R Z3258 u123 123)⟩,⟨(R u106 Z489 106),(R (R Z1363 u28 28) u59 59),(R u101 Z2304 101),Z3546⟩,⟨(R Z669 u69 69),Z1537,Z2511,Z3880⟩,⟨Z936,Z1754,(R u120 Z2889 120),Z3990⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,Z1216,(R u120 Z2045 120),Z3303⟩,⟨Z515,Z1424,Z2359,Z3613⟩,⟨(R u79 Z765 79),Z1553,(R (R Z2641 u116 116) u123 123),Z3910⟩,⟨Z982,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,Z1814,(R u121 Z2943 121)⟩,⟨⟨Z286,Z4105,Z286,Z286⟩,(R u120 Z1221 120),Z2050,(R u120 Z3308 120)⟩,⟨Z528,Z1429,(R u106 Z2368 106),Z3620⟩,⟨(R (R u79 Z774 79) u80 80),Z1571,(R u52 Z2650 52),Z3920⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u121 Z3138 121)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z3339⟩,⟨(R u79 Z555 79),Z1445,Z2411,Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1601,(R u120 Z2791 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1319,Z2207,Z3488⟩,⟨(R (R Z616 u80 80) u108 108),Z1512,Z2435,Z3835⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z176,Z4077,Z176,Z176⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z3291⟩,⟨Z497,Z1372,(R u101 Z2316 101),Z3570⟩,⟨Z706,Z1542,(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨Z956,Z1765,(R u120 Z2901 120),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,Z1845,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z291,Z4112,Z291,Z291⟩,Z1225,(R u120 Z2054 120),Z3317⟩,⟨(R u79 Z539 79),Z1433,(R u106 Z2372 106),Z3663⟩,⟨(R u16 Z789 16),Z1583,(R (R (R u52 Z2669 52) u56 56) u60 60),Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z3155⟩,⟨⟨(R Z404 u80 80),Z4141,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3412⟩,⟨Z562,(R u85 Z1475 85),(R u79 Z2415 79),Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),Z1637,(R u120 Z2795 120),Z3943⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1129,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,(R Z1336 u122 122),(R (R Z2220 u108 108) u123 123),Z3505⟩,⟨(R u79 Z645 79),Z1519,Z2475,Z3868⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2849,Z3982⟩⟩,⟨⟨⟨Z180,Z4084,Z180,Z180⟩,Z1182,Z2011,(R u120 Z3295 120)⟩,⟨(R u106 Z501 106),(R Z1390 u123 123),Z2329,Z3578⟩,⟨(R Z719 u80 80),Z1546,(R (R Z2593 u116 116) u122 122),Z3901⟩,⟨Z969,Z1785,(R u120 (R Z2908 u116 116) 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u116 116),(R (R Z1865 u108 108) u116 116),Z3105⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1229,Z2064,Z3322⟩,⟨(R u79 Z544 79),Z1437,Z2379,Z3670⟩,⟨(R u16 Z793 16),(R u79 Z1587 79),(R u37 (R u21 Z2720 21) 37),Z3928⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,Z1076,Z1905,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z429,Z4147,Z429,Z429⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3427⟩,⟨Z593,(R u85 Z1488 85),Z2420,Z3810⟩,⟨Z894,(R Z1653 u80 80),Z2799,Z3947⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,(R u21 Z1140 21),(R u37 Z1972 37),Z3240⟩,⟨(R Z481 u42 42),(R Z1340 u122 122),(R u37 Z2278 37),Z3521⟩,⟨(R u79 Z656 79),Z1532,(R Z2485 u80 80),Z3876⟩,⟨Z932,Z1751,Z2858,Z3986⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,Z1213,Z2042,Z3300⟩,⟨(R u106 Z505 106),Z1421,(R Z2351 u42 42),Z3596⟩,⟨(R u79 Z762 79),Z1550,Z2613,Z3906⟩,⟨Z979,Z1799,(R u57 Z2924 57),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),(R (R Z1869 u108 108) u116 116),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2096 106) 121),Z3328⟩,⟨Z548,Z1441,Z2390,Z3722⟩,⟨(R u16 Z797 16),(R u79 Z1595 79),(R u101 (R u85 Z2746 85) 101),Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z3200⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨(R Z612 u80 80),Z1500,(R u79 Z2426 79),Z3823⟩,⟨Z903,(R Z1657 u80 80),Z2824,Z3952⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R Z3259 u123 123)⟩,⟨Z491,(R (R Z1364 u28 28) u59 59),(R u101 Z2307 101),Z3563⟩,⟨Z671,Z1538,(R u121 Z2516 121),Z3881⟩,⟨Z941,(R u106 Z1755 106),(R u120 Z2893 120),Z3991⟩⟩,⟨⟨⟨Z188,Z4100,Z188,Z188⟩,(R u120 Z1217 120),Z2046,(R u120 Z3304 120)⟩,⟨Z516,Z1425,(R u106 Z2361 106),Z3614⟩,⟨(R u79 Z768 79),Z1557,(R (R Z2642 u116 116) u123 123),(R Z3915 u60 60)⟩,⟨Z983,Z1809,(R u121 Z2939 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1817,(R u121 Z2944 121)⟩,⟨⟨Z287,Z4106,Z287,Z287⟩,Z1222,(R u120 Z2051 120),Z3309⟩,⟨Z532,Z1430,Z2369,Z3652⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1574 u15 15),(R u52 Z2651 52),Z3921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u101 Z1891 101),(R u121 Z3143 121)⟩,⟨⟨(R Z400 u80 80),(R Z4138 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1271 121),(R u106 Z2148 106),Z3341⟩,⟨(R u79 Z556 79),Z1446,(R u79 Z2412 79),Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,(R u120 Z2792 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R Z3209 u122 122)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1325,Z2214,Z3491⟩,⟨(R (R Z617 u80 80) u108 108),Z1513,(R u16 Z2439 16),Z3854⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120),Z3959⟩⟩,⟨⟨⟨Z177,Z4078,Z177,Z177⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u120 Z3292 120)⟩,⟨(R u106 Z498 106),Z1375,(R u101 Z2317 101),Z3572⟩,⟨Z707,Z1543,(R (R Z2589 u116 116) u122 122),Z3895⟩,⟨Z959,Z1770,(R u120 Z2905 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z1848,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z293,Z4113,Z293,Z293⟩,(R u120 Z1226 120),Z2055,Z3318⟩,⟨Z541,Z1434,(R u106 Z2373 106),Z3665⟩,⟨(R u16 Z790 16),Z1584,(R u37 (R u21 Z2710 21) 37),Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z3158⟩,⟨⟨(R Z405 u80 80),Z4143,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1282,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3417⟩,⟨Z565,(R u85 Z1481 85),Z2416,Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),Z1639,Z2796,Z3944⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R u21 Z1130 21),Z1957,(R (R Z3233 u59 59) u64 64)⟩,⟨Z471,(R Z1337 u122 122),(R (R Z2221 u108 108) u123 123),Z3506⟩,⟨(R u79 Z647 79),Z1527,(R Z2482 u108 108),Z3873⟩,⟨Z927,Z1712,Z2850,Z3983⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,Z1187,Z2016,Z3297⟩,⟨Z502,(R Z1391 u123 123),Z2332,Z3579⟩,⟨(R Z720 u80 80),Z1547,Z2594,Z3902⟩,⟨Z970,Z1796,(R u120 Z2909 120),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4031 u60 60),Z35,Z35⟩,(R Z1038 u116 116),(R Z1866 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,Z1235,(R u57 Z2076 57),Z3323⟩,⟨(R u79 Z545 79),Z1438,Z2382,Z3716⟩,⟨(R u16 Z794 16),Z1588,(R u101 (R u85 Z2736 85) 101),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1311 u28 28) u58 58),Z2170,Z3432⟩,⟨Z594,(R u85 Z1490 85),(R u79 Z2421 79),Z3816⟩,⟨Z897,Z1654,Z2804,Z3948⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z3241⟩,⟨Z486,Z1341,(R u37 Z2291 37),Z3524⟩,⟨(R u79 Z657 79),Z1533,(R (R Z2486 u80 80) u108 108),Z3878⟩,⟨Z933,(R u106 Z1752 106),(R u120 Z2887 120),Z3987⟩⟩,⟨⟨⟨Z185,(R Z4097 u60 60),Z185,Z185⟩,Z1214,(R u120 Z2043 120),(R u120 Z3301 120)⟩,⟨Z506,Z1422,(R u106 Z2356 106),Z3608⟩,⟨(R u79 Z763 79),Z1551,Z2636,Z3908⟩,⟨Z980,Z1800,(R u57 Z2925 57),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R (R Z1870 u108 108) u116 116),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z344 79),Z4133,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1248 57),(R u121 (R u106 Z2100 106) 121),Z3331⟩,⟨(R u79 Z550 79),Z1442,Z2394,Z3724⟩,⟨(R u16 (R Z798 u15 15) 16),(R u79 Z1596 79),Z2753,Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1933 101),Z3204⟩,⟨⟨(R u65 Z443 65),(R Z4156 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1315,(R (R Z2194 u44 44) u59 59),Z3443⟩,⟨(R (R Z613 u80 80) u108 108),Z1501,(R u79 Z2427 79),Z3824⟩,⟨Z906,(R Z1658 u80 80),(R Z2829 u56 56),Z3953⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R Z3260 u123 123)⟩,⟨(R u106 Z492 106),(R (R Z1365 u28 28) u59 59),(R u101 Z2310 101),Z3564⟩,⟨(R u16 Z684 16),Z1539,Z2537,Z3882⟩,⟨Z944,(R u106 Z1756 106),(R u120 Z2894 120),Z3992⟩⟩,⟨⟨⟨Z191,Z4101,Z191,Z191⟩,(R u120 Z1218 120),(R u120 Z2047 120),(R u120 Z3305 120)⟩,⟨Z520,Z1426,(R u106 Z2362 106),Z3615⟩,⟨(R (R u79 Z771 79) u80 80),Z1560,(R (R Z2644 u116 116) u123 123),Z3916⟩,⟨Z985,Z1810,(R u121 Z2940 121),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
