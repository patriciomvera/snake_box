import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 131956831289446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 13208364209366475784230)) (node (node (lf 11342520455) (lf 3359091) (lf 11342520455) (lf 11342520455)) (lf 1417261) (lf 14832771277) (lf 7449731119)) (node (node (lf 12147957909) (lf 1597598) (lf 12147957909) (lf 12147957909)) (lf 132504104607917) (lf 990910679573102740) (lf 14020088513050138345532)) (node (node (lf 846764701211852940) (lf 138550545711156) (lf 846764701211852940) (lf 846764701211852940)) (lf 68723570860085) (lf 16980353229) (lf 3424537))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 10846892702916925472774) (lf 56630687883271) (lf 15638257833)) (node (node (lf 11610988677) (lf 3383707) (lf 11610988677) (lf 11610988677)) (lf 15906218125) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 87421443301511) (lf 12886237248) (lf 87421443301511) (lf 87421443301511)) (lf 33538661834789) (lf 119311441764505) (lf 141304224751841)) (node (node (lf 7010483411371519295630) (lf 14362894422) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16980123837) (lf 122610245099679) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (lf 1333091880732508196) (lf 15638143175) (lf 1958123)) (node (node (lf 114908697043081) (lf 123154966773776) (lf 114908697043081) (lf 114908697043081)) (lf 16040452263) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 18143619768329) (lf 16107044899) (lf 18143619768329) (lf 18143619768329)) (lf 12752191638) (lf 6376104027) (lf 3195139)) (node (node (lf 88521357598865) (lf 117661971955796) (lf 88521357598865) (lf 88521357598865)) (lf 864796144299262110) (lf 1585320401323032608) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 1794253) (lf 139104396091565)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 16174948497) (lf 16711884985)) (node (node (lf 155037179789339) (lf 15771959336) (lf 155037179789339) (lf 155037179789339)) (lf 136902151184553) (lf 68725987057741) (lf 3211529)) (node (node (lf 303139) (lf 138552827412566) (lf 303139) (lf 303139)) (lf 141300197695665) (lf 59930162520133) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (node (lf 99517145063557) (lf 16108052592) (lf 99517145063557) (lf 99517145063557)) (lf 11953940561512599404548) (lf 130857454854310)) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 15906611405) (lf 132507191861423)) (node (node (lf 12147925125) (lf 15302115428) (lf 12147925125) (lf 12147925125)) (lf 132503030800529) (lf 1540282755446358038) (lf 17249050813)) (node (node (lf 990895282853150860) (lf 117660629778496) (lf 990895282853150860) (lf 990895282853150860)) (lf 68723570810925) (lf 6510338139) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 15503843527) (lf 15638241449)) (node (node (lf 1216014781417381894) (lf 3506559) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 4228259887) (lf 16040714439) (lf 141303419117745)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136125476) (lf 16711885015) (lf 141304224555201)) (node (node (lf 8191210140627843072142) (lf 15302418532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298023808194401697964) (lf 1008928926708908190) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 1044953874766020804) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 15771762704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 14027448465) (lf 2040021)) (node (node (lf 1261021641035644936) (lf 16912449571) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416622761) (lf 6376087635) (lf 3293443)) (node (node (lf 123705863954577) (lf 14227955796) (lf 123705863954577) (lf 123705863954577)) (lf 35738356162593) (lf 141302345490593) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 13745036271623) (lf 13745036271623)) (lf 876603) (lf 1925327) (lf 8855504637150434525356)) (node (node (lf 29138736029701) (lf 126454038577176) (lf 29138736029701) (lf 29138736029701)) (lf 91882494582086001678942224) (lf 6107603027) (lf 8389615707)) (node (node (lf 12550627475) (lf 105565196386356) (lf 12550627475) (lf 12550627475)) (lf 1531963) (lf 123709890978005) (lf 3326223)) (node (node (lf 1351843) (lf 15772418144) (lf 1351843) (lf 1351843)) (lf 9445602264933595545776) (lf 1603340847750594628) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 16913358972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295801989) (lf 136904835916005)) (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (lf 11879686309) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 1237015) (lf 16107421808) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 122060287959238) (lf 8255168575)) (node (node (lf 122608365609119) (lf 12885778496) (lf 122608365609119) (lf 122608365609119)) (lf 12953559227) (lf 6376087639) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (lf 15503581351) (lf 15503777927) (lf 16712016041)) (node (node (lf 96217938911367) (lf 10939924496) (lf 96217938911367) (lf 96217938911367)) (lf 4228243471) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (lf 1387141674136010772) (lf 16711885013) (lf 141303419248833)) (node (node (lf 53328528744465) (lf 1597547) (lf 53328528744465) (lf 53328528744465)) (lf 1432179870104240174) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (lf 101716705222821) (lf 1044953874766020744) (lf 68726792429613)) (node (node (lf 1543675923) (lf 10604445720) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 15101206733) (lf 2072757)) (node (node (lf 119309428007061) (lf 11274838056) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 14967070875) (lf 3416479)) (node (node (lf 15100813465) (lf 138552693194836) (lf 15100813465) (lf 15100813465)) (lf 1441187618913386528) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 1679437) (lf 7584211047)) (node (node (lf 10182836929063844724740) (lf 16644243480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 132503030849705) (lf 1744981) (lf 2072701)) (node (node (lf 12684894363) (lf 117659824472116) (lf 12684894363) (lf 12684894363)) (lf 4228341811) (lf 16980353243) (lf 3178773)) (node (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 9445602263833815416992) (lf 1062977070777794724) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1630279) (lf 16175145191)) (node (node (lf 1207006482650996740) (lf 3473789) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11611185293) (lf 6375989319) (lf 1657386792662171728)) (node (node (lf 1252047976952643590) (lf 11275624488) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 3959857203) (lf 122060220711062) (lf 210014908956734)) (node (node (lf 122606218076303) (lf 138551351017536) (lf 122606218076303) (lf 122606218076303)) (lf 106115557138605) (lf 123710025195679) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 14564253893) (lf 909419)) (node (node (lf 44533509398537) (lf 9664225296) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 53331750412305) (lf 1007699)) (node (node (lf 14429642887) (lf 15436374118) (lf 14429642887) (lf 14429642887)) (lf 12416508055) (lf 136904298930329) (lf 1157563658807279808)) (node (node (lf 10805829785) (lf 2031683) (lf 10805829785) (lf 10805829785)) (lf 12953575583) (lf 1585320401457348688) (lf 3522861))) (node (node (node (lf 13355786375) (lf 3539301) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 745551) (lf 139104396091621)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 123709085556881) (lf 17249018089)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622809) (lf 68725987057755) (lf 3547567)) (node (node (lf 123705863905425) (lf 14362173526) (lf 123705863905425) (lf 123705863905425)) (lf 106115557171377) (lf 9445746396616225063072) (lf 3277119))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 6241755205) (lf 7584210991)) (node (node (lf 117108257235091) (lf 11275583528) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 1531274456545771540) (lf 1711436586065690716)) (node (node (lf 14832328845) (lf 12080472116) (lf 14832328845) (lf 14832328845)) (lf 104466222637210) (lf 15101305037) (lf 3293463)) (node (node (lf 29140078338053) (lf 16644866148) (lf 29140078338053) (lf 29140078338053)) (lf 680003) (lf 1612349146651181126) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 16644882534) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 84122371432581) (lf 3391859) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 14295441557) (lf 14228373588) (lf 14295441557) (lf 14295441557)) (lf 132503030833297) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 990879889287708812) (lf 12885450816) (lf 990879889287708812) (lf 990879889287708812)) (lf 35738221977645) (lf 9298167940976811344076) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (lf 10847144904496058220550) (lf 12027664488512300269574) (lf 16175145189)) (node (node (lf 13758472325) (lf 3408255) (lf 13758472325) (lf 13758472325)) (lf 8707709976289488437388) (lf 14966989007) (lf 141303419363537)) (node (node (lf 10671562903) (lf 1335363) (lf 10671562903) (lf 10671562903)) (lf 33538661834773) (lf 15101272279) (lf 141304224751809)) (node (node (lf 8191075032088930599054) (lf 15033172035) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12685058221) (lf 122609976598687) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333088032240467976) (lf 14564253833) (lf 1941613)) (node (node (lf 97317584773257) (lf 125353990062096) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 12396716465226540220432) (lf 1666398938913718322)) (node (node (lf 18143619751945) (lf 16107462768) (lf 18143619751945) (lf 18143619751945)) (lf 12349390998) (lf 6241869907) (lf 3227907)) (node (node (lf 106113677910169) (lf 123159530176596) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 141302345490653) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3506535) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 1925325) (lf 132507057627309)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 132506252353681) (lf 141303956054201)) (node (node (lf 10671579283) (lf 131952670539816) (lf 10671579283) (lf 10671579283)) (lf 136902151184537) (lf 68725718556749) (lf 3293449)) (node (node (lf 319523) (lf 125359358771296) (lf 319523) (lf 319523)) (lf 141300197695649) (lf 59930162520101) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130181) (lf 2031723) (lf 125905424130181) (lf 125905424130181)) (lf 14295867589) (lf 127558852591782)) (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (lf 7315234853) (lf 14832738445) (lf 1080995317913796814)) (node (node (lf 14295408773) (lf 15436333158) (lf 14295408773) (lf 14295408773)) (lf 132504104607889) (lf 1540278906820018198) (lf 16980484317)) (node (node (lf 105014166282395) (lf 123158187999296) (lf 105014166282395) (lf 105014166282395)) (lf 11658630518499585720364) (lf 53332690001999) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (lf 11342766215) (lf 13893165191) (lf 16712081641)) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 13893165199) (lf 9445818464107210014928)) (node (node (lf 14429659287) (lf 14362001443) (lf 14429659287) (lf 14429659287)) (lf 1387141674136125460) (lf 14564384921) (lf 141303956250849)) (node (node (lf 8191210140077751713934) (lf 15435874371) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1564735) (lf 1008928926440472734) (lf 3522857))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (lf 101716705222823) (lf 972891882010476680) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 131951059927056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 132506252353743) (lf 2039989)) (node (node (lf 1261025489527685128) (lf 16912769148) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416622745) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 123708011454623) (lf 15772319828) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047702576) (lf 141302345474265) (lf 3424565))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (lf 10994736881380318609442) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 46730922074117) (lf 10201423896) (lf 46730922074117) (lf 46730922074117)) (lf 91882494649641645491191824) (lf 5704933395) (lf 8389615675)) (node (node (lf 14698111123) (lf 12080144436) (lf 14698111123) (lf 14698111123)) (lf 4228358203) (lf 139103322218715) (lf 3358995)) (node (node (lf 1368227) (lf 131956428636256) (lf 1368227) (lf 1368227)) (lf 9445602264933595545760) (lf 1603340847750594596) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 16644964464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369543813) (lf 15638257893)) (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (lf 12685025453) (lf 5436465223) (lf 1974385)) (node (node (lf 47830433718291) (lf 2031774) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 7449862207)) (node (node (lf 87421577519247) (lf 15772155968) (lf 87421577519247) (lf 87421577519247)) (lf 139101174472891) (lf 6376054863) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 15503515783) (lf 118211393151111) (lf 9150666052579048063144)) (node (node (lf 113810124955783) (lf 92368640737296) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 8781650092566125265038) (lf 9445818464106941382832)) (node (node (lf 10671546503) (lf 15301640227) (lf 10671546503) (lf 10671546503)) (lf 846777897163456660) (lf 14564368537) (lf 1157563659344281824)) (node (node (lf 53330676293657) (lf 1925315) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 79187223900077411688054791) (lf 3424613) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 101716168319113) (lf 1044953874766004360) (lf 110016382146554406048989228)) (node (node (lf 1812111379) (lf 10200834072) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 16174948557) (lf 1876181)) (node (node (lf 6789122479188201341064) (lf 13087604776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711688377) (lf 122060556427418) (lf 3449251)) (node (node (lf 12953329809) (lf 123159664394326) (lf 12953329809) (lf 12953329809)) (lf 106115691389105) (lf 9445746397716005191840) (lf 3178813))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925293) (lf 5436448837) (lf 62129856897103)) (node (node (lf 10182981044251920580612) (lf 138548666662936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751783057) (lf 51132995625029) (lf 68727732019293)) (node (node (lf 10403094669) (lf 123157382692916) (lf 10403094669) (lf 10403094669)) (lf 4228341787) (lf 123709890928845) (lf 3211543)) (node (node (lf 29139809902597) (lf 15301697636) (lf 29139809902597) (lf 29139809902597)) (lf 1597507) (lf 1892455) (lf 3260741)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 25841275035655) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 9731940485) (lf 3506557) (lf 9731940485) (lf 9731940485)) (lf 15906218149) (lf 7449731143) (lf 1657386792662171696)) (node (node (lf 87421443301523) (lf 12080021539) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 123709622509781) (lf 210014103650366)) (node (node (lf 122608365592731) (lf 14227767363) (lf 122608365592731) (lf 122608365592731)) (lf 12953559221) (lf 123710025162959) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 13356277897) (lf 876643)) (node (node (lf 97316511015053) (lf 13087408144) (lf 97316511015053) (lf 97316511015053)) (lf 16040468655) (lf 62128917192781) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 1925155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819161239) (lf 16711884953) (lf 1157561459784024256)) (node (node (lf 10805829777) (lf 2031811) (lf 10805829777) (lf 10805829777)) (lf 106115691307167) (lf 1585320401457348640) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3359079) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 132507057823949)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 132505178579089) (lf 17249018073)) (node (node (lf 7969822190145161576584) (lf 125355600674856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 68725718605909) (lf 3358983)) (node (node (lf 123708011454617) (lf 15772336214) (lf 123708011454617) (lf 123708011454617)) (lf 141300197728441) (lf 6913040483) (lf 3309887))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (lf 1532067) (lf 7315497029) (lf 62129856700463)) (node (node (lf 12147925139) (lf 12080889908) (lf 12147925139) (lf 12147925139)) (lf 97318390276241) (lf 1531270608053633044) (lf 1711436586065690684)) (node (node (lf 12684796045) (lf 15772057652) (lf 12684796045) (lf 12684796045)) (lf 1548349) (lf 16980386013) (lf 3326231)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 1612349146651181094) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (lf 55531042021381) (lf 131407143297191)) (node (node (lf 92918464454789) (lf 3424627) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 14832738501) (lf 132507192058063)) (node (node (lf 99516071190661) (lf 14362591318) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 52232641372183) (lf 17249050861)) (node (node (lf 990895282853200020) (lf 13087801408) (lf 990895282853200020) (lf 990895282853200020)) (lf 68723839311925) (lf 1826911) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 12027736546106338197510) (lf 132506789388457)) (node (node (lf 13758734477) (lf 3441023) (lf 13758734477) (lf 13758734477)) (lf 1433647) (lf 16040730831) (lf 141303419363505)) (node (node (lf 118208171548823) (lf 1597603) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 136904298930391) (lf 141304224686305)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091061) (lf 1008928926708973774) (lf 3408169))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (lf 1333091880732508168) (lf 14564237449) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 126453501706256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 15101206735) (lf 2072825)) (node (node (lf 10330320810210796666888) (lf 2031651) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12752044182) (lf 8255152219) (lf 3252619)) (node (node (lf 123705863954585) (lf 125358553464916) (lf 123705863954585) (lf 123705863954585)) (lf 35738356260913) (lf 141302345490649) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 1695939) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (lf 62125695639569) (lf 8855446076609906966672) (lf 1153058409375531192)) (node (node (lf 12550660251) (lf 16644374568) (lf 12550660251) (lf 12550660251)) (lf 136901614182553) (lf 12839366271999406669900) (lf 3326217)) (node (node (lf 417827) (lf 126458870415456) (lf 417827) (lf 417827)) (lf 141300197630113) (lf 55531981545509) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 2031851) (lf 99517413499013) (lf 99517413499013)) (lf 15369609413) (lf 1071984270166769830)) (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 15906480269) (lf 1080995317913796782)) (node (node (lf 14295670933) (lf 1294443) (lf 14295670933) (lf 14295670933)) (lf 7084346957107568115856) (lf 1540282755446259734) (lf 16980484285)) (node (node (lf 105014166282391) (lf 125357211287616) (lf 105014166282391) (lf 105014166282391)) (lf 11658900736126696767532) (lf 6510338135) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (lf 15503532199) (lf 15503909063) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 16040845519) (lf 9445818464107210014896)) (node (node (lf 10671546515) (lf 14362632278) (lf 10671546515) (lf 10671546515)) (lf 1387137825643986964) (lf 136903762043033) (lf 141303956250817)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 4362592315) (lf 1004422578034032798) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3228003) (lf 2617434119) (lf 2617434119)) (lf 97318121824393) (lf 1044949476048404616) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 16644177936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 123709085573265) (lf 2072805)) (node (node (lf 1261025489527668744) (lf 98967321215016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622837) (lf 14967087323) (lf 3326211)) (node (node (lf 10805780625) (lf 131955623329876) (lf 10805780625) (lf 10805780625)) (lf 1441187619047702560) (lf 141302345474257) (lf 3473717))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 13745036271621) (lf 13745036271621)) (lf 1433773) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 15771828248) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 6107619411) (lf 1007707)) (node (node (lf 14698373275) (lf 13087703092) (lf 14698373275) (lf 14698373275)) (lf 4094124059) (lf 15101305051) (lf 3391763)) (node (node (lf 1351717) (lf 16644833376) (lf 1351717) (lf 1351717)) (lf 9445602264933595480224) (lf 1603336999258325028) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 138554572243056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 117111747289221) (lf 128108608659625)) (node (node (lf 11342651529) (lf 3416479) (lf 11342651529) (lf 11342651529)) (lf 15906250925) (lf 6376005711) (lf 62129856946257)) (node (node (lf 47830433718279) (lf 16912728188) (lf 47830433718279) (lf 47830433718279)) (lf 8855301943827497287824) (lf 122060287959190) (lf 210014909087838)) (node (node (lf 105014032031895) (lf 131954281152576) (lf 105014032031895) (lf 105014032031895)) (lf 12685107381) (lf 12913153249393756520526) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 118208171532423) (lf 15302156388) (lf 118208171532423) (lf 118208171532423)) (lf 12819308711) (lf 16711950553) (lf 1157563659344281792)) (node (node (lf 53330676293649) (lf 16107044931) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 53332689952801) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3457381) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 647245) (lf 110016824881924623630434348)) (node (node (lf 5570224147) (lf 10939990040) (lf 5570224147) (lf 5570224147)) (lf 62125695688721) (lf 14027432081) (lf 1876149)) (node (node (lf 7969714099905612644488) (lf 116559507521576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416524441) (lf 1810525) (lf 3482023)) (node (node (lf 15100813457) (lf 125358687682646) (lf 15100813457) (lf 15100813457)) (lf 141300197744825) (lf 9445746397716005126304) (lf 3326269))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433763) (lf 6241787981) (lf 62129856897071)) (node (node (lf 10268876947) (lf 1294371) (lf 10268876947) (lf 10268876947)) (lf 132504104607919) (lf 51132995510293) (lf 68727732019261)) (node (node (lf 14832328853) (lf 125356405981236) (lf 14832328853) (lf 14832328853)) (lf 12819341499) (lf 15101305045) (lf 3227927)) (node (node (lf 55528894308389) (lf 15772450916) (lf 55528894308389) (lf 55528894308389)) (lf 565315) (lf 61029808365639) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 47834057990151) (lf 16712016103)) (node (node (lf 11611021453) (lf 3539325) (lf 11611021453) (lf 11611021453)) (lf 12684992653) (lf 5302181903) (lf 13577312605488510795824)) (node (node (lf 10268893331) (lf 12080930868) (lf 10268893331) (lf 10268893331)) (lf 11289668610479358230546) (lf 14564384981) (lf 1720442135247568958)) (node (node (lf 122606218043535) (lf 14228676692) (lf 122606218043535) (lf 122606218043535)) (lf 12953559213) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 14564335815) (lf 1007723)) (node (node (lf 114909770817679) (lf 116557896908816) (lf 114909770817679) (lf 114909770817679)) (lf 12819226791) (lf 53331750395921) (lf 811091)) (node (node (lf 1253401) (lf 1335403) (lf 1253401) (lf 1253401)) (lf 104465954029718) (lf 9150593986187843240088) (lf 3162371)) (node (node (lf 12953329823) (lf 16912449603) (lf 12953329823) (lf 12953329823)) (lf 12819325087) (lf 12986944728738600452128) (lf 3522863))) (node (node (node (lf 13355835527) (lf 3408231) (lf 13355835527) (lf 13355835527)) (lf 8560118005452542083208) (lf 1695949) (lf 132507057823917)) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 16175079633) (lf 17249018041)) (node (node (lf 7969822190145161560200) (lf 126455112319016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 53332555767885) (lf 3383707)) (node (node (lf 123708011454609) (lf 131955757547606) (lf 123708011454609) (lf 123708011454609)) (lf 141300197728433) (lf 106993846205060452603936802) (lf 3326271))) (node (node (node (lf 92919001325703) (lf 3506545) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 7315628109) (lf 7449927759)) (node (node (lf 14295408787) (lf 12886196288) (lf 14295408787) (lf 14295408787)) (lf 132503030833321) (lf 12544200348022960848916) (lf 1711436586065559612)) (node (node (lf 14832607381) (lf 131953475846196) (lf 14832607381) (lf 14832607381)) (lf 35738222026805) (lf 14832804045) (lf 3375385)) (node (node (lf 55528357404677) (lf 15435915366) (lf 55528357404677) (lf 55528357404677)) (lf 1614019) (lf 1612345298024710182) (lf 3293511))))) (node (node (node (node (node (lf 548871) (lf 3260747) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 16107044971) (lf 125905692598437) (lf 125905692598437)) (lf 11953868503918561476612) (lf 130857454854342)) (node (node (lf 9731907717) (lf 3506547) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 15906480325) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 15033679968) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607913) (lf 1540282755446358086) (lf 17249050845)) (node (node (lf 990895282853200012) (lf 116561118134336) (lf 990895282853200012) (lf 990895282853200012)) (lf 68723839311917) (lf 53332690034775) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (lf 11745435815) (lf 14430101703) (lf 16712016101)) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 14966972615) (lf 141303419347121)) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (lf 33538661720085) (lf 123709622509721) (lf 141304224686273)) (node (node (lf 8191210140627843104910) (lf 15301640259) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16980091053) (lf 1008928926708973726) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (lf 1333091880732491784) (lf 14564335753) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 9664552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 16174948559) (lf 2040037)) (node (node (lf 1261025489527685140) (lf 2031779) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953526453) (lf 6241869851) (lf 3260675)) (node (node (lf 106113677910161) (lf 126458065109076) (lf 106113677910161) (lf 106113677910161)) (lf 35738356260897) (lf 141302345490641) (lf 3375413))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 876591) (lf 1794255) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 5839167571) (lf 1024123)) (node (node (lf 14698143899) (lf 138549740404776) (lf 14698143899) (lf 14698143899)) (lf 9150449853405299277976) (lf 12839492374438441861196) (lf 3178765)) (node (node (lf 811043) (lf 15033262176) (lf 811043) (lf 811043)) (lf 7121298999747529801888) (lf 59930162274341) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 16912449643) (lf 125905692565637) (lf 125905692565637)) (lf 13758931077) (lf 130857387475110)) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 1080995317913600174)) (node (node (lf 7822230218758660702340) (lf 1925278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8855301943827497320616) (lf 122609976533143) (lf 1153060608667254972)) (node (node (lf 122606352326807) (lf 126456722931776) (lf 122606352326807) (lf 122606352326807)) (lf 11658900734477227950124) (lf 6510338127) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 14430036103) (lf 16175145129)) (node (node (lf 113810124972175) (lf 10604380176) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 15101272277) (lf 141303956119745)) (node (node (lf 35736342700049) (lf 1925187) (lf 35736342700049) (lf 35736342700049)) (lf 4362592303) (lf 1843297) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3375461) (lf 4764917767) (lf 4764917767)) (lf 128104984289447) (lf 1044953874094915720) (lf 68726792429645)) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 132505178595473) (lf 2072789)) (node (node (lf 101715094446217) (lf 105564391079976) (lf 101715094446217) (lf 101715094446217)) (lf 12953526441) (lf 14832853147) (lf 3350935)) (node (node (lf 12953329817) (lf 16644735060) (lf 12953329817) (lf 12953329817)) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 1417379) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 46732801122309) (lf 131951596797976) (lf 46732801122309) (lf 46732801122309)) (lf 97318524493969) (lf 5839151123) (lf 1007675)) (node (node (lf 10805797013) (lf 116560312827956) (lf 10805797013) (lf 10805797013)) (lf 8254890043) (lf 14832853205) (lf 3522835)) (node (node (lf 29140078370853) (lf 138553498501216) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933327044768) (lf 1603340847750348836) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 16913465468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670172895966150788) (lf 136905372803303)) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 7449747535) (lf 62129856946225)) (node (node (lf 1252013892092182534) (lf 11274616867) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 8855301943827363070096) (lf 118761685827734) (lf 210014909087806)) (node (node (lf 105014032031887) (lf 16644571200) (lf 105014032031887) (lf 105014032031887)) (lf 16980091067) (lf 123710025195735) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3293533) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 14027382981) (lf 893035)) (node (node (lf 44532435656713) (lf 105562780467216) (lf 44532435656713) (lf 44532435656713)) (lf 11879702695) (lf 62128917192783) (lf 1007715)) (node (node (lf 14429708439) (lf 15435874339) (lf 14429708439) (lf 14429708439)) (lf 12819308695) (lf 15101272217) (lf 1157563659344150720)) (node (node (lf 1297089473536073744) (lf 16107724912) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 12953575599) (lf 53332555735073) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 745549) (lf 110016824868412175078228012)) (node (node (lf 82814444134824463330082835) (lf 92369177608216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 132506252353741) (lf 1745077)) (node (node (lf 7969822190145161576596) (lf 117659019165736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622825) (lf 53332555817045) (lf 3514795)) (node (node (lf 15101075617) (lf 126458199326806) (lf 15101075617) (lf 15101075617)) (lf 141300197744817) (lf 9445746397715736690848) (lf 3211583))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 7315529805) (lf 7584211023)) (node (node (lf 99516071190675) (lf 1335454) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849681) (lf 1531274456545771588) (lf 68726792364093)) (node (node (lf 12684845197) (lf 126455917625396) (lf 12684845197) (lf 12684845197)) (lf 12819325083) (lf 139103322218701) (lf 3277079)) (node (node (lf 55528088969221) (lf 131956697071716) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 61029808136231) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 56630151012359) (lf 136904835915945)) (node (node (lf 13758505101) (lf 3359103) (lf 13758505101) (lf 13758505101)) (lf 15906349229) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 118207768879251) (lf 12885426211) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 136903762043093) (lf 141304224751857)) (node (node (lf 122608365592719) (lf 14362001475) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472877) (lf 123710025097375) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 14027382921) (lf 1941739)) (node (node (lf 97316510998665) (lf 117657408552976) (lf 97316510998665) (lf 97316510998665)) (lf 11745419407) (lf 62128917192721) (lf 811059)) (node (node (lf 18143619768341) (lf 1925283) (lf 18143619768341) (lf 18143619768341)) (lf 12752191654) (lf 1794139) (lf 3187075)) (node (node (lf 15100813471) (lf 16913031292) (lf 15100813471) (lf 15100813471)) (lf 12819226783) (lf 1585320401457250336) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3424615) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 1679555) (lf 139104396091597)) (node (node (lf 84672462880915) (lf 13087473688) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446957) (lf 15101206673) (lf 16712016057)) (node (node (lf 155035032051730) (lf 11275165736) (lf 155035032051730) (lf 155035032051730)) (lf 106115288604825) (lf 68725987057749) (lf 3178761)) (node (node (lf 1335331) (lf 16644751446) (lf 1335331) (lf 1335331)) (lf 106115288670369) (lf 1876069) (lf 3350935))) (node (node (node (lf 10268778631) (lf 3539313) (lf 10268778631) (lf 10268778631)) (lf 1053944579064430754) (lf 14027432133) (lf 7449927727)) (node (node (lf 10268876933) (lf 1294403) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 1531274456545656852) (lf 14020088513050138345532)) (node (node (lf 14832607373) (lf 16644472884) (lf 14832607373) (lf 14832607373)) (lf 68723839311931) (lf 16980353237) (lf 3408153)) (node (node (lf 55528894275589) (lf 15772467302) (lf 55528894275589) (lf 55528894275589)) (lf 1630403) (lf 1612349146650951718) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x286620d858b0a0d 0x210e3c0888b1085 0x42410683a30665 0x42410483329437) (w 0x287e3738718943b 0x602510c4e70a11 0x1c62511c2970532 0x18842264a258d72)) (q (w 0x1fc045801e944f 0x28ae44a88509453 0x208c2864a2d90ea 0x28be0a5877d0eba) (w 0x208a518c0ed0655 0x22544494a339142 0x1be451bc841146b 0x193c2b08a398b76))) (q (q (w 0x28f633887169477 0x142451fca330ef9 0x290e36085089483 0x227a522c4e709f1) (w 0x29264488a479142 0x292e0b180fb0301 0x293608d8121003d 0x293e2cd84270a25)) (q (w 0x1be4528ca3510e9 0x1adc38e4a538d32 0x265c1b2894e94ab 0x2966451871a94af) (w 0x296e36586d1142d 0x297639187211315 0x29744f7872f1331 0x297e0e2815a94bb)))) (q (q (q (w 0x29861da83bb04fd 0x17e2531c1c302b5 0x14c44b74a658bb6 0x14c44c34a6792fe) (w 0x14cc4e74a69932e 0x14c44704a6b8a76 0x27b2536ca6b11e2 0x2392537c53b0a6e)) (q (w 0x29c653788f10a6a 0x29ce41188a1102d 0x27b448981cb132d 0x295652a85f894eb) (w 0x1f8a53bca730a0d 0xd8c52b4a79912a 0x29f6447880294f7 0x295c53d835f12c9))) (q (q (w 0x76c0e1890694af 0x20fa53dc35f02b6 0x2a0644f8a7f9142 0x22043614a838b7e) (w 0x227c38c48818eba 0x1f2a542c7e10eba 0x223c3d74a879116 0x256453d898a9513)) (q (w 0x76c0e288fc94f7 0x20a253dc15b14f6 0x1b92545c86110f6 0x225440c4a8d8c62) (w 0x208a548c841151f 0x2a4e2838a7f94fe 0x10b454ac22d0c15 0x2a66216860a952f))))) (q (q (q (q (w 0x1fa454dc849108d 0x2a7e53c87c8953b 0x2a863a887c90659 0x23c2551c42d0a2d) (w 0x295c46b88db06c2 0x2a9e3738714954b 0xcb2554c88b1035 0x2aae40f87570f9e)) (q (w 0x1c52556c59d0a29 0x1d5c4544aaf8d72 0x1d4442085c09563 0x14dc4c54ab39032) (w 0x2ade3738716956b 0x144a55cc7e307a1 0x22843f04abb885e 0x1e2e447878a957b))) (q (q (w 0x227c3ae87e1079d 0x2b064508890957f 0x68208bc773022d 0x2a1c19847738372) (w 0x18ac3724ac38fca 0x2b1e17c827e958b 0x1402564c53b12fd 0x6e40d1440b8816)) (q (w 0x2b3626e85d89597 0x21ca567c6bb0e29 0x2b4e42d8ad19142 0x2b5636586c51301) (w 0x273a3a5c74b0ef1 0x2b5e36287798d9e 0x202256cc89510e9 0x9ac22d87b5107a)))) (q (q (q (w 0x1b44362897e95b7 0x2b7e115834295bb 0xcca570c42f003d 0xeac1a04ae38406) (w 0x9ac3a787b695cb 0x2b9e21785168f6f 0xee4574c22b0679 0x2bb635f85ec95d7)) (q (w 0x1dd2577c1b911f1 0x19c438d47759112 0x2bce0dc891295e3 0x11fe227847f08a1) (w 0x9fa3bdc74f0ef5 0x22543e44af58522 0x251c4dd801e95ef 0x160432f870e9377))) (q (q (w 0x207c42487ce95f3 0x2bf655584fa95f7 0x2bfe295853b13bd 0x2c0642a887b1039) (w 0xcf2581c5ed09f6 0x2af444f4b05844e 0x2afe55f871a957b 0x294a583ca9f07a1)) (q (w 0x2c2637386450ce2 0x207a559cab309fd 0x157c4794b0b9092 0x2b861ff8ae0961b) (w 0x2c3e0e881b9120d 0x2c460f481eb04b9 0x144a589c6430e1d 0x228442d4b158b3a)))))) (q (q (q (q (q (w 0x1c6258cc84f162f 0x1aec38c4b1b8dda 0x2c7e07a801e963b 0x2c46588862f1285) (w 0x9aa590c6c109f5 0x15542ec47b58f6a 0x2b46568889e9647 0x2c9e38d8b258d3e)) (q (w 0x97a594cad10e2d 0x1a42595c621045e 0x121c3554b2d8952 0x2cc61168342965f) (w 0x17e20b5c16b0aa5 0x176c338875d10b6 0x2cd617e82609667 0x2cde0e7810102b9))) (q (q (w 0x23de47b8901003d 0x24060928129023e 0x24b44d08a4d1209 0x7ac1a149019202) (w 0x98414d86ac949b 0x62c06f4b398c5e 0x49c08e801e8317 0x2a1e54388969677)) (q (w 0x1bf259ec88b112d 0xcc259fc331150e 0x2c1e0fa82e3160e 0x2c7a5a0c57d0815) (w 0x2440aa4b1f81fe 0x2d1637386fc9687 0x2d1e16481ad07a1 0x1bea5a4c06708a5)))) (q (q (q (w 0x292437d4b4b8dce 0xd641a688d8969b 0x29e653c8892969f 0x22543d24b51879a) (w 0xb8c19482410f92 0x3fc0ae4b5383ea 0x47459d8a2916ab 0x55c07a8a289677)) (q (w 0x1f9259dcb3b02b6 0x16925abc7a71116 0x68425385518aa2 0x16342834b598352) (w 0x2d763ae882316b7 0x21b25afc6c10655 0x21b6341845b14fa 0x22945b0c88b104d))) (q (q (w 0x22243a14b638a0e 0x2d9e00587b116cb 0x116c0058b651009 0x2da651b86fc96cb) (w 0x205a5b5c8891009 0x15c42a94b6d96ba 0x2dc60b3855296df 0x9fa5b7c16716dd)) (q (w 0x17b21cbc397074e 0x2a0438c4b7383ea 0x1d363a7874c96eb 0x1d3e27b86bd0bd1) (w 0x2dde3a8881910a2 0x22a45bcca9b0b71 0x2df6519889096f7 0x9025bfc8491055))))) (q (q (q (q (w 0xf1c50f4b8183ea 0x224445285bb0dfa 0x209c3ae8753107e 0x1b9c27385071046) (w 0x34c0af4b838abe 0x2e1621688e281a7 0x13ea5c3c6e70df1 0x6f44684b898d7a)) (q (w 0xc8c2f086c29717 0x1bf437c84f909ee 0x23cc473855f0dce 0x224440b86c50d8e) (w 0x1d4444188230eba 0x10642c68507104a 0x2e3636488e109ce 0x2e365c686cb11b1))) (q (q (w 0x17025c7c1f50bdd 0xecc1f54a37946e 0x2e165c68b849723 0x2e362dd8a9d0799) (w 0xf32549ca930b75 0x16ea5c9c32b153e 0xa543554b9596d2 0x1aac3368b978d66)) (q (w 0x10f435989cc9733 0x29e437d4b9b8a62 0x1bea5cec38507a2 0x6ec45c4b9f8c9a) (w 0x1e1e3ac87869743 0x2e7417084e11179 0x1b9c35986ad0c86 0xb8c3228b9c9747)))) (q (q (q (w 0x163428a89c0974b 0x12d442385bf0b0a 0x190c3f486ab0eae 0x2e8c1648b9d07a2) (w 0xe1419c8ba5139a 0x25541a989870366 0x25bc4e286e7045a 0x1b2c36486c70dc2)) (q (w 0x211e5c286050c06 0x2e6a5d1c43d0d55 0x2e8c3218b9d0592 0x25525cdcba5139a) (w 0x180c0d98b9b045a 0x29825cdc6e70c0a 0x6f41f883ef073a 0x2e961c883ea9747))) (q (q (w 0x2e8c17c827f14c2 0x7ac1148903037a 0xb245c042299396 0xd04088814a974f) (w 0x22f41d981b100e2 0x272c180830b04fe 0x2eae21689c09753 0x17ac2d886bd0a0e)) (q (w 0x273432286f90d42 0x224c43b87831752 0x1d4c3aa882310a2 0x1e9c3d4875d0ea2) (w 0xadc5d387a30f4a 0x8640f584190592 0x16fa3aac95503ea 0xee448147a7897e))))))) (q (q (q (q (q (q (w 0x7ac5d1890290a3 0x1b9c11487551396 0x1b1c4e28b9b130e 0x1b2437286cb12de) (w 0x8a65c288470c06 0x13e2423caa9112d 0x207c37e8b9b8d72 0x1f3c3a98757112e)) (q (w 0x1d0c0054ba98f96 0x206c27c47438e8a 0x225c36087458ea6 0x2eb65d486fd0656) (w 0x10f45d7c3530dc9 0x19144ea443d8d56 0x10f44ee8bb18d8e 0x1be43218b5b1312))) (q (q (w 0x1d743a98823112e 0x1b0427c88171036 0x2ece373855f0832 0x7b42f88b5b13a9) (w 0x1be419686430c8a 0x1d5c41188970f9e 0x206c40f875d0ea6 0x1b9c2af84f9102e)) (q (w 0x2ed636389d49037 0x1f2c1968bb783ea 0x2ec437c88970ea6 0x1b9c2af881b09ce) (w 0x139c5b684f89037 0x10f440d89dc9763 0x1be427f86430802 0x1d4c3ab8897103e)))) (q (q (q (w 0x2edc19687cb0f9e 0x180c2168bb31312 0xe1420c8bb10c0a 0x10f62af86e7175a) (w 0x1d5e15e82b707d1 0xcb43e5c6c109f1 0x10f240dc7c91032 0x10f61148b8501da)) (q (w 0x255a40fc4b50d55 0x3b45d8843d085a 0x8a4116855f0832 0x120c336443d970a) (w 0x6925d9c6ad0d66 0x179c1214bb782ca 0x13dc2dd86f90286 0x1e8c40b883f1122))) (q (q (w 0x2ec45ad88230eba 0x1b9c4b884e70b1a 0x1b1c4a68975085a 0x157c10c84190d96) (w 0x2ee61bd86fc8287 0x8a4116843d0285 0x1c40a54229970a 0x2eee2c68904887b)) (q (w 0x2ef607683851759 0x1aba5dfc7b710e1 0x1be25e0c4b50c86 0x1d643d54bc388f6) (w 0x1c5a5e2c2450f57 0xb2434b83e70756 0x2f260b28186978f 0x1f425e5c16504fd))))) (q (q (q (q (w 0x2d9c13547598eb2 0x1aec5d4832a96cf 0x2ef41c280ed179b 0x2f3e4a7894d177b) (w 0x13e23d8c7b104d5 0x1be25e8c6f9108e 0x205c44884f90d72 0x1aec3608bd097a7)) (q (w 0x2f5e35b85e897ab 0x9fa402c80508b5 0x1c0a1cac3a3072a 0x1ae437e4bd994f2) (w 0x1d4440c889309ee 0x21e643d887897b7 0x17043508bdd908a 0x1f2444a877e97bf))) (q (q (w 0x2f8e1718b8097c3 0x1f2440c8b210659 0x2f9e076832c97cb 0x6225f4c09d0545) (w 0x1f941e74beb8136 0x2fbe1a6834097db 0x13ec5f8ca8f0efd 0x1cfc39e800a97e7)) (q (w 0x2fde1dc891497eb 0x27ea5fcc1630349 0x2fee3638ad503ea 0x2ff63a8881909f1) (w 0x28cc3e34bff8efe 0x1ea643d87a89803 0x10645ad4c038f06 0x19b42468bc8980b)))) (q (q (q (w 0x1b8c5cb86ab04fe 0x2f8c50a84e108a6 0x1cfc3f784090bbe 0x233c48a81bb0e7a) (w 0x1c4089837b0016 0x1004013806700d6 0x51c19885550aba 0x1f1c40d8be5029a)) (q (w 0x1d743a8877d0f46 0x6cc6028823104a 0x8c41a989671332 0x180c10c81eb045a) (w 0x26f44a48a110c0a 0x142a371c0ed09ce 0x2ac438a473d947e 0x139c5ad473f9056))) (q (q (w 0xf9a558c4191037 0x266448a83b9174e 0x1c625cbc1ad0366 0x4441a083ab0b1a) (w 0x1aec1bd8b97028e 0x1f1c4528be70662 0x1d743a9877d0f46 0x2d6c0768823104e)) (q (w 0x8b44b38bfb0dc6 0x139c3638ad513f6 0x2e1410c841913c2 0x3b45d846e3885a) (w 0x16345c147538abe 0x2e5e088850c9707 0x50a5d3cb8312d1 0x50e11684190ea6)))))) (q (q (q (q (q (w 0x2f5444e875917cd 0x277437386450df2 0x2ef40fa89890e5a 0x25c44ab89d501da) (w 0x1b2c2af822d0286 0x2fc40a341438d8e 0x7945f3475389f2 0x50c1144bc983c2)) (q (w 0x50e5c2842d0dc6 0xec2371c40109ed 0x222c3c04be58fae 0x51c5f8c7e50f03) (w 0x50e3628142980b 0x2622549c58d1525 0xeb45df4c0786a6 0x1c5438c82b30d06))) (q (q (w 0x5345f0832c9813 0x303636389c49817 0x50c36289d10c8a 0x22f40388a2e981f) (w 0xd040d681d30222 0x27143aa885107ce 0x261c1a9858d0d8e 0x255437d837b070a)) (q (w 0x106436289d1045a 0x2e140a186cb12de 0x4441a04755981e 0xee42c6850d10a3) (w 0x50c20c890306a6 0x6cc1718b9c9823 0x1d744118c11130e 0x8b44aa87551122)))) (q (q (q (w 0x1b2c4b786c513a2 0x1b9c6078b850286 0x1d560a186c513a2 0x532607c6dd0681) (w 0xeac6074c1181d2 0xb245e04c13943e 0x22441e885bf0df6 0x304a5e0c7e1107e)) (q (w 0x208c44f850d0222 0x1b9c2c68bc10eba 0x1cb44c381b3070a 0x180c20c8755139a) (w 0x1b2c4b78b850c0a 0x1b140a189d10452 0x1d560de89028453 0x50e0a182291755))) (q (q (w 0x1bf2114c1630309 0x224c195875d8d76 0xf323a8c7510f92 0x22343c447c98fc6) (w 0x143453f85be8f13 0x2eae18180c8970b 0x37a5e0c58d12ad 0x305607e8c1382c6)) (q (w 0x50a37fc6e70dfd 0x4f45a741438d92 0x58c0b483c0982f 0x306e0dc89149833) (w 0x14ec1ac81eb1676 0x2cee0a183ff0d8a 0x1e8a60ec1b911f9 0x59c0c24c1f9142))))) (q (q (q (q (w 0x308e29d86e49843 0x2c7c612c1b902ad 0x30a606d81a2984f 0xffc36e86db184d) (w 0x2ea41974c278246 0xddc06f8a28865f 0x55c0ac81cf0782 0x191437c4a29963e)) (q (w 0x22844888891163f 0x143447e88230e5a 0x4ac4828b830b1a 0x2ea62af86e70222) (w 0x24245d48a29181d 0x1b6c1188c271206 0x7ac36386c90dba 0x50c03183ff0832))) (q (q (w 0x79c5df4a299676 0x125c15986c30d06 0xa3434a83810646 0x16e438a8a1f0c6e) (w 0x229444386f90dfa 0x222c4248891107e 0x208c413882b1142 0x1b9c273881b1762)) (q (w 0x48c48148278abe 0x209e2c688269677 0x1bea5d4c123121d 0x20ea5dfc64d0712) (w 0x2d241dc45b14fa 0x2540ae40b5857e 0x309e29d836514fb 0xf42615c1110a15)))) (q (q (q (w 0x226c58f4c2d85c2 0xe441ce827e985f 0x30ce568869a9863 0x19e41678c358e2a) (w 0x30e61ac8c22986f 0x50e51481430c06 0x1742514c827174d 0x10042804ba78b3a)) (q (w 0x30f642384f69877 0xf4261fc7ab0481 0x22844274c41980a 0x311609183409887) (w 0x1afc2f54c4786b2 0x214c625c32d1893 0x225c3f6888b0fa2 0x13d419647d1913a))) (q (q (w 0x1be42f585ef0d7e 0x7d444887c7109e 0x120c3564c4d8c8a 0x2ca434d44838d66) (w 0x6c00b813a9653 0x142c35e85f8989f 0x314e05680ca98a3 0x227a62ac6710e29)) (q (w 0x2c9438a489f9886 0x310e44588a4964b 0x8941358a890f39 0x9b413883c09513) (w 0x3c006813a98af 0x2cf659e885298b3 0x75c1f74c5b8df6 0x317e2cb851098bb)))))))) (q (q (q (q (q (q (q (w 0x1be2630c1310a2d 0x307c4114c638d6e 0x288453984f89047 0x17fc424886294e7) (w 0x2b0442d482b9056 0x176c32285fb0df6 0x17fc545850a9583 0x319e44a885c98cb)) (q (w 0x31a603080630685 0x2b6a635c4a90d1d 0x17e2636c67d0cfe 0x21da637c69b15a6) (w 0x21de42f869b1116 0x17ea638c2bd0469 0x31ce322887790ee 0x31c263ac05702b5))) (q (q (w 0x145c1a1834118d2 0x19c45604c718256 0x19c46394ac18dce 0x28b434d4c738bb6) (w 0x31e633885f898ef 0xfbc1f883b71861 0x9fc6188b9098f7 0x2e4663d830105ea)) (q (w 0x141a63ec6710d35 0x17e2415c6711056 0x13442ec4c7f8d6e 0x1c022bbc5771903) (w 0x100c32784fd108e 0x214e44588529907 0x7c43808b3d0bd5 0x18ac50447018ca2)))) (q (q (q (w 0x321e58085e8990b 0x175a621cc4310bd 0x1b9c5924c898b0a 0xfc41808a60964b) (w 0x21ec4304c8b87d6 0x2066633881890c3 0x319e638812b1499 0x31c6265859b0bad)) (q (w 0x174a646c5790bb1 0x216a647c5970ada 0x18ac4e6485b983e 0x32460458b54983f) (w 0xd0a649c6450df5 0x180e09585170c06 0x55a42ac87b10a9 0x1b9243dc15b0062))) (q (q (w 0x325e3958c958c2e 0x298264cc2b707dd 0x326e1f583f105fe 0x2142163c0ad058d) (w 0x8c419f4c9d8756 0x190c200848e993f 0x328e1d9827e9943 0x1452652c16506f1)) (q (w 0xcc199451b8a36 0x19c44e34ca78062 0xae457a4ca9939a 0x1be452886a095eb) (w 0x1d363a6800a9957 0xfaa656c6e71955 0xcfa657c37b0756 0xd0a64cc3b71932))))) (q (q (q (q (w 0x48c48a4cb18466 0x32d605681a89967 0xcfa65bc0ab0195 0xaf41a14cb98582) (w 0x176c2fd4cbb8682 0x8641d5833c997b 0x224c56c869a997f 0xb8c17088ca9127)) (q (w 0x1fae3f687ea95b3 0xefc19e82bf0351 0x330615b833c857f 0x244a661c4e30199) (w 0xb944774cc58246 0x2bc2594cc7915a 0x22f417289cc9993 0x137430c84509997))) (q (q (w 0x333e621871a999b 0x9fa42fc88b10bd 0xfba668c39f0726 0x29ca660c3b71982) (w 0x2d3450f4a7389ce 0x334e0918156969b 0x333266ac5351589 0x10642254ccd8862)) (q (w 0x2dac3f84cd78a16 0x192c5b5c40908b6 0xa641094cd98c8a 0x16c05a42998072) (w 0xa660f48298816b 0x1a2a348c6410d21 0xffc21a468b8c82 0x1a36320868c886b)))) (q (q (q (w 0x293a20bc3fd082d 0x7ac11a4a4f8a46 0x1a3e320868e846b 0x19aa334c63f0cd1) (w 0x18fc336466b8c7e 0x84e0f482128cdb 0x852108c1e90421 0x7a410b421583d2)) (q (w 0x2cb63208b2c842f 0x2bd25fdc6c517f5 0x19046354af583d2 0x33563958cd498d7) (w 0x195232bc6370cad 0x18dc32946558c6e 0x88e0f182228ca7 0x892110c1e30441))) (q (q (w 0x79418e422583c6 0x10261fa8408863b 0x1092211c3f70845 0xfd4203442587ee) (w 0x1a0e31c8682880f 0x8022eec63b0bb9 0x4cc575420183c2 0x2cde1ae8b3695d7)) (q (w 0x2b9a595c0811655 0xbf459c4cdb8a52 0x326e0e38c9a9673 0x3362641c5631905) (w 0x18e46364cd98c6e 0x1d263a4800a98db 0x2a3a0c7410015 0x1d6c029400b8e8e)))))) (q (q (q (q (q (w 0x1d1e3b580d680a7 0x35a3adc76d01ad 0x1eb413540d78ede 0x1db63d7826a8ed7) (w 0xa3a135c7b304d5 0x1eec15a428f8f72 0xad63de82b48edf 0xc723d6c7c30639)) (q (w 0x200422d431d8f8a 0x1ece401845a8f5f 0x116a3dcc80708b5 0x202c22d47bb9012) (w 0x1ef6417854a88b7 0x17722a5c8310a95 0x220c36145dd909a 0x1f1644286c28f87))) (q (q (w 0x14a361c8870d85 0x22843a340539142 0x1dbe450876e8e8f 0x1d6a3dec8a10f79) (w 0x22542a5475b912a 0x1f0e44a87c28a97 0x1e123e2c88b0f89 0x1fb406b47859092)) (q (w 0xa3e3f6828e81af 0x1fda15ac7ed0569 0x22343b547ed911a 0x1ebe44687ae8ed7) (w 0x1d023cbc88f0f2d 0x223c3b64741911e 0x1ece44787b28edb 0x1e7a3ccc8890f31)))) (q (q (q (w 0x22243f8479f9112 0x1fde44487fa8fe3 0x17723d6c8890f59 0x21bc3f945dd9112) (w 0x2e437800a8fe7 0x1ee2135c86f04d5 0x20f43b147b990de 0x1e3e41e878e8ec7)) (q (w 0x1ff23fac83d0fe9 0x20f440947fb907a 0x200641e88368ffb 0x1eea3a4c83d0e91) (w 0x1f7c3ee47bb907a 0x1da63ef87688fbb 0x1e823c8c7df0f21 0x1f7c3b247a18fbe))) (q (q (w 0x1f563ef87d48ecb 0x7a3cac7df0f29 0x119400f47df9366 0xff61fe801e88cb) (w 0x7a401c9b1003d 0xffc00f43f387e6 0x117e22f801e87ff 0x7a235c46b003d)) (q (w 0x26a400f480792a6 0x202e4ce801e9013 0x7a409c985003d 0x26dc00f482f937e) (w 0x20de4d0801e9063 0x7a41ec9ad003d 0x269400f484991be 0x21be4b6801e909b))))) (q (q (q (q (w 0x11ba00fc8bb003d 0x2494237401d803a 0x4e009846e9107 0x220a00cc01908dd) (w 0x24fc3ef446f927e 0x200e49e88028fbf 0x2baa1f9c92307e5 0x79c2ee4883869e)) (q (w 0x201e48c88068bbb 0x202a404c9351011 0x2484409480b9252 0x20be4a5882e9027) (w 0x20da418c9431061 0x24e441e4837925a 0x212646a8848907b 0x21ba426c9311099))) (q (q (w 0x22c400f486f923a 0x22161fa8cd8803f 0x204a443c1f51895 0xca2444c127023a) (w 0x3332445c1f515da 0xc645b3488d80fe 0xcac0f9888f8636 0x28ac44548958662)) (q (w 0x744dd488b95ee 0x228650680130032 0x22c6093811d1375 0x1d644298c490651) (w 0x191437d889d112e 0xa4410b48bb83ea 0x8bc3108b2b04ba 0x13743178450845f)))) (q (q (q (w 0x25f4338897691bf 0x49c08e886e924b 0x24e611686089253 0x1f3449fc8550bd5) (w 0x22ec19486b712a7 0x328a4b6c64503ea 0xfc41f582f305fe 0x26761db83ee930b)) (q (w 0x22ee45d86bb12d9 0x101a4b6c66f0e2d 0x1ebc0fb89a18fde 0x158425b85eb0bd2) (w 0x1a8435b86e90abe 0x28d443c8c930e06 0xf443f187e71456 0x2a224d2c2e30c8a))) (q (q (w 0x17ac1d780490bb6 0x214c1e78241048e 0x227444b87eb0f56 0xccc14c81889353) (w 0x1b9c4d486f8935b 0x28d463185ea9353 0x25144d449b19456 0xdfc1c382e30c8a)) (q (w 0x282c4dc81b3134a 0x13ac2748b649353 0x1a6c15987b69367 0x1fac43c845b079e) (w 0x26de410881d0dd2 0x26fe32384bb17bd 0x7c4156836b15b5 0x9141e883cf09d2))))))) (q (q (q (q (q (q (w 0x1ea43f284f9048e 0x1dfc3c18781151e 0x26dc4404a89829a 0x1bc03589b309f2) (w 0xb8c5e98bd51512 0x2c8419549b78c8a 0x2eb2575caf7151e 0x87c5b34aed979a)) (q (w 0x8641204b2b843a 0xbfc179827e975b 0x2f561d583e6979b 0x2c6a624c581030d) (w 0x12ec22d4b1b8b12 0x191c34c4c4b896e 0x1a7c38985be98c7 0x333617183d09947))) (q (q (w 0x336631b86390d35 0x33760f181e10481 0x21fa5b7c5a116dd 0x4bc06f4cdf8f0e) (w 0x338e07d816319c3 0x251c5068bcd1199 0x212c43f8ca299cb 0x46400587769947)) (q (w 0x3ac072804d0017 0x1e1c0a6814b048a 0xf9a3bbc7ab19ba 0x21a432b4ce7868e) (w 0x2a042dd4ce98f76 0x33b61dc834099d7 0x33c61a38cef826e 0x16242dd4cf39226)))) (q (q (q (w 0x15545894cf58aae 0x291c51284f899ef 0x16ec420883f151e 0x33ee67989de99f3) (w 0x26fa67ec66f0d3d 0xa4410949bf8aba 0x168c2d088a099ff 0x340e2ed8c789a03)) (q (w 0x341620c842d1406 0x4c00c801d1025 0x34262f386a09a0f 0x342e04d80870199) (w 0x339a65bc07b196d 0x12ec2e04ce78772 0x343e27987c29a1b 0x7840f385eb1265))) (q (q (w 0x344e28e85149a23 0x2aea68ac13711f9 0x19142f44d17826a 0xfec4d389bd1a33) (w 0x157c2e04d1b87ea 0x18f437d8a0e9a3b 0x1b9c6494d1f8c6e 0x348e4e889c51a43)) (q (w 0x312a1c5c7d30715 0x1704374836f0f6e 0x26c2692c7030df2 0xe2a693c6450abe) (w 0x12ec374836f0f5e 0x1a8438186f9096e 0x28d4693864503e2 0x3492694c55f19b2))))) (q (q (q (q (w 0x7c434d83cf0566 0x28d469386451a52 0x1be2692c55f19b2 0x4d45734d298c7a) (w 0x34b62d185129a57 0x265a697c6eb0df9 0x26ea698c2e319f6 0x2e1a699cd0b196e)) (q (w 0x33cc4cb4b878c8a 0x1f9c6924d358366 0x1e943d4884b10fe 0x1ac10d82450eee) (w 0x7dc3db80e50e9a 0x265c4d48387136e 0x1ba41b78c4b19f6 0xc7c38186f90d6e))) (q (q (w 0x26fc4dc8a0b128a 0x277c69a8bdf096e 0xf3a1b7ca170c8a 0x16ec67989970e26) (w 0x1fac43c8a9b0d36 0xdbc44e88991136 0x285c32289df1a6a 0x4bc09a89ba86df)) (q (w 0x26de36b89ce9353 0x34c436889f906de 0x26de2af89b686df 0xdbe3688a1706de) (w 0x26fe15482ab0e2d 0x33ce1fc83f509ed 0x349615482ab0e35 0x1952698c1370a2d)))) (q (q (q (w 0x34d631b87af10ce 0x1dac3df4d37850e 0x1ebc40642eb85d6 0x10b428847bf8986) (w 0x34ee14386549a73 0x17aa163c3bf058d 0x1eb43d84d3d8c76 0x18dc694437186e2)) (q (w 0x1eb63d687c29a53 0x2dda69fc2850e05 0x34ba6a0c64f0806 0x13c2fe4d4386fe) (w 0xaac1538cbc9a8b 0x1bc075814c8557 0x13fc20189b29a8f 0x1df26a4ccf309f2))) (q (q (w 0x127c2fc405380a6 0x1346a24d4b8932 0x35362ed85e89a8b 0x353e23c847d0bdd) (w 0x21aa69bc47d1a6d 0x354631b8d3b0f6e 0x354e31e86390e29 0x35561d686ef0e31)) (q (w 0x27426abc47d0bd1 0x10b43034d598dae 0x3576270844c9ab7 0x163c2df84970e29) (w 0x34f631b8d3c9abf 0x22026b0c3ad0799 0x1bea2f1c6f30bc6 0x1041fe4bd797ae)))))) (q (q (q (q (q (w 0x39406a84f88083 0x7400c880881ab 0xa1c69f4d638026 0x7dc03782469a7f) (w 0x35663688d589acb 0x91a6b3c785028d 0x35a60a68c039806 0x1026b5c6b71abd)) (q (w 0x4dc1a2404183d2 0x35be2c285129adb 0x130a683c9931a0d 0x10646b74d719022) (w 0x1ec43ba81189adf 0x1fac1e78d43055a 0x9140268d2919ba 0x52c0a680d10f56))) (q (q (w 0x1bbc38b47758f0e 0x2bc26780c89a53 0x35d600e83fe9ae7 0x35de3dd88690ca5) (w 0x2d9a341c8710d05 0xdfc6b04871870e 0xb2c16b87b496cf 0x1a1c11886089ac3)) (q (w 0x4c00c88369af3 0x2d9a6bdc9db003a 0x6ec6994d7d8fd6 0xc0c17b8bca9aff) (w 0x13840dd8d33034a 0x338c09b8071119a 0x28344a389130eea 0xe1c4208a3513be)))) (q (q (q (w 0x1fac1e883cf0756 0x2d9c56d4bcb9096 0x212c42087eb1a82 0x2aa4429874e9b03) (w 0x193c23986f9112e 0x273c6c085c10f7e 0x26e450589451a26 0x29e45b3474f8dce)) (q (w 0xb5c3a74b679a86 0x163c2c282e10596 0x2d5c1224d818b12 0xebc10d8b57879e) (w 0x2d143a1838715b6 0x2a2444e80e501d6 0x20143df80710eee 0xebc3a7421b96ce))) (q (q (w 0x1f8c1e883cf070e 0x273c10d84bd1a82 0x25145e58d130b82 0x161450989b91416) (w 0x4dc6c085890b1e 0x2d1210dc9df1226 0xf1450f474f86f6 0x26ec08481808eef)) (q (w 0x27c06380ab0332 0x2f2c27081bb1a02 0x338c0338071119a 0x291c3bb89130eea) (w 0x20fc1bd8387146a 0x16ec5ca884b1082 0x277c4db86e70436 0x265c4fc836f1426))))) (q (q (q (q (w 0x19bc321881e8437 0x10bc09c85168eeb 0x207e54283cc8eef 0xf324dbcd5515b5) (w 0x532542c7810fca 0x15c44504a8997e2 0x86c52d4b678b02 0x2f2e3c38d468437)) (q (w 0x11cc37c8b3d0bd1 0x33ec10d4d138c9e 0x33ee28e8d388437 0x228269cc4190a25) (w 0x244a6a0c4c709a6 0x26c0644d559a02 0xc2c2708d329b03 0x265c48988cd19c6))) (q (q (w 0x86c0d681b30362 0x86e1b789df1426 0x287a1b7cb511689 0x12542dd4b5199d6) (w 0x34ce54483ce99d7 0x1eea6c1c6e71729 0x20126c2c58f0b12 0x16ea6c3c58f0b12)) (q (w 0x157c2dd4a9d953a 0x362e2af8cf89b13 0xc0618082f504fd 0x16fa6c6c1d307e1) (w 0x36460a68d8f9086 0x364e2af864516ed 0x35d6213842f1ae9 0x20c26cac2f70191)))) (q (q (q (w 0x365e504801d0032 0x366626a840f08a5 0xf425eccbd907a1 0x168c2884d9b94f2) (w 0x1ec2284d9d884e 0x11fc20b844e9b3f 0x2fb63c08bec88ff 0x11426ccc0871b31)) (q (w 0x11226d0c07b09c2 0x11226d1c451006a 0x2a4427c4da5882e 0x6ec6854da78b76) (w 0x32f411c869a9b53 0x144a6d5c8790bd6 0x1c526d6c42f0272 0x86a540c5bb1502))) (q (q (w 0x27c0c4421b8d96 0xbdc05680c89b5f 0x36ce1df8c9e9b63 0x16fa155c2ab079d) (w 0x1442114d4b9a96 0x10243fa88689b6b 0x33ac2e048698ca6 0x125c24985f899d7)) (q (w 0xf426a5cd4b1b6f 0x89c19f4db985ba 0x101407584fe9b77 0x36fe1c286fa9b7b) (w 0x18ac6e0c72d0dc9 0x2b162988ac49b87 0x167c6e2c4c50bad 0x19c43738a529b8f))))))))) (q (q (q (q (q (q (q (q (w 0x19c43738c349b93 0x372e2538434986b 0x2ca632286e71651 0x373608d8121100d) (w 0x1a7a6e7c5850a0d 0x4ac0ab4dd190f2 0x375632d86b49ba7 0x16ec41f8a330a11)) (q (w 0xb0430282349baf 0x20c0ae406380c6 0x181605681a08107 0x2f7a6ecc12b0a2d) (w 0x56a6edc2e7097e 0x1dc0e08ddd8242 0x1a7c5ee85c09bbf 0x55c02a815c9bc3))) (q (q (w 0x379609281569bc7 0x379e5fa87ef0811 0x2b6a51bca370e05 0x1c6424d86790dde) (w 0x28cc52385070e36 0x84e10983329bd3 0x37ae07a80ff100d 0x37b630381430c11)) (q (w 0x32e26f7c3bf188d 0x3ec4034cb9858a 0x37ce62185fa9be3 0x1ac632184b50d61) (w 0xcf26fac05f0469 0x2f345d14df78432 0x2dd42dd43918722 0x18463088dec96eb)))) (q (q (q (w 0x1c526fcc0ed09f1 0x2a2c2fc4dfb8cee 0x34626fec50d1517 0x10b42244d198bb6) (w 0x2b4434c4dff8a52 0x38063388c5515a3 0xf9a1c8c3911935 0x314264dc1c7179a)) (q (w 0x1ad2628ca33162e 0x310c38b4e0389ba 0x321e64384fa9c0b 0x37c2703c5db0bd5) (w 0x34fc1e84df18212 0x13742eb4d3f870e 0x15042a484f89c13 0xfac1bb8af48a93))) (q (q (w 0x359c3e74e0b87e2 0x38361c288ba9acf 0x2d52707c72f0ba5 0x157c6794b558112) (w 0x38460e885d299e7 0xcaa709c66f0c21 0x148c2e74e1595f6 0x10442804e1789ba)) (q (w 0x10a43034e198216 0x166c26285d09c37 0x7400983f29c3b 0x388637388809c3f) (w 0x2dca711c08b02a9 0x1c3a712c3fb07ea 0x70c0ab4e278742 0x382e70583329c53))))) (q (q (q (q (w 0xcaa6d2cda31b49 0x30fc42c4e2b8eb2 0x6240178154987f 0x1d6442c402f81fe) (w 0x145425385169c5b 0x147e28f85149c5f 0xcaa718c1c11685 0x2ab2719c8810f8e)) (q (w 0x155427e4e358a4a 0x38e63d282469c6f 0x38ee1b181cf02ad 0x1b9271ec2e1079d) (w 0x38fe29c83630e5e 0x324a720cc430bf1 0x1b2c4d3896b070a 0x2ccc4274e438d8e))) (q (q (w 0x1fc0ad4b339a36 0x1bd637a85e89c8b 0x1a62723c30904b5 0x174a516c5e9145a) (w 0x3b427d4e49837e 0x31e2725c3f507f2 0x2d6a63cc3fb07ee 0x1e9a726c86316fe)) (q (w 0x29841f34e4f8362 0x394e25a85b89ca3 0x39562ce85231a2d 0x175272bc4d10ba1) (w 0x6470f4e5989ba 0xa843354e1f935e 0x39762cf85d09cb7 0x13ea72fc5970aa5)))) (q (q (q (w 0x166c70f4e159c2a 0x2bdc1954e618b2e 0x225c4298d1a9cc7 0x2e7e1c38b9e9ccb) (w 0x399e2bc81bf0ba1 0x154a734c5790b9d 0x3e41f94e6b8ada 0x39b631689b481f3)) (q (w 0x2f42737c2e30d3d 0x1a72738c0ed0dce 0xe141944e7390f2 0x39de541871a9ceb) (w 0x33207cc10701f1 0x39ee26d8e79813e 0x962308c96d0c21 0x4040c2496d8432))) (q (q (w 0x398428a4e7d839e 0x39fe26e84529cc3 0x972740c3591371 0x49c7224e83845a) (w 0x3a1e36389b89d0b 0x33ca744c1d102ad 0x1b144de8d1b1602 0x33cc36289bc9603)) (q (w 0x2d7440b86c91336 0x28a25aec3f907ee 0x1b9436589bd0e5a 0x1b244cd83f70d8a) (w 0x26e2514c9ab0c2e 0x15f470f4e8b96ba 0x145c25385010a9a 0x267c290812b0a2a)))))) (q (q (q (q (q (w 0x31a407c44a79d16 0x4ac2908517094e 0x3e6745899f1d02 0x114a253c12b0681) (w 0x18c404a88411ca6 0x33cc2af8235151e 0x26f42c28c690286 0x4ac36285150a2e)) (q (w 0x26e425382bd0a5a 0x266c745899f1d02 0x267c740812b0686 0x13ea07cc0f91d16) (w 0x2542290c3f507f2 0x269c7128d1b1cda 0x387e0708e8899e7 0x148629c83590a42))) (q (q (w 0x4741f981d11921 0x215c5858521024e 0x268c362853919e6 0x25ac743835901f2) (w 0x1486364899b0d96 0xe143738e651925 0x38fc3958983136a 0x1b2c4b585210dca)) (q (w 0xd6429c86c5137a 0x3e44d18e87134e 0x148604a845281f3 0x56207cc0f91371) (w 0x3762679c035007e 0x11842d44e2580b2 0x1b1c3648191082e 0x145421d842702b6)))) (q (q (q (w 0x4ac6798c610682 0x1b244dc443b86b2 0x10ec66d83f28b53 0x3e429d812b19e6) (w 0x2c2c70f84fa8877 0x39842068d1b10ae 0x10ec3628cd5136a 0x3e41fa83f90256)) (q (w 0x3e629d85a91336 0x1b1c1fb8b33134d 0x10ee3628cd5136a 0x268c07c8b5d133d) (w 0x1cac4d1443b8876 0x1b9407c899f1452 0x14ec21d89ab0c3a 0x260c3738e4281f3))) (q (q (w 0x268c42a8e3f1132 0x3e44da8b011a36 0x26ac30e86c5137a 0x16a44cd86c70876) (w 0x2540ad40f99372 0x54a2d4c5370877 0x1e7c11249ab83a2 0x3e674080f89453)) (q (w 0xde2580cc791369 0x23412e416982d2 0x2d761c283cc9667 0x11246d18487082d) (w 0x4c00e880a9a37 0x202a70fc9cb0032 0x206a721c0f501fe 0xbb45634e618836))))) (q (q (q (q (w 0x1a1c17886ac958f 0x10d2732c70f072e 0x112422984a900b2 0x11f42a0845a9cdb) (w 0x157c3738a389d03 0x17f415782209473 0xd5c5464e878bf2 0x33262648cc89d13)) (q (w 0x3a2e2af86e71501 0x2342746c1b5115d 0x3bc3a64e8f8366 0x157c5ed4e9181ce) (w 0x6400e884897b7 0x30a2749c8ed0026 0x15ac72f4c2981b2 0x131426880189cbf))) (q (q (w 0x3a5e1ba827e9d2b 0x365e50480131b2d 0x3a6601e803104ad 0x54a447c88f0655) (w 0x185454a4e9b8122 0x7840f28e749d3b 0x3a7e09188f49ceb 0x38447a83591849)) (q (w 0x1c6247ace9f0a76 0x51a3e2c7c5114a 0xb846994a85950a 0x19142f54d3380e2) (w 0x3a861d58c469d3f 0x19146888b3d0df1 0x180c6334ea39266 0x3a9636589448c07)))) (q (q (q (w 0x3a9e27181d90195 0xf9a557caaf0a11 0x1c40a64ea983a6 0x3ab6712815a9d57) (w 0x308a757c5350dc9 0x70c1f54eb18c62 0x333e66785fa9d67 0x315266ec7a519b9)) (q (w 0x139c3e14eb58b0a 0x315275bc1e703ca 0x24da75cc6e70b1a 0x24de38a8c551c26) (w 0x3aee373858d0e29 0x3ada75ec55f1489 0x19146884eb78dce 0x70c7284d119266))) (q (q (w 0x3a9473a891a9ca3 0x3b0609f850c9d7f 0x3b0e49386c91289 0x1b9c2c689371d45) (w 0x24de761855f1146 0x3a8e75b8e3f125e 0x246c0f081e5065d 0x1cb4611432f9d4a)) (q (w 0x250275bc94506b2 0x18c4751ceb71d46 0x3b0a75bc9451d86 0x24da751c9451d46) (w 0x79c0f286e70f86 0x3a8c315894109ce 0x337249bcec3128a 0x31ec37382c90f86))))))) (q (q (q (q (q (q (w 0x73c49b892f0e5e 0x79c49d81df03ca 0x25141ac8ec309ce 0x24ca0efceb7122e) (w 0x1b1c4a0891716a6 0x78c372862b0c62 0x3a9448d838503ca 0x247c4a283590a76)) (q (w 0x224464941e383be 0x1cac4a086e71102 0xcba48bc1e703ca 0x245c497855f11ea) (w 0x3a9448d838509ce 0x3b0c4a281df123e 0x1b1c49941df83c6 0x2f220efc94503be))) (q (q (w 0x3884752891b0f8e 0x234c27381e703ca 0x2b320efcec303be 0x2c4a0f1c1d10a6e) (w 0xa8433441e786f6 0x14dc53e432f891a 0x24ce04a8152922f 0x112249bc55d1a19)) (q (w 0x24ee2008419096a 0x2f2419688f511a5 0x3a9448d81e103ca 0x2524362894483c3) (w 0x38461d41df83be 0x234e1af8eb283cb 0x1762177c2ef18a5 0x2d6a47ac4dd0a5e)))) (q (q (q (w 0x29f66af84930d72 0x2d4e23e84750d41 0x2d1e7018b470bb1 0x190c497852509ba) (w 0x2d1437d85550abe 0x2bdc3ac87e3113a 0x249c0ef892b1cea 0x3a9448d83850d92)) (q (w 0x1b144a486e70c56 0x22743ac8ebe9793 0x1cac497855f0dfa 0x25241c286e71792) (w 0x246c36486c5124e 0x14a4372491b9d4a 0x1cb40ef892b125f 0x247c1a9891b123e))) (q (q (w 0x2bb20efc62b1236 0xe145a5491b8abe 0x34444a4491f8c8a 0x77c4a086c70d8a) (w 0x249a0efc7cd10aa 0x77e0ef86c903c2 0x1a420f0c11f1545 0x249e35686b5094a)) (q (w 0x24ae32f84d70d69 0xf9a4a0c3a115f1 0x310c62a4949869e 0x77e0ef89449697) (w 0x177207cc0f911b9 0x123472d43fb87f6 0x237672580f88bbb 0x25020f0c52b03c1))))) (q (q (q (q (w 0x14dc44649418e4e 0x25162918e1c911b 0x3a025e4c39b1cf9 0x341174c3b8c6e) (w 0x337631b8ce8845f 0x34ca674c4751a25 0x186c7324d0d835e 0xc5413683169a23)) (q (w 0x169c23385aa862b 0x8be040822e862f 0x169e227803f08fd 0x16ae4b280931199) (w 0x344e4b280811375 0x34ce2ab855d08b5 0x6225b9c5db16e5 0x7fc196432f865e))) (q (q (w 0x87c03582429c3b 0x379e0ef8de69c43 0x142a57dcafb0661 0x17b2725c4ef0226) (w 0x2882716c32d1c5a 0x396e0a38a3f947e 0x1c543a486790f69 0xcb435d831b0632)) (q (w 0x39960ef86490bce 0x8826b1c9f51ac5 0x44c2844e758092 0x3a060eb85d89cfb) (w 0x3a8e03e822b04b9 0x141c089841b16c9 0x13da5b2c1df1442 0x1d346f3845b0ab6)))) (q (q (q (w 0x2f0c27b4ea583be 0x3ace51a8a8f0ac6 0x13dc37e802b10e1 0x77c51a8a8f09f2) (w 0x2fd43b880f090e3 0x41404140f183be 0x47c07b81568107 0x4c00e801e823f)) (q (w 0x288275bc8c90032 0x29fe2af85b914fe 0x3afe26b85790ba9 0x3b0e1dc834f0679) (w 0x221a6fdc6b91bf5 0xa1c66e4ec59456 0x1bf2763c6990d3e 0x6bc6dc4ec9870e))) (q (q (w 0xb0c14e8e969b73 0x6945658183030a 0x11ec3248ada853b 0x2b2e0ef85ed0bd6) (w 0x3a5e37685910e29 0x2b6a765c7ff0849 0x3b360ef85910b26 0x3b3e44e87eb0795)) (q (w 0x4a518c3191461 0x16ea768c4d9099a 0x3022769c5bf08ea 0x77c6364c0983be) (w 0x22560ef889498db 0x2fd2595c1df1655 0x77c3a04bf583be 0x26ce0ef89b28e83)))))) (q (q (q (q (q (w 0x1d0a3a6c1df0e99 0x77c3a4474383be 0x1ed60ef87b48e93 0x1ec23dbc1df0f6d) (w 0x77c3b547b183be 0x1db60ef876c8ed7 0x3522135c1df04d5 0x77c0054d4983be)) (q (w 0x26de0ef89b68017 0xdc256dc1df15b5 0x77c6b0437183be 0xbae0ef82ea9ac3) (w 0x37a26a8c1df1aa1 0x77c4474de983be 0x77e0ef8e90911f 0x97a748c1371c69))) (q (q (w 0x85a76ac07d0456 0x3fc4dd4c5798ae 0x3b4c22d4ed781ea 0x3b6e3098d5a9db3) (w 0x2b6a76ec7490f69 0x182276fc7bf05ba 0x255a30ac22d0c2a 0x1952770c9d503ea)) (q (w 0x176c5b985eb08f6 0xa443574ee383ea 0x19c46674ee58536 0x2fd43af4ccf8bb6) (w 0x1e6a773c0750ebf 0x8823cdc2010e92 0x1c6a774c7b10f3e 0x163467c4eeb8b26)))) (q (q (q (w 0x161c2ab8da69ddb 0x3bc62c6871a9ddf 0x22c44dd807d02b5 0x644264ef396aa) (w 0x3bd64f4801d0026 0x3bde32f84d30d55 0x13c3e1832301e1 0x288401585e101a2)) (q (w 0x13dc37e86f90a0e 0x2a3c51a8b6109f2 0x1b9c75d88a3114a 0x17862c684e701f2) (w 0x145277cc74d08b5 0x7d41964efb8262 0x97c01982589dfb 0x3c061a58cba9dff))) (q (q (w 0x15963d788330ac9 0x20ce14f829507d9 0x45a107c20f0be1 0x14ac5a141178e82) (w 0x3c606880f09687 0x3c0e2c585871009 0x243a782c3570681 0x14d44f44f078772)) (q (w 0x3c2e30e86e49e13 0x174a786c58d143d 0x1fdc2124f0f8aea 0x3640ae4f11900a) (w 0x32145064f1382b6 0x3c5e3738a3c9e2b 0x19c45944f19948e 0x3c763638a0c9e37))))) (q (q (q (q (w 0x17fa78fc7870291 0x2ee41f545ff9a72 0x3a2c45181ad146a 0x157c373858d1d76) (w 0x193456d4bb993b6 0x3abe3138eae9a73 0x340a5bccb7910f9 0x4ac0ad4f218832)) (q (w 0x3c960fa83309e47 0x37d619f8df50681 0xd4c2f98f0704f2 0x30fc2f54f27941a) (w 0x3ca61a78f26987f 0x2832795cacf0655 0x272a796ca110d8a 0x14c42948ef51772))) (q (q (w 0x11a42318a8d0a6a 0x3ca4506867108da 0x3c1c79383071412 0xfc4804bb99e5a) (w 0x2c940ad84530b1a 0x18c404a8c270a76 0x1cbc77a84e5097e 0x118c23684691d6e)) (q (w 0xb245068a090ce2 0x3ca47938307060a 0xf965dc83e51e5a 0x1b242e0855f1395) (w 0x6c434f887d1536 0x118c3978ef5097e 0x3c1e338846d08d2 0x3ca65b5802d0661)))) (q (q (q (w 0x3a4c5048f071419 0x3adc7968bb907ca 0xb247938305060e 0xf96236846908c6) (w 0x27fc231c61d175d 0x27a4397853507ca 0x27fc320861d1bda 0x1d3476543e587ca)) (q (w 0xd1420c8b9688db 0xf961f28a0c972f 0x24e25d7c6450d35 0x13bc3e14bb98c82) (w 0x3b2e07f81529d6f 0x374a02fc05f18e9 0x18841874c7586a2 0xf9413c82730c32))) (q (q (w 0x1cac27186aa9ba7 0x19046f68f0793d2 0xc341878a0d0c7e 0x3c9e1f2827904e6) (w 0x55407f80f507fd 0x306406f4f2d839a 0x3c9e6e98f269833 0x374e7938dd31771)) (q (w 0x1eda0cdc19b0309 0xd0a793c37d0706 0xdc0c24f2f8222 0x1f7c2aa8f31830e) (w 0x4cc0c68195177a 0x25ec4e583c1025a 0xcfc1a18a110752 0xd5c36286cb0d92)))))))) (q (q (q (q (q (q (q (w 0x264c13e827904e6 0x1f7e54f83ca831b 0x2832799c6c51421 0xf020c6c3e5031a) (w 0xcfc1a18f358246 0x23b41b2827d04f2 0x63650683e5031a 0x3cde1d58357067d)) (q (w 0x2caa79cc09108a1 0x2ef279dc3190636 0x3cfe4f48f3d8abe 0x1b242718a111396) (w 0x25ec36e86ab0d8a 0x19041ac834d11da 0xc3c18689930c7e 0x3d0613c83e504e6))) (q (q (w 0x157c0918bbd11d9 0xd0c4bd89cb0782 0x1b2450889e91bea 0x1b94362872b0d96) (w 0x374c4c9827d1e82 0x9e41f28273061e 0x13843554f41831a 0x157c5de897a9e87)) (q (w 0x1aac38f8a110d96 0x23b429884e11396 0x264c31f86410a76 0xf94139830f061a) (w 0x3c1c0c68f4104f2 0xc3c186863f0c82 0x9e41f28273031a 0x3c1e1c38ada831b)))) (q (q (q (w 0x28327a0c52b1e71 0x7cc123418d831a 0x1d7e3af80729e8b 0xf3a799c55f1e65) (w 0x156c37c4f478366 0x1a4c6424f498dd2 0xf9413c8273061e 0x28340c68631031a)) (q (w 0x3d2e5958240831b 0x8d27a6c0e7022d 0x2b6a126c057049a 0x1b2c5064f4f8cea) (w 0x14540c883c09ea3 0x4ac296815b181e 0x374c12683e504fa 0x28340c6824b04f2))) (q (q (w 0x9342d381588323 0x10d412586c904f2 0x11a46e9822b0322 0x28340c6824f0d8e) (w 0x308c506853b1752 0x634125824f141a 0x272c29a8f3e8323 0x264c36286c91422)) (q (w 0x3d444bd8a0d07ca 0x2834372819111da 0x92e0c6824f0496 0x27a43958c731411) (w 0x1b2450889cb1e7a 0x92c78e89f50d8a 0x3d444bd819111da 0x27fc1f289930592))))) (q (q (q (q (w 0x28340c682191ba6 0xc3c3498f148323 0xf940c8827904e6 0x18fc3208f428497) (w 0x9e41f2830f061a 0x92e12582730322 0x1c7c4f48f3d1421 0x28344c9824b0e56)) (q (w 0xf941398191061e 0x377c487424b84f2 0xd6411a830d0a76 0x63413c819104e6) (w 0x23b41f28a0d1ba6 0x1b2c4bd418d8496 0x272a0c6ca0d031a 0x636506818d0d92))) (q (q (w 0x6465c0885b1979 0x1b14125ce0d1421 0x19040c686ad1412 0x25ec1a989930c7e) (w 0x9361ab89610d96 0x934139c6c713e9 0x2b6a13ccc23049b 0x36dc13ecf17055a)) (q (w 0xe241c085fb0976 0x372458b8a4709d2 0x2f4457685db0ce2 0x37b479989ff17a6) (w 0x27d432289af0c6a 0x6343568a090d8e 0x284432086e70c7e 0x9e447680ed0d8a)))) (q (q (q (w 0x1b244e586cb12f6 0x93612686e51e12 0x27fc33885e104e5 0x1cb450486411bda) (w 0x284439789e90abe 0x3d0213cc24d0e46 0x22444648b171e42 0x1be44ed84b5097e)) (q (w 0x19142af827914a6 0x1b1c36489f51396 0x1c8c50886e711da 0x27a46f689ff0ce2) (w 0x1cb450486410e5e 0x9f42fd4279849a 0x291c1c4838109d2 0x12dc5768bd1162e))) (q (q (w 0x294c07688910976 0x19142ed897b0df2 0x157c36389f50d96 0x18d413c86c91396) (w 0x1c8c50886e7135e 0x27a46f689ff0ce2 0x1cb450486410e5e 0x10145b24279849a)) (q (w 0x276a1e0c4fb04fb 0x163407081ad1bca 0x157c2dc8aed0b82 0x157c5a2889b1536) (w 0x12d436486db1396 0x9342d787390d5e 0x243c31f8641031a 0x264c3628a11070a)))))) (q (q (q (q (q (w 0xd64365897b04f2 0x3c5c10c8f3687cb 0x291c5dc89ff1582 0xe143738c931122) (w 0x9e44c986cb12f6 0xf944f4872b1412 0x11a612686c51422 0x282423488bb12c1)) (q (w 0x25ec1c2824d0e56 0x28441f289e90d96 0x9cc13c89930d8a 0x7b44b68ac084e7) (w 0x1d645dc833113fe 0x1b9c37d8961113a 0x1cac50486451176 0xe1479e80ed13d2))) (q (q (w 0x1b244bd89f51396 0x9340c686cb0d8e 0x1b1450882791326 0x31b2139c27311da) (w 0x1b7413942798ab2 0x9ce30e824d849a 0x17ea1f2cc850499 0x28ac42f8e070472)) (q (w 0x2c5c4298daa8473 0x176c44888971132 0x18d61d58f1688d3 0x11a431fc63112c1) (w 0xf9432286710df2 0x3ccc13989ff0dce 0x284412686c91396 0x291c31a46418d8a)))) (q (q (q (w 0x6360c68c5c8c6b 0x7d47038f19109d 0x6341d5863112c2 0x9cc4ff83e50c8a) (w 0x27a439786cb12f6 0x1b14508824d0c82 0x63431389f4831b 0xf1451e418d849a)) (q (w 0x21cc4538c930d36 0x217458b8861146a 0x9ce37386710c8a 0x55a31fc63f0499) (w 0x2a741e846418206 0x1b14125897a9193 0x18fc0c689930d96 0x93431389f507ca))) (q (q (w 0x92e0928514831b 0x31521f2ca8907a1 0x9cc681463f96c6 0x243e0fa832891db) (w 0x63612686df0319 0xf2a126c7eb1945 0x3a7a4b0cf17157a 0xca24b6c5db03ea)) (q (w 0x19f438a497b8632 0x3a420349938b1e 0x6360c68a0c935f 0x2a4e5c76b10cd) (w 0x17dc12149db8636 0x7c416b82468bef 0x27d60968c1493d3 0x34a24ffc59308b5))))) (q (q (q (q (w 0x148c5d34a09875a 0x124c6fd8506941b 0x2a7606a800a9423 0x1a7a5d3c76d17c9) (w 0x174224ac4950cee 0x150437c4ba989be 0x15646254bb98dd2 0x1d325e9c5bb0b7e)) (q (w 0x1d0a5f2c113022a 0xe0437d4c1580de 0x321656d8c5d8dd6 0x51a651c4b715b5) (w 0x1b9c62a485190a2 0x372662585be9b57 0xfba5aec1b316b9 0x20d42b34dd3869e))) (q (q (w 0x14bc2e84ddf8f72 0x37ee23c8dde9bcb 0x1ed274fc4df0ba9 0x374a784c3af075a) (w 0x31fc51e4dd38772 0x3c562738eb298ff 0x389a78ec53702ad 0x17ea713c7290af6)) (q (w 0x3c863388c550d6e 0x17ea765c0891d95 0x55a799c2ad0566 0x12e456d4f378a56) (w 0x3d0e25a844a9e7f 0x19027a8c52b0875 0x6d471e4641839e 0x3d4e07787429c7b)))) (q (q (q (w 0x3d5603581150291 0x109402580510489 0x3d663a48f089eaf 0x1d347adc4210a15) (w 0x3c247754f5d97ca 0x100c6ab84f69ebf 0x141c24d8aa69aaf 0x137c2264f618b26)) (q (w 0x3d9641c85669ec7 0x113c22684dd0a79 0x3da622c85669ecf 0x1d27b5c1c90bb1) (w 0x116a7b6c45b0eca 0x6fc47c4f6f8b22 0x3dce32886fa9ee3 0x90c12382a70449))) (q (q (w 0x15b42bc8d069eeb 0x3de603882469eef 0x90a7bdcbe51a65 0x44c6f34f7d80a2) (w 0x1bea7bfc3f7022a 0xfd46f346eb8dd6 0x241a7c1c1131f03 0x379a7c2c1bd03ae)) (q (w 0x9c6f34f8788f2 0x12640138b6a9f13 0x6827c5c50b0292 0x15247c54f8d82ca) (w 0x13e427d84791442 0x2cac5f1454989ce 0x18f46df89909f17 0x1d2418e4f8f8c6e))))))) (q (q (q (q (q (q (w 0x1b9c78a845a863b 0x354a7c8c5910b26 0x7ec1984f93948e 0xf1c58e4f958706) (w 0x1f763ee83b09f2f 0xd027b9c3871ee5 0x17d44404f998696 0x11642a28e97084a)) (q (w 0xdfc3754425948e 0x106c10e8ada8a8b 0x28a651487b09f37 0x2bc27cec21d0761) (w 0x182a65fcf21197e 0x7ac13f4f9f8466 0xd041a183b3076e 0xa41234fa1831a))) (q (q (w 0xd2c47940238046 0x18f431d88808053 0x3e963ce8f749f47 0x3e9e249849b0d31) (w 0xcc27d4c2cd0f61 0x3d327d5c1ef0706 0x45a7a6c0f901de 0x3e40784fad81f2)) (q (w 0xa3432a40f1809e 0x3ebe0fa88870662 0x1c6a7d8c3b907d5 0x2ac0324fb38cf2) (w 0x1bbc1b587189f6b 0x3ee624985be9f6f 0x159c41a87f30811 0xd440ab47f388f2)))) (q (q (q (w 0xb6c16787b0906b 0x3eee23e865685b7 0x3ef62b1855b1009 0x3d2a16cc2d91f51) (w 0x90a7a5c38306fa 0x1ec416c82a70ebe 0x25ea16cc0f90e86 0x11547b4497b8702)) (q (w 0x2cac16c82409ed3 0x3e1c27d42d981f2 0xd741994f8789f2 0x3efe29b8e089f53) (w 0x3df20f1c57b03c5 0x11c1214f7d8096 0x1367be850b009a 0x377a7bec47b0d41))) (q (q (w 0x2d4e24a854116a6 0x3df66258f7d08b5 0xcfa7e0c3211101 0xc6416c4fc383d6) (w 0x9fe0c6827e9f8b 0x2e8a530c18d14c1 0x6345d94ba3831a 0xe5e0c683969767)) (q (w 0x30c21cac18d0729 0x6345cc4c31831a 0x31ee0c68c7a9733 0x2bd2645c18d1915) (w 0x6346684af5831a 0x4e0c6801299a3 0x2f324c2c18d1309 0x63400c4bcd831a))))) (q (q (q (q (w 0x760c6801c8033 0x2e42180c18d0601 0x6346ba4b91831a 0x326e0c68c9a9aeb) (w 0xe42705c18d1c15 0x6345634391831a 0x34460c68d10958f 0x3b4274ac18d1d29)) (q (w 0x63414e4ed1831a 0x6360c68e50853b 0x394607c80d1022d 0x322a7e3c11b105d) (w 0x21ba7e4c7310736 0x4cc19e4fcb8026 0x3f3e17186a09f9b 0xe2a514c2ad1451))) (q (q (w 0x24452f438b8ed6 0x744174fd18a6e 0x131474a80131fa7 0x6441e4fd589a2) (w 0x26527ebc013003a 0xc1c6e94fd9837a 0x2543178e7e9ba7 0x3f2e00c8fca9fb7)) (q (w 0x19742f84fdd803a 0xf9a32ec625040e 0x3f865308fdf958e 0x3f8e009801d100d) (w 0xfc41f583b3158d 0x3344563899c9fcb 0x23ea1c9cfe50726 0x1c0a4cec8d101da)))) (q (q (q (w 0x12c2854703870a 0x3fa635d83289fcf 0x3f4e00980191fa5 0x3fae1be83830f69) (w 0x3fb647280ed12e5 0x237a7f4cfe90df9 0x3f6a46fc537012a 0x176c2f64fdb8a6e)) (q (w 0x23bc076897c9fdf 0x3fce07688e69fe3 0x7344574ff592ea 0x18bc7014ff78372) (w 0x12d41648cfc9ff3 0x18845138eff0c1a 0x18bc12f4a27845a 0x19142f74cfd8612))) (q (q (w 0x7ac62783428bdf 0x3fee05680c4989f 0x2ba27fec0690295 0x3fc4264ae9824e) (w 0xbf413f4fff81ea 0x73c60e500185e2 0x400e0b2827e983b 0x40160df81d711f9)) (q (w 0x2ea255acab50875 0x80c7d050078a6e 0xef413f50098666 0x5947ef500b877e) (w 0x16fc0338f429fbf 0x59c14e4f43829a 0x141c0278f4ca01b 0xa760b1829ca01f)))))) (q (q (q (q (q (w 0x297a808c6e90a95 0xb47c350138a6e 0x3f8e00c8fe2a02b 0x1e6e01683830f35) (w 0x3be280bc3b304fd 0x19d434f5019880a 0x2f94249845aa037 0x3ac2df8cf51da6)) (q (w 0x3b4e1fb858d027e 0x3f8280ec22d067d 0x407e0c28fe182ca 0x29a810c3e705f2) (w 0x6041f3848b060a 0x407e7f08a61203e 0x3f32811c1bf11f9 0x4840a950258456))) (q (q (w 0x46c14e502780fa 0xfc417c8a60853b 0xedc80b48d391a6 0x40a629b8e84a02f) (w 0x286c1ca900b1b75 0x4cc4264dbb943a 0x3ac3a6502b825a 0x1b4448a502d81ca)) (q (w 0x40c633c8716a05f 0x404a819c01b0539 0x176c6ab5013812a 0x377a81aca2b151e) (w 0x40de20d8c550dda 0x40e674e8c6b0c29 0x3c2438b86970795 0x1b9c1c286fb177e)))) (q (q (q (w 0x1c9426585d48d2f 0x40f63988b90a077 0x2ede8058bb704fd 0xf2a7efcc311fbd) (w 0x402c0d2503f937e 0x1a6a820c65d02c6 0x23451350438cf2 0x4b428588490832)) (q (w 0x3bc76e4a278222 0xaec77b504581ce 0x2bd2495c3971256 0x2ba47518ed5077a) (w 0xb42f28de69dab 0x179627d832d08f2 0x30c26f3c30107d9 0x3f9463d8ef785da))) (q (q (w 0x48c0e28156a08f 0x24743658946a093 0x4cc09689baa097 0x413e8058340a09b) (w 0xafc1ca83330406 0x41466dd86cb209a 0x604149808d04ad 0x402c0ca8a230142)) (q (w 0x4cc096886f067e 0x415666a897ca0a7 0x9cc65e50579582 0x335482cc97d124a) (w 0x25dc82dc6c712ea 0x412c8298219045a 0x416a829c97f037e 0x2cc41a189770432))))) (q (q (q (q (w 0x6fc828897f20a6 0x416e070904b0b0a 0x23ea82ecc6b0c11 0x416c82fc9130d96) (w 0x27b43658972a0b7 0x416e2c6905b20c3 0x4144831cad512fd 0x23ea832d04b037e)) (q (w 0x1b444f7502fa05e 0x416c817906512e6 0x40be2c280e10b1a 0x55a82dc5351519) (w 0x10a832c1d10a72 0x2f7434f45dd8bba 0x41a60df9050a0cf 0x32ec1a083950335))) (q (q (w 0x167c2cc88a10af2 0x6fc6dd9069209a 0x21c20cdd04b20be 0x19fc42080d106fe) (w 0x3a2c6c48dd7172a 0x10842af86e709ce 0x24cc47848719706 0x280c43881ad0366)) (q (w 0x27b46dd904d1662 0x1b4450b819b1226 0x26e481780e12096 0x414c82f4cbb8d96) (w 0xeac6679054a0d3 0xd044ba821912ee 0x41a436383431662 0x32ec4bf902f01c2)))) (q (q (q (w 0x415665d897f15aa 0x6b40d98c2711b1 0x25ac070897710e2 0x21c430f8a9490e3) (w 0x23ea438cb830832 0xb1463550698246 0x28847698506a0d7 0x3b4e2738b7f1536)) (q (w 0x41544b9887115a9 0x21c665d897f205e 0x32ee268840f0895 0x38453a90511225) (w 0x40be2c2858d0d96 0x8ac13f81690275 0x287c1d5833f044e 0x41345108b7f1152))) (q (q (w 0x80c7d081111162 0x140c1cd8333143a 0x3844cb86d1142e 0x5a682586cb205e) (w 0xee41f78ef71fc9 0x25cc47d8f850e5e 0x73c6134ef78b1a 0x75c39790469fcb)) (q (w 0xacc146838aa05f 0x2a9c37e86f906d6 0xdae373855f143e 0x3b4c44d88a915aa) (w 0x3f9446c902f12e6 0x25fc4b480e11dee 0x5a6438904b02d2 0xe2e6628af31265)))))))))) (q (q (q (q (q (q (w 0x28ec1d783ad1e0d 0x106c7778eed172a 0x2e0c0d9855f1406 0x41344f68b310b1a) (w 0x23c4489819b1b76 0x27e450b86e70716 0x5a427386d50da2 0x244a0cdc9471372)) (q (w 0x8ac1a1838ba09a 0x66c07d81091376 0x6cc2af8eec8337 0x66e365819a90e3) (w 0xe2e1cd8a1d0715 0x402407d8adf1375 0x265c1cd8a1d0716 0x9620cdc19b0d96))) (q (q (w 0xea414b82930c62 0x25fc362833b06ea 0x16342af8a72852f 0x25dc82b838b92e6) (w 0xa5c19f8219045a 0x25fc3638ad512ea 0x66c1bd81110786 0x414c1c5429782d2)) (q (w 0x18c4599438b91f6 0x2b54088838a8753 0xe2e0cd816912fe 0x41a4087803d0751) (w 0x25fc1c584f101b2 0x329480043a98336 0x2b544ba8c7312fa 0x25dc164891d0d8e)))) (q (q (q (w 0x3164318826112fe 0x21bc01880ff007a 0x864115822d0676 0xa5c1c580d90752) (w 0xa5e0cd897f0a06 0x41644bb433b8686 0xea629d843a8717 0x21c46c588d9035a)) (q (w 0xe2c66a89730b1a 0x2b541a089750756 0xa5c0b4897f0d8e 0x66c19d822d0432) (w 0x291c44d836a852f 0x157c27c88171616 0x40bc77b897315aa 0xa5c4b4891d09ce))) (q (q (w 0x5a60b4819b12fe 0x315438a8e1312ed 0xd5c1a4897e8337 0x324a0b4c169052f) (w 0x24c67e433b94a2 0x46c09089ba8693 0x2874571901e86d7 0x1a1c304438b8736)) (q (w 0x21c62b688a08877 0x3c5c50ecc431979 0x58c05889ba94a3 0x304a571c1a50352) (w 0x138c2ec4b3381f6 0x31ce2cf88a09887 0x40ea67ec4031bbd 0x381c5014d8b8b3e))))) (q (q (q (q (w 0x384e0d888cc9b77 0x409c0a980891375 0x18b439586e49ddb 0x22403e882e9def) (w 0x202408d89089e0f 0x40260dc8908a003 0x55a80fcf191121 0x40be48490272002)) (q (w 0x40ee08083950665 0x114a825c7431e05 0x11fc22e84a1082e 0x41463f5887e88ff) (w 0x414e033821904b9 0x20b282ac9bf2085 0x58406b4f1f9e3e 0x4166141869aa0af))) (q (q (w 0x1742836c0670291 0x157c3a94e959d2a 0x1e8420c8e86a0df 0x100425a8d33089a) (w 0x20fc27d85bf1a96 0x20a45198a8f10c2 0x3c246f44e87904a 0x321c40b81fd1a6a)) (q (w 0x1eec20284fb1606 0x15747438e6116ca 0x6cc2738eef0b1a 0x192c69c41fd8bb6) (w 0x3a1e390905a9a73 0x72838c11b10dd 0x2282839c56d0af2 0x16ac723507582ce)))) (q (q (q (w 0x52a723c237119a 0x6fc47d4bed97da 0x41e62bd8e48a0ef 0x2952632c42118c9) (w 0x20a45bf88611152 0x106c2c9867d0a0e 0x41ee29c8ef694ab 0x21c283ec1d7208d)) (q (w 0x10342f848718af2 0x41cc7e5507f8cb6 0xc942f64fcb8ada 0x2a3c51587c309f6) (w 0x164c7ae8c3aa103 0x7fc2f18a210636 0x2c0c6438825102e 0x1b9c273908109f6))) (q (q (w 0x344a2f1c0ed0bb6 0x10640678f67011a 0x8dc281850b1eba 0x36fa643c8f11372) (w 0x28d47b3c3310bce 0xe1441688250eb2 0x288464389fea107 0x178c20084052106)) (q (w 0x3b45de8c830ab6 0x26e427384f111e2 0x321e3738169070a 0x404c0ae803f06d5) (w 0x29bc04a81c51fb6 0x42162d78913190e 0x2f94843c9ff16c9 0x320c581855b03fe)))))) (q (q (q (q (w 0x404c47880ed177a 0x209442e8d451226 0xe144dc84e72102 0x4442ed86e702d2) (w 0x420c2ad9086a027 0x3b45de811517ca 0x10142018fdb11e2 0x139c84290130802)) (q (w 0x404e37389b902d2 0x574789803f07fd 0x2540e288df1fb6 0x3c4246fc5af14de) (w 0x288428585930096 0x139c3bf88250292 0x28d47b38aea9fb7 0x320c2ad8fdb15ee))) (q (q (w 0x23c47b3c0ed177a 0x26e4273891311be 0x237e3738385128e 0x8bc46f81111661) (w 0x5a418f90131406 0x404e31788df93f2 0x223c81fc3af207d 0x1d641988f9503fe)) (q (w 0x42063f188a31042 0xd544788c871ecd 0x5a41c289b909ce 0x4202643c62f0dce) (w 0x280a7b3c4fb15d6 0x141c5b28419152a 0x2f9422d85932103 0x156c7b384052106)))) (w 0x3b45de81151906 0x139c643835511e2 0x18bc37383851372 0x404e4fc901302d2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,3173137230899041058820),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,1333091880732368901),(20,1135008823070654488),(23,66498889919009148279898245),(32,108312969494662),(38,103374078441400680801665031),(41,84929621543246900267909127),(47,7969822193993922060423),(49,131404995559591),(65,65288783476248604302254213),(90,113260906021007),(105,155035032051733),(106,12544200348019135275027),(107,130869245464505973024653331),(120,2619671858843062804484),(124,548888),(139,2435078316766309433348),(143,65289927187903518518485139),(161,1121523314164293729),(180,761166616981053492),(181,122060556427411),(197,7047381403118297317523),(198,477901681466873220910678270105),(200,33249260523574189116170278),(205,7748497031952146771630088902131764),(239,15089819494550180372486),(240,127008022667411),(241,1153060609002840217),(242,990910679572062229),(243,1153060607592603709),(254,11651134591249410089055721732343920048822185302761933721731078),(256,10773348923201055662084),(263,8707908163811694452869),(264,810742502202318980),(265,564557484216872358152156381316),(266,1026919682362613892),(267,1026919682631049348),(269,8412530502476195242009),(272,1324083581899038726),(273,1324114368224616454),(274,1324114368627269638),(276,8117414157133750108307),(279,8523422683936004055175),(282,1035923583082487942),(284,8539926918379562255679575762018345),(293,999917878961758361),(294,97020466425127798177136672),(309,1806001728584532012),(313,13245325257006199382081),(316,2535576054278599099717986134999084),(318,255924466300163609241788862052647153520837195420868614),(319,102266259734690),(327,130870204740245898366582796),(331,12416524340),(332,125355601207437),(334,549711874340253389903537275027),(341,886461785994385625646570528800),(346,130870278536229392593764366),(351,8191183127276483240086),(355,8781442908838572581009),(364,402911936794567094396327479338964495679492),(365,14610330271413866733609),(373,277330607695589446404865884176),(375,62870599741582824055120008),(384,1085473625552068770),(394,1080969475564830864),(395,123160269340830),(398,19949416080169151068422148),(407,72544293960510362747142292),(413,13614260143428863828028),(420,1085468676608802961),(437,1116980129031184516),(439,4612100385331395133472),(440,32038858743756181790359570),(453,477900472430341611144162304148),(456,9445602261633315627153),(457,77380587377133458709299360),(458,103915996954786),(459,139100905914530),(468,9187307303958264094870),(480,2096708327793159494998872281430406908870143827015645691910),(498,19647258394216945212882952),(505,80273342496835),(509,218259904036963),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(517,990910679573176468),(523,1026937276964839556),(529,1468220762757849094),(530,8377442331324636958349244783542278),(538,1035945575865442438),(541,1085495069048692902),(542,10330361346455935041553),(557,15053020595190753755202),(559,923326993851793540),(561,1153058409308422337),(562,932334193106534532),(564,115154353777909426801123369),(565,986377388634980484),(566,30830486412040401280090116),(567,119860593524899),(575,70126110225840185325715588),(577,9445818464106941358256),(586,1657386791655301168),(595,118210252177561),(653,1013431976379195542),(655,1121518367436087446),(656,8560262142083107987609),(674,1711436585125814331),(676,465562775817001839479646700767038520082452),(677,126035018123768025208995866),(680,1008928926440472731),(690,262472305979671137239970709570),(699,9445872500154570481824),(723,70126110225840184721842312),(724,8301863588420205617302),(725,136348636086288),(750,623994324093648022934819766405),(752,309518259008063673663643885592),(753,170158299319668615636949563173366107676694),(754,3791545928077335452654124609426299489769111558),(759,13134644792563807584292),(763,89464606292576719482421256),(767,886432171481282684980134993958),(769,8597155634078012473497),(770,57430433512784046031290513),(776,115461603292203209733185598),(778,130857387729065),(794,1860091657854001255),(799,36876406926329292692013126),(800,7969952812678377578646),(809,13429734148748914294828),(810,13429788193594314162220),(811,13429788191944442740780),(814,1085493417432424617),(820,1080994217999302828),(821,1135039063399170220),(822,1135037413527748780),(833,15053047628335000698926),(837,131957436235982),(838,131957436235950),(839,131957436039342),(840,131407076245678),(843,8195039380925048224413741102932021),(856,9445818464103182475345),(865,1927607717301207090),(881,1531332181376016466),(885,1711436585125773371),(890,107599010185718710017753149),(895,1711436585126035516),(896,309521885785527021148983107625),(897,14020088505352482988085),(926,1265559329550417942),(927,188574432346206),(928,1769950938648330244),(929,1787965337157812228),(930,1896066026362781716),(931,124824616366432827151122451),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(935,208919893876828),(936,15385147558008749203476),(937,27808430166941764950343700),(938,116561185874004),(939,9445602263833815408807),(940,3547445),(941,126033542186047456325828627),(942,1711436584052031539),(943,19948161548430509430849540),(945,3318025),(946,3350793),(948,3350799),(949,1751958533056086060),(950,1769972931565568044),(951,124825649438156246720233486),(953,7010478905023045746830),(954,9445818460800285515857),(955,14497276039),(956,16980574292),(957,3350807),(960,3449113),(962,3514649),(963,3547417),(964,3186971),(965,3219739),(967,3318043),(968,3350811),(970,3350817),(971,3219749),(972,3252517),(973,16616749597001832857537264390148079622),(975,3252519),(976,3350823),(979,12987016787982039646225),(980,3481897),(981,3547433),(982,1032561983153050853043941572626),(983,14352044320389790793794),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,14794766178158820032578),(989,14942340130748496445506),(990,124826092304153396034289690),(991,277330608654923736974124138512),(993,1878068121400131634),(994,4501446958431162843186),(996,1873533183275270176),(997,1531274456545517588),(1000,14056905428455328612372),(1002,3350845),(1006,1842007436194955310),(1007,1391648023146627120),(1013,3547457),(1014,3187015),(1016,3252549),(1017,37480390189264943884836868),(1018,3318085),(1019,3252551),(1021,3318087),(1022,3318097),(1024,3318109),(1025,80273342496875),(1026,14610298737421724516418),(1027,756685010740740136),(1028,1026900988382969956),(1029,954843394345042004),(1033,864771401797632064),(1036,2941269),(1037,1540284404713824326),(1039,4501428928088392564768),(1041,2810153),(1043,37782695435645196773670965),(1045,34155954856778657585217574),(1047,1134987379439861884),(1048,1080944183911415920),(1049,9445800424966601416864),(1050,7969862722541807911060),(1051,963850593599782998),(1053,12950091770787864870978),(1054,1035908187637710950),(1057,2892057),(1059,3121493),(1060,684627416702812184),(1062,1008886589873487968),(1064,10331032466363766743060),(1065,3449189),(1066,3481957),(1069,2941225),(1071,3449191),(1072,3481959),(1076,33853944789819434383802372),(1078,2271904730338006202848682145497134),(1079,810728206269186100),(1080,136354543149262),(1083,34156213174254881468710950),(1084,3481969),(1085,7969822190145161576581),(1088,1860053722890649650),(1089,106114214781063),(1090,37783101318059662709923844),(1091,107605761626495690282967060),(1092,864775251229179968),(1093,15385039458423552778281),(1094,1085494518890045575),(1095,51177427936563469212387987540404125700),(1097,1715933587817988144),(1098,51177427936563469212387987541813526534),(1103,3137893),(1104,136354073264332),(1112,136349710737540),(1117,4612194980714644938793),(1124,29319919527907518755242016),(1129,5192774760216294470220711923540121),(1134,186922681524277),(1135,2765620475371745878510035155682927566568202305),(1142,4612194981816908169281),(1146,9445818456959310536864),(1147,86871217586308),(1152,84122774044758),(1159,11363649245956354228265),(1163,8301863588420205617300),(1165,4612122914324513988628),(1167,14020088508101866037301),(1170,1080990366486618164),(1171,77380144848956866029813934),(1172,810732055700734004),(1173,633901773564580928394022592674),(1175,1153058409375523000),(1177,6789163015433339715732),(1179,12987016787981436035104),(1180,130857454854313),(1181,1044953866242154565),(1183,1914089222039158820),(1184,139104395829441),(1186,1013430876867518624),(1188,7121298999746992873632),(1193,1391671665264181284),(1200,37783101291024319976538160),(1206,107599010140683813456879657),(1213,1387177408666705956),(1218,77378373745326614956474513),(1225,1720442134777831503),(1230,810734804546527253),(1232,1747442840008957956),(1234,20771479608898340437291402634765606944),(1236,1117010915759415428),(1237,8301863579623441465480),(1238,564567155771016743521914978452),(1239,97926090784100854744162325),(1240,15385147566807594008612),(1241,262468981064678267941168398340),(1243,63472786966907651102848931733105393708),(1245,136349240836228),(1247,210014908588079),(1253,1643872141999194156),(1261,25994340330651076257693700),(1268,10920927390935567114248),(1274,14295490707),(1279,123314344738327250707513410),(1284,210014103412795),(1286,8302025743298779676831),(1288,115465033855101944296251471),(1292,12618036870511105556559),(1293,101167217877125),(1294,1724939137335468070),(1295,210015110283326),(1296,1540282755446382614),(1297,779213455983067284),(1298,210013029818430),(1299,275401534672840234667767097794060692669897128867938328),(1300,32040297639337375192899590),(1301,3416421),(1302,34156213174253781957345348),(1303,28412966809682178847457288),(1304,11363577188362718978073),(1305,3383639),(1306,3416445),(1307,37782916796576829731733536),(1308,4612172460519766794272),(1309,37783433323428041827393568),(1310,1720442135448969278),(1311,1265563178176782358),(1312,1265563178176757782),(1313,1540282755446104086),(1314,1531274456680013844),(1315,3383679),(1316,3137917),(1317,6936791011218947203212),(1318,12349366422),(1319,123709488226454),(1320,37783101322570410706321446),(1321,37783433377478385121067088),(1322,463918595878543422),(1323,101715093749800),(1324,228705801322558),(1325,1482876),(1326,1157562001754161216),(1327,68010047175512486482985096),(1328,869299742987010207),(1329,65289115531152180200521864),(1330,1612349146651205702),(1331,119309091897396),(1332,119309897203776),(1333,14563876948),(1334,14563311640),(1335,14563876960),(1336,14563409944),(1337,3468402264857574031380),(1338,136350247157824),(1339,1535779155818987590),(1340,3121473),(1341,534845713204365852970920181800),(1342,945892588104166460805685567520),(1343,37782510954693660796125206),(1344,4501501003276764282912),(1345,1724931989905735712),(1346,19647332235236435579551764),(1347,3121461),(1348,1445673074249859080),(1349,1544795152240623686),(1350,1153058408301527209),(1351,3416405),(1352,2892117),(1353,3579082729299630407712),(1354,127558852591785),(1355,127558852731049),(1356,127558852731046),(1357,3514721),(1358,6896247072203837819571025601413124),(1359,2629941),(1360,1878030185027371028),(1361,127008090284182),(1362,101709120864280),(1363,210015110414430),(1364,3449173),(1365,1535756613347213332),(1366,1013428677843869846),(1367,14094852763866106617878),(1368,1540340480477945941),(1369,29319845709414273399390228),(1370,475424591909008455480214552640),(1371,210015110414398),(1372,1873533183140954144),(1373,999917878961684615),(1374,3137857),(1375,4058707070319363227680),(1376,4612194981816908087334),(1377,1445688469291827220),(1378,1153058409979486392),(1379,869296994543542434),(1380,119309092462644),(1381,484580867991042345405566264820243863289892),(1382,9445818456959310561440),(1383,210014103650355),(1384,1724940787072729168),(1385,3023207),(1386,16711122996),(1387,2072660),(1388,1080943079768596521),(1389,262470492037476332793191841836),(1390,2072628),(1391,101166412382343),(1392,968383332164452484),(1393,614085361879088194185183019140),(1394,12349259839),(1395,118761685434503),(1396,855785095612801159),(1397,15384967400829514850324),(1398,4612100396326377136148),(1399,92369782513704),(1400,1720437186975481918),(1401,16644317337),(1402,105015844151461),(1403,3416373),(1404,1153060609002676412),(1405,1535760461839237140),(1406,25692699239112873404039188),(1407,14563876950),(1408,196828688343107),(1409,30528992889958886600376340),(1410,855785096015585430),(1411,279804976653788186213557207060),(1412,4612194981816908349520),(1413,3514709),(1414,9297843613625530097688),(1415,10805780576),(1416,828755251108577392),(1417,1153060607593250925),(1418,8302007728899599098006),(1419,3383655),(1420,2941285),(1421,210013231210558),(1422,210013029646387),(1423,14020088513050473963612),(1424,1531270607113969684),(1425,9445746394416664543325),(1426,4612194985664729186352),(1427,4169459608299785142320),(1428,4612194985665198800944),(1429,2150190453584585897409895756611588),(1430,131407076188334),(1431,77380144857964063808397509),(1432,127005942423702),(1433,99516473852051),(1434,72846340749789059542712456),(1435,972883634532065416),(1436,77380144857937673180225672),(1437,116558501437524),(1438,3121509),(1439,37783433282875301464145940),(1440,118761551667348),(1441,7932820611758193541265),(1442,208915598639164),(1443,435603969843311442845647254391972895924284),(1444,1044953874766004233),(1445,1616859344019447902),(1446,4612235516961863745596),(1447,136901613223960),(1448,4612122919274463871008),(1449,7464233777429623036575461338005552),(1450,7969822195093433688197),(1451,19647332181198188725927944),(1452,554661822473859659052858130574),(1453,1540284404713799750),(1454,96718677692073663508422681),(1455,1387154318989631508),(1456,3449175),(1457,1724930340168548422),(1458,31240779577655527425639675988981227375052806209540),(1459,139104865722574),(1460,1589839396126556220),(1461,262473514794756239832709087236),(1462,1535780805086429254),(1463,139102919516319),(1464,122060556427423),(1465,13134545706772720951337),(1466,4501442454832206561312),(1467,15385071001765033975876),(1468,1661881595122647120),(1469,1724931989905834064),(1470,3121495),(1471,3514711),(1472,10920927384338698674214),(1473,4612122915425703477313),(1474,29319919505397767626555414),(1475,1711436585461653596),(1476,1531278304836354068),(1477,106113677852696),(1478,29319919527907518889558048),(1479,13134568224770857803817),(1480,9445818439364708155552),(1481,19647332235247982129446932),(1482,37783433305411993916112928),(1483,12618469267207925514327),(1484,633901471333153050184327495884),(1485,1531291499445788692),(1486,37783433354935644281241632),(1487,14020088513050473668653),(1488,88521356894224),(1489,9445602261634255175839),(1490,9445602264933528436896),(1491,3910998008641085620268),(1492,8302034753247350358161),(1493,72845455256526777146785932),(1494,1333157302144147492),(1495,13577366650333441073200),(1496,3579082729299831734292),(1497,633901471333153050184327233708),(1498,136903559774294),(1499,67101803230257777208451222),(1500,1711436585126060123),(1501,117658348167263),(1502,4612100396326712680473),(1503,14020088513050473570349),(1504,963862685744357416),(1505,14020088513049064480837),(1506,1950085029682266120),(1507,7748358370276404903083675552161841),(1508,990898033041555609),(1509,15975263196342934249477),(1510,869296994543485073),(1511,475423382946137693177195593753),(1512,37783433354950489835978772),(1513,8276094665860639745236720700375072),(1514,7121289990348714803263),(1515,114861087508179586625601596),(1516,37782916774043986845630496),(1517,15385147560759206117436),(1518,3023201),(1519,34156139337732942207516704),(1520,2531609),(1521,89464680070542517336350758),(1522,15089828501747556081668),(1523,11363577184513824161817),(1524,8707709976289488437393),(1525,8117414157133011886213),(1526,19647332181193240051105800),(1527,136901949825174),(1528,2629913),(1529,1265558230038773780),(1530,1751936540138848260),(1531,138551418675324),(1532,8191210140627843072147),(1533,136897519493157),(1534,1878051627853299732),(1535,1265562078530912276),(1536,2810165),(1537,1265537886321934344),(1538,1445673074249875476),(1539,1121513967375269952),(1540,7748182559818357853107012967604268),(1541,16020111946448387969286152),(1542,136903425556564),(1543,141303955832982),(1544,10330415389651463372805),(1545,87421241950355),(1546,119988322751631005075972102),(1547,136901614051380),(1548,7084410007500874743955),(1549,138549270880380),(1550,10805780544),(1551,1121524414547886164),(1552,8117553784115428581524),(1553,1153058409375269017),(1554,7969822189595405762708),(1555,1121489226686472340),(1556,8191075032088595030158),(1557,1540314091527749702),(1558,11806208974137992675345),(1559,15790975944126590918748),(1560,106115557081250),(1561,1724940787072729136),(1562,4612194984565821653040),(1563,4501514520122959978537),(1564,140754200363161),(1565,15053034108739421585474),(1566,1715922041267961924),(1567,32644723813277031559643172),(1568,19647258394216945212899348),(1569,77380144799410672119316625),(1570,104465953972377),(1571,136901949644953),(1572,9334975842585475760268),(1573,123314603042287727034376258),(1574,1020100375804530819952653279273),(1575,963871486267080856),(1576,15237506057473788264470),(1577,62870636662092569238446216),(1578,1720442135448969310),(1579,68915856128044663374594180),(1580,963857191877664901),(1581,1607853794636169276),(1582,1711436585125765173),(1583,1013430327178879174),(1584,118761685827731),(1585,13577312605488041033805),(1586,33249260460539736580341767),(1587,8486475169635755163801),(1588,13356171399),(1589,131957435981998),(1590,33551491928950896100589612),(1591,34156213174254881468891184),(1592,77380144799408473029337248),(1593,9150598493086273863839),(1594,7969961819876021706900),(1595,1607847196761096240),(1596,196820165517379),(1597,9445602261634255175840),(1598,1657386792527913008),(1599,115465624150921100168577086),(1600,9445746396616225038496),(1601,309521885785468468857410125844),(1602,517249969098023311461261407400700556984364),(1603,337600154731608214538019352335347362570262),(1604,9445746394416664543327),(1605,633898145016036472503902929055),(1606,9445746394416664912032),(1607,9445746396066469306528),(1608,972878685320454277),(1609,14020088513050473963580),(1610,9445854494553160745144),(1611,9187564043226247266488),(1612,1153027619828392096),(1613,477902286077402023408285507729),(1614,12348547095),(1615,127006345199791),(1616,8117504253864033755205),(1617,18777495616067495222851165422361100332),(1618,104466222637215),(1619,846777897163235461),(1620,1080990368634101844),(1621,37783433377477284535599152),(1622,4612194984565083340848),(1623,9445602261633180622909),(1624,127005942268039),(1625,138548733993084),(1626,67102393539577835217404049),(1627,7674638256169192398983),(1628,16040525999),(1629,8302007723402040770693),(1630,1612349146651205670),(1631,115465624470698664615796830),(1632,9445602261634188050582),(1633,72846082459336082153635976),(1634,16644251799),(1635,8855121781692070961176),(1636,8781650092015765151889),(1637,8855391997672062066729),(1638,11806425149670160670752),(1639,4169428086951623770150),(1640,1139516821281816738),(1641,7969822190145564254356),(1642,136905372737720),(1643,846816276540187612969203023894),(1644,202317723689008),(1645,136903627292807),(1646,307042076661112988414421516332),(1647,3023129),(1648,968361341395042451),(1649,118209647992979),(1650,1116998822943662096),(1651,7121289988699447361695),(1652,4612235513113841639501),(1653,1585320401323024416),(1654,106115221414038),(1655,118210453504159),(1656,118210453479583),(1657,7969880750134456926341),(1658,1585320401255964704),(1659,1153060605445120093),(1660,29319919527918514005606420),(1661,127008492937429),(1662,20605184120177088693891282883716882498),(1663,1026918033095172228),(1664,1117015317564457119),(1665,1612350795918647366),(1666,13208985767694482415717),(1667,981897982156210240),(1668,111225344823614089892069413),(1669,936845490254913669),(1670,2398355975300804935697),(1671,126035018141782973071532082),(1672,633901773564598946092073427106),(1673,1116972981131706408),(1674,118210386124864),(1675,999917878961758343),(1676,13134644792563942072388),(1677,71637415128356456358346950),(1678,12987070831176964505632),(1679,208924121587772),(1680,1711436585461653564),(1681,114857251049340192068108348),(1682,210013029539887),(1683,126035128889805808591347748),(1684,210014103388219),(1685,118761685508231),(1686,7969961827575153287318),(1687,1711436584052031547),(1688,118761685827743),(1689,123314344747336099095494722),(1690,307042983687519092713074475052),(1691,307042983687532610109160570929),(1692,2535581007852476998544656895000622),(1693,13429788193594314162225),(1694,195720251220004),(1695,114859759342597481028755488),(1696,136355616866513),(1697,1711436584052072507),(1698,1612345298024325127),(1699,10330559509787811454981),(1700,6896281739058667973788143892611076),(1701,108211847827261846859669536),(1702,1603340847884836932),(1703,1603336998922854436),(1704,307042983687456031321362907180),(1705,25636462686),(1706,136354408882380),(1707,107606942186589563183054925),(1708,12147720276),(1709,130857454854359),(1710,8892375587506359509128),(1711,14094897806459651350560),(1712,14905446628855839596585),(1713,1026940575633997924),(1714,10920927381589449711621),(1715,1391629878721429524),(1716,14508622630536774728974344),(1717,14094897793815267631136),(1718,118210252030111),(1719,972895727079120967),(1720,14610325754071686414352),(1721,72845418376549429549342860),(1722,8043748802220791185540),(1723,2271899778577775274351287710793772),(1724,132506722295983),(1725,981902380337037398),(1726,1950127362490720288),(1727,9150521906050125414545),(1728,7674638256168252850309),(1729,4612122919274463854624),(1730,14942340134597927993410),(1731,14610298741271156064322),(1732,12987070831177568526368),(1733,76473450434699699634307231),(1734,9445602263833815416977),(1735,1265564827913945120),(1736,29319919473846178935898120),(1737,126035128889805808591347780),(1738,72845455265533976401526924),(1739,1080983771162443888),(1740,1044953874564259973),(1741,1715907196182986784),(1742,118761685901471),(1743,8560262142083242008711),(1744,8892375597402098376839),(1745,1044953874766020741),(1746,70126110225840185393381574),(1747,29319919527918515347783700),(1748,936845490187804805),(1749,1720443784716410974),(1750,122060287959175),(1751,8117490733720645304465),(1752,72845455265533977341075596),(1753,127005942472863),(1754,1468220762757849127),(1755,1612345298024800335),(1756,11806208974138261053457),(1757,13135198799639874412580),(1758,12544240884268098854917),(1759,14020088513050138124341),(1760,9187564043775398912184),(1761,1121528812863496376),(1762,9445746397715736682656),(1763,9445746394416597434527),(1764,8276094662233603991441755060322336),(1765,1035950524204638342),(1766,6198822165229935296552),(1767,1540353673946349638),(1768,1914091971422060592),(1769,9445818439363701506207),(1770,77380144830940816776732848),(1771,29319919527919614859411478),(1772,118761685827737),(1773,34156139337732941200752657),(1774,65288783381672462371586183),(1775,307041169819187842248950251586),(1776,34156213124709237045723168),(1777,7969822190145161560199),(1778,8302034753247149424800),(1779,633898145016045481903791554720),(1780,562165247648998981496703378317034425663532),(1781,756688860038086696),(1782,1121527164670107745),(1783,136900943011993),(1784,815243901531111464),(1785,1724939137335443494),(1786,1035932380249309352),(1787,104465953898535),(1788,12544200348022960726041),(1789,307041169819187842248950194242),(1790,33249260510085932839911446),(1791,9187523510828929777860),(1792,4501514520123564343376),(1793,9445818463007429894320),(1794,197370525368382),(1795,1603340847884836900),(1796,9445818456959444779168),(1797,633883637721715640168799756436),(1798,4612194980714980483113),(1799,75263934305763913476087968),(1800,9445746397716005191833),(1801,1116971878934913049),(1802,25692699239116721896177684),(1803,9445818456959444811991),(1804,120960776315013),(1805,130857454854351),(1806,11363649242107861958661),(1807,981901280825409620),(1808,10920936384940078211079),(1809,7969714099905612644485),(1810,972895727280791687),(1811,139104060448961),(1812,65289115531152180200521876),(1813,1950091627557437460),(1814,30528992813381748808515604),(1815,118761685901462),(1816,7969709596305985274001),(1817,36875853429412795251048468),(1818,1121520016703086742),(1819,12544781312374891642900),(1820,1873523836016951304),(1821,9187451432340009697428),(1822,11806353092076256960529),(1823,1121523865665151129),(1824,1724939137335443526),(1825,954847243642388564),(1826,7969822190145161576583),(1827,74962293191678570259578896),(1828,9445746397716005191839),(1829,1540278906014343187),(1830,1616845598379098182),(1831,12987016787982039588881),(1832,108099036849946628),(1833,1585381974309847132),(1834,123709487833223),(1835,8302034753247350726816),(1836,9445818456959444811936),(1837,28412966877236173258014740),(1838,68010194893607205894095007),(1839,1139534415481462938),(1840,12618036870511105581135),(1841,1878034033519509524),(1842,34896786059861623617969037133244302518922451664900),(1843,8302034751047790600351),(1844,9445746397715736690893),(1845,123709958086810),(1846,72241878047170970334658756),(1847,13577312605486631624745),(1848,37782916774054983438344217),(1849,15680241429891399680048),(1850,1324083581899038729),(1851,4058720597062372016160),(1852,7674768869354546274440),(1853,8892253978219376681096),(1854,12617996332616565071891),(1855,8892375602351109079176),(1856,9445746396616225063105),(1857,8560329682881567031432),(1858,972878685320454279),(1859,1139547610023395497),(1860,140754200232105),(1861,4612181467719021535264),(1862,711647912471830561),(1863,711652310518341665),(1864,136904298913951),(1865,981897982155882520),(1866,68010268698603397403902087),(1867,210014103625815),(1868,6789194545579406041221),(1869,6789122479188201341073),(1870,127008962560169),(1871,9445746397716004733073),(1872,136899869220927),(1873,8560118005452407775367),(1874,3791296842547965798877896812522907600360095748),(1875,72846082459332233862955144),(1876,7121298999747529801873),(1877,10330361346455935025169),(1878,65289927187891973176606855),(1879,1153058409174278328),(1880,1153058406153920665),(1881,15385147574503101579341),(1882,1720497661390233703),(1883,15385134050510213890067),(1884,14093875484396838723671),(1885,1720443784515035223),(1886,12544348973408069525524),(1887,9445818456959444689056),(1888,103366625956788304536084501),(1889,869287647956426902),(1890,126041880375618785197236244),(1891,61147003104704680988997221355635703874),(1892,14020088513049064382509),(1893,6789163015433339715717),(1894,262472003526792244406432153644),(1895,1715907196317302832),(1896,1013429776952729733),(1897,1062184593820167800035664404501),(1898,8560118005452072231047),(1899,136349710721158),(1900,8276094660117651752209828521984032),(1901,130857387729111),(1902,262463237744553761983627837444),(1903,152464114477142015958780054190553332850734),(1904,8412679160296561352741),(1905,7383678546518012167724833513504809),(1906,8892402627796626940069),(1907,19948751844240868136501252),(1908,32038674249289998237229062),(1909,1720435536634175550),(1910,5030493194723090838058214343475346),(1911,29319808824936074953621524),(1912,1720435537305329726),(1913,74961370638302102265471122),(1914,1008926177124515936),(1915,9187564039927108141225),(1916,262470492037476332790507159556),(1917,122060287959187),(1918,11363649242107862130708),(1919,8560118009301034123397),(1920,99517547618454),(1921,119687567288493311217205314),(1922,136901949726870),(1923,9297920205609078169724),(1924,1819512527936544812),(1925,1153058409308422328),(1926,1720443783642538046),(1927,9445746397715736731808),(1928,262474119257666047147430658054),(1929,7969822190145161552008),(1930,15385147574503235821645),(1931,1720443784716410942),(1932,1860055373164896318),(1933,4612194981816908103728),(1934,8301863583471933505684),(1935,1544748417559986184),(1936,14094924823110016024614),(1937,7969961814928219381896),(1938,11363649245956354154516),(1939,15089914069593136472110),(1940,419245490346004150271289601012829079904276),(1941,115463779462994131352461332),(1942,534850247008244319655849689222),(1943,12349390871),(1944,990895282853200005),(1945,1612345298024652847),(1946,7084410014099555164311),(1947,7932928701997742473364),(1948,8560262142083242074257),(1949,2150190453584401461496005454520324),(1950,4612122914324849532953),(1951,17614238560735380151424580822902341649),(1952,8560257638483614703761),(1953,58491711424075266906401996520458231828),(1954,10920711208807335788549),(1955,11806353092076257017881),(1956,1711436585126027349),(1957,3300654586221255948571070830489630961832181764),(1958,3136185196506557620230),(1959,18777597050402363529304283675741339692),(1960,7932928706946014584982),(1961,119989023840511190087385094),(1962,10330568516986596392967),(1963,98538375230493961503506473),(1964,262463238002884740209226858500),(1965,12618036865013211381767),(1966,8296352310013454361379438493581316),(1967,1000371008217121584815337381932),(1968,14094852772111974023247),(1969,8560302668982195986568),(1970,15053101663283588055116),(1971,1360489753617170144185781189860499247757164550),(1972,1567320846489067599),(1973,77379554481080115716677777),(1974,17614096554156082120555970151365787652),(1975,123314344738325600836091970),(1976,123706333732904),(1977,14020088513049668362285),(1978,89471357796387604540751878),(1979,1013431426019229760),(1980,10920688686960572833809),(1981,17614238568164834107961725334996574212),(1982,67798091991571342324599619614803509296),(1983,247614304797877565876598923268),(1984,3689691126247949647876),(1985,247614304797868534487954014212),(1986,12953329760),(1987,6896266878942124250284575321800708),(1988,30225949706249592599814150),(1989,27039040427022260400586103174857123343236390338564),(1990,7010605009111549657230),(1991,1711473419906539573),(1992,1032565307809771293662220296258),(1993,27716837470),(1994,11363649248705133256724),(1995,14093735846417292222497),(1996,104465752596630),(1997,144296839210555928168030771995941166981159),(1998,96113402976907218217410599),(1999,127558852591751),(2000,106115221520534),(2001,227056332455986),(2002,118485651254114999571906566),(2003,1657386792527716423),(2004,7121289988698641997972),(2005,11363487112520941248532),(2006,108099036648620036),(2007,60487095108641117244522027164792856596),(2008,9445602263833815285919),(2009,1720437186371239983),(2010,59847953106111429574983815),(2011,210013029638203),(2012,12986944728737727963168),(2013,13429788191944442880044),(2014,119688268305299409180672066),(2015,9445818456959444320409),(2016,124826092322162294972129317),(2017,12752191651),(2018,3300654586220992242578763881274199464782905348),(2019,76168193389470842753155196),(2020,596755108134178589692453453983),(2021,8302030241950336450612),(2022,855785095411523719),(2023,13577312604387119996969),(2024,8301863582922177691793),(2025,1135026966690889852),(2026,1135030815786934396),(2027,1035947774888738918),(2028,1080952431926181952),(2029,566247472896414388415185939322684907372564),(2030,981897982156111924),(2031,3914975526336708766734282332037275),(2032,3914970574576477838236887897333915),(2033,981897982156013608),(2034,1121502421429985428),(2035,12617964804666367746055),(2036,114859316620739711664037924),(2037,14905446628856040955950),(2038,8264952076524132671509),(2039,1603338098971279396),(2040,8855247886883912065045),(2041,8412399899736201928725),(2042,8412526029114077519893),(2043,10805780496),(2044,9445818463006959730857),(2045,53199193144132843315757192),(2046,10330320810210796642311),(2047,1008890439170834528),(2048,8412404431376664789092),(2049,783720904035393691),(2050,15100813376),(2051,8302034753243592204433),(2052,125355131347044),(2053,105014904504479),(2054,4503239691822622491081436432613524),(2055,6936816843473529828916664262123541),(2056,126035128804232467466305562),(2057,41210956494615538339639423548533678145),(2058,56494218272293881969218881507607855110),(2059,106115691282594),(2060,17614319690375003757757909580850020358),(2061,13577312601638340788271),(2062,127006345199785),(2063,1715940185089040446),(2064,36557684859612732508375924543407251604),(2065,123707944345664),(2066,855785095612850311),(2067,55616823422433217687486599),(2068,1013411081966788743),(2069,1008893737839919200),(2070,15089819494548301324294),(2071,4624924235346375563368648531804260),(2072,1720442135448633391),(2073,67103500276667713221460115),(2074,15385048483766427336781),(2075,4259611131750837436435789586578192525781688386),(2076,1080990919531282601),(2077,6789217066326187851929),(2078,8892344059559383679136),(2079,14094753691269427855407),(2080,40047638594524447947353398521325863059),(2081,1657386792527462447),(2082,2150145887743171664255145149112326),(2083,9445602261633785413792),(2084,8302007711854551572628),(2085,2150175607069896720337864199553028),(2086,136350113390724),(2087,828756900309098646),(2088,3023169),(2089,8560118005452406841353),(2090,14094969864054763257903),(2091,8782981583767186716637715365003283),(2092,13577312605488510509093),(2093,1153058408905506985),(2094,8855482117501083828390),(2095,1294388),(2096,15033172020),(2097,12080611380),(2098,9187491959788853706900),(2099,1589832798251384880),(2100,98966315393076),(2101,131957435982015),(2102,1261083213888143380),(2103,309514329408786528776199782420),(2104,54407528636407517608443956),(2105,123709890871443),(2106,1117005970977054875),(2107,123707139039284),(2108,9445872500154973225119),(2109,9187564039924960534681),(2110,9445746381770670284962),(2111,1085495068914720932),(2112,2096639496730095985525872544896504646686004278324671594500),(2113,849264650383094281227517468692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7445aa88b102b5 0x42162d78a6f012a 0xb4c22d867b0d35 0x7fc0fd888f17ca) (w 0x22643e8875910f2 0x1cd233dc115113a 0x404e1e18a172026 0x41946f1811b1061)) (q (w 0x1f46ee50878a72 0x2d5484380f51062 0x14e42d78911161e 0x16bc5878c26a10f) (w 0x410e1699042a113 0x3b3456d841d0a0d 0xcac18c9043111e 0x3e542ad81ff083b))) (q (q (w 0x3845768c830fa2 0x1d6451988792112 0x324c44e88911132 0xe1427390870c8a) (w 0x1b9c09e80f902d2 0x2bac2f18fdaa10f 0x156c27386e71906 0x113c3c2906ca113)) (q (w 0x142c19884190f9e 0x422420090830bce 0xe143738bbd09ce 0x295461d8b64a0db) (w 0x303c50083ab1eba 0x1cac4da84e71662 0x4547b384052106 0x320c83681110226)))) (q (q (q (w 0x18c45de855b09ce 0xe144da86e70a6a 0x27fa836c72b02d2 0x139c7ed8a211eba) (w 0xeac33f8eea93ff 0xd04447845b1402 0x44408a8be51662 0x291c195831b13fe)) (q (w 0x7fc0fd87591466 0x1f4444e8891146a 0x320c2ad906d0df6 0x26d447786e7177a) (w 0x1cac18f84e71fe2 0x289a7edc169070a 0x10044748b31045e 0x191427385ef1c0e))) (q (q (w 0x225c42988911466 0x1b9c649889910f2 0x2a542ed88e8944f 0x106451383251102) (w 0x28cc18f84e70a16 0x3b43188c931122 0x13c68188e8864b 0x4440768f4d1662)) (q (w 0x2c5c07688d1064a 0x5a41c28c931122 0x156c202841c864b 0x2f4464184fb1f2a) (w 0x2aa443c88dd064a 0x225c44c87591466 0x139c649889d1122 0x1b9c0b48645070a))))) (q (q (q (q (w 0xd5c39590871fb6 0x419407a8f06864b 0x289e0e8853902b6 0x289c48a81211f8d) (w 0x289e29c81d116aa 0x8b454a8db320b9 0x3d9c4128f5a9b67 0x3c1e07684e715d6)) (q (w 0x113c22984a10869 0x28147838f5b8802 0x4cc417808d1b66 0x3f1e4de8503025a) (w 0xeac10c8a1d1479 0x28763388c0f0686 0x281450e81111f8d 0x285431885351b66))) (q (q (w 0x3f1e0b489150e56 0x2814681841b1bbd 0x13e46ab86311b66 0x1f3c58b88551616) (w 0x1bb419587c70f9a 0x139c7e386bb0d6e 0x3b448a89bd0b5e 0x285451388f302d2)) (q (w 0x355e80983250e56 0x13ec5818fc1102d 0x20bc0468f5b1f83 0x176c50e812d0266) (w 0x140c3188db3140a 0x14d43958a1509ce 0x289c47980ed122a 0x5a46ab9013064a)))) (q (q (q (w 0x5248298cbc943b 0x205c0f68787162e 0x3b427d8e2d1042 0x37f27adc6b70d76) (w 0x27fa7e3c5930836 0x2a3c3a38fdb9466 0x1e4427c8161102e 0x100c7e3845b1bbe)) (q (w 0x28143388f5b080a 0x16bc27386311b66 0x5a40768915137a 0x1aec50a8a2711e6) (w 0x13e23c8c6ed0d6e 0x217454790351bbe 0x19c410c8a55197a 0x303c50283430756))) (q (q (w 0x1bb43c881111662 0x139c6ab837d143a 0x23cc07689bd0b5e 0xc943958a15144e) (w 0x404c1ab81692026 0x41946f19000864b 0x3fd429c81d116aa 0x20223c8c31f01c2)) (q (w 0x48c07a8a5f00fa 0x7445aa8909205e 0x124421a4a1d8a72 0x840468b6b089e) (w 0x269c09681331012 0x1d645184a278802 0xa0416988ab15b6 0x402c4b08f1714aa)))))) (q (q (q (q (q (w 0x158c1c284e70756 0x38aa52acbbd0ab6 0x27fc52fc8210636 0x2bac27d8021104a) (w 0x40940968a271012 0x36cc4f88a55181e 0x269c28186310a6a 0x158c49a872b13ee)) (q (w 0x239c4848bbd0ab6 0x5a43c88385143a 0x2954607479189ce 0x1e440888b3113e2) (w 0x269c50e88e71212 0x5a449a872b13ee 0x404c19289fb06ae 0x251c14e8eec864b))) (q (q (w 0x3a8c103900a853b 0x3d407f89bb15d2 0x17144a38123053a 0x412214ec1d10b96) (w 0x244c14e8ef301ea 0x17c214ec62503a2 0x82c20982610d4e 0x2332353c625011a)) (q (w 0xc246208791835e 0x111459a4a1d8592 0xafc5db865d040e 0x289e0df86250b8a) (w 0x11240408b310869 0x167c450840d1cfe 0x413451385d10b32 0x244c0df84dd0d4e)))) (q (q (q (w 0xa744788bbd0aaa 0x5a428187350c4a 0x285c4a383250786 0x82c20985f0853b) (w 0x82c12d46258c52 0xce48268a1d011a 0x18a41aa88f10222 0xcd45fc89ba8d4f)) (q (w 0xbf45db43358456 0x41046894a2785e2 0x8dc19a825b088a 0xcd64a38a270c52) (w 0x96c32e8227176d 0x18a419a808d0826 0x26ea12dc947144e 0x2b8c5db433582c6))) (q (q (w 0x96c10582072016 0x96e0df89470b8a 0x103483f82531cfd 0x17442cc859f1142) (w 0x244c0df86a704b6 0x18a41e1873509ba 0x96e26888a084a7 0x3b45de855504a5)) (q (w 0xc9414e835511e2 0x94e0b48a17070a 0x82c20985dd0c49 0x1e145858548853b) (w 0x17163e387cf1466 0x94575877f0291 0x402c78245dd805a 0x1a5c2c987ba8d4f))))) (q (q (q (q (w 0x291c3f1889d1b56 0x1a5e3e38af70eb2 0x21743a1802d15d5 0x14142c985f91f7a) (w 0x94c3638324944f 0xc961d78ee884a7 0x5d40b38e951375 0x36e06d81c501fe)) (q (w 0x1cda571c1b50985 0x288239bc2530786 0x2eec59acb4516fa 0x355e28189070abe) (w 0x2cd62af858d1669 0x5a41c281231aad 0x56a715c2530222 0x4f45388095161e))) (q (q (w 0x3a561c28b3506ca 0x2540ac8adf1ffd 0x2b7e09e836514e2 0x13c44b8f4d0e89) (w 0xe142738b83168a 0x3a5456f87458abe 0x2cd256fc13d02d2 0x2b7a3a2c3850e8a)) (q (w 0x2b7e715873704a6 0xcc26edc1b51bb5 0x23040f681af1ace 0x113435484e104c2) (w 0x1004841850b0832 0x1b9c8159089011a 0x139c39c8d570c5a 0x94c4d183850786)))) (q (q (q (w 0x1cdc1ab8169177a 0x381465e46a98222 0xeac805828118da 0xc641a183410432) (w 0x279448385db1c66 0x268c1c28b310dce 0x1aa46abc3571262 0x2ef42ad856309ce)) (q (w 0x23940b482530e6e 0x94c18f8fed13c6 0x1d12354cadf02d2 0x1aa40b48adf9e7a) (w 0x24540dc83a88d53 0x1cdc3548cb306ca 0x4442c68e5a9c0b 0x23cc0d9816901da))) (q (q (w 0x94c35489ef1c0a 0x2a3c51983c09c57 0x19c0a6877f0efa 0x3bbc11b855d03fa) (w 0x163472d811509ce 0x7f60d9816901da 0x163450283c19b4e 0x139c39c8b310c5a)) (q (w 0x3b44fd89bd0786 0x381447981b302d2 0xd5c12986a913de 0x1cdc3638e2b0e6e) (w 0x1aa60dc8eca84a7 0x1cde0968133105d 0x204a702cb0f16a9 0x30c41f34e2b81ea))))))) (q (q (q (q (q (q (w 0x3a563538b0505f2 0x65681081950309 0x4f41b58a7116a9 0x16a44f6891303b6) (w 0x295c4f6899703b6 0x2d544094eed846e 0x23f40e281210236 0x38125aac72f0a72)) (q (w 0x48408d884d14e2 0x295c09e8b55120e 0x2d561298eed046e 0x1f4702ce2b02ad) (w 0x23f453d81c50112 0x29ee11b872f0a72 0x241c538809514c5 0x3bb45aa8a7b1316))) (q (q (w 0x94c11b813d14ae 0x29ee33b8ada94af 0x214c0f686211b75 0x89c44b82571dfe) (w 0xdec1ee8c310df6 0x19145e88555032a 0x284c4a3829d13f2 0x61a12bd04d011a)) (q (w 0xa7617c83dd1fc2 0x3a641f382271861 0x69c255844a96ab 0x170c2e685cb10e2) (w 0xbe41ee829d1fc2 0x95c01f803716aa 0x251c1dc904d011a 0x1b9c47880ed0e62)))) (q (q (q (w 0x139c4cb891314ea 0xfe52b825302d2 0x114c22784c50869 0x263c5e885e30802) (w 0x2344c68db30c8a 0x4cc09688130d8e 0x260c08884e70a06 0x18c437380ed132a)) (q (w 0x156c56d42578a6a 0x95c47e44ab8ac6 0xfc397872b11b6 0xfe52b825302d2) (w 0xfc1ab834f132d 0x89c77f403f84a6 0xa7212bc3dd1862 0x95c0ca83e7006e))) (q (q (w 0x2f447c28555032b 0x241c81583b91262 0x191431289e284af 0x241c81582570c86) (w 0x1cb44f586e70c62 0x27b44c58fed06c2 0x5a418f84e7007e 0x2d201fca5704a6)) (q (w 0x6940d083050b3e 0x2c146188fdf07ce 0xd3c0eb83b91d86 0x95e4a389971226) (w 0xd0c1d5821914a1 0xd5c363898d181e 0x1cac39789950ce2 0x1cbc1ab8b31131e))))) (q (q (q (q (w 0x3a5212bc25304ae 0x3e1414ec3610772 0x27b4498898b120e 0xfe129803f04ae) (w 0x94c01f8a5d142d 0x287c1bd8bd4807f 0x22a455282578dfa 0x20945bf80ed146a)) (q (w 0x28845398307035a 0x1b9c2c687331bae 0x265c2d7823709ce 0x342a2e1ca170abe) (w 0x4442e145cd860a 0x170e01f825302d2 0x2c2c523889b04ad 0x24cc07084f9102e))) (q (q (w 0xc1c0e786e709ce 0x157c2d787330b1a 0x8dc55288f1142e 0x170c1298997007e) (w 0xdec0d6894884af 0xc1c37e8d890756 0x1ccc373858d143e 0x205c52389970b5e)) (q (w 0x2c2c44d8a8f1082 0x285c2af80ed09f2 0x94c0b4825709ce 0x272c3294257807e) (w 0x3840d68c268b87 0x157c2738a731bae 0x30741d445e38b1a 0x2a9446d85e30222)))) (q (q (q (w 0xbf435745e3846e 0x16e4353866f096a 0x291c42088fd1d76 0x205c54786430222) (w 0x3b427c8bd114e6 0x18b4373858d0bc6 0x16bc0b484e70e72 0x26642af892104ae)) (q (w 0x24422f1c03f04a6 0x70c14e46a78246 0x1a9c488872d1286 0x22b24e5c72d11de) (w 0x6b425a84bf0b9a 0x21242c68dd714fe 0x139c4418123025a 0x1be22e6c1110abe))) (q (q (w 0x22a43738ebb0d2a 0x29fc4128b7f146a 0x4442e68bbb1442 0x23a22e6c55f0a06) (w 0x309c59886e718aa 0x3845bf81ad1152 0x16345398a211bae 0x29462af836109ce)) (q (w 0x2f4252bc0e11fc9 0x139c3738ebb0d2a 0x291c42085b90abe 0x2d5627c8817151e) (w 0x95c2f184e714ae 0x3a9252bc03f0abe 0x3c5427c80e701de 0x1784451804f151e)))))) (q (q (q (q (q (w 0x19c462a863f0836 0x295c59886e711d2 0x272c2e68a510b1a 0x178c1b0816909ce) (w 0xfc2af80f904ae 0x157c2738b548b9b 0x173465988f29397 0x29440e783a894a3)) (q (w 0x178c1b085cd11e6 0x44414e45cd84ae 0x24442c68a731fb2 0x2946076855f1286) (w 0x17024e5c58d1395 0x294252bc1b1097e 0x20ba528c0ed1396 0xee409681bd032a))) (q (q (w 0x18c448a894b1106 0xd840888a730aaa 0x1734528858d01da 0x5a412b85e30e5a) (w 0xa720cac03f04a6 0x22a465f429d837a 0x220e4148b7f10c2 0x252c0ca829d1229)) (q (w 0x178c39685cd14a2 0x5a4129803f04ae 0x65607f88b0807f 0x23c41aa908513d9) (w 0x5a450b89970e8a 0x95e17383e484a7 0x396c50e8d810f21 0x1614088819d209a)))) (q (q (q (w 0x420c2029080833b 0x237c64381151ece 0x158c37389b90bbe 0x39642c2862f0ab6) (w 0x244c0df8bbd0aaa 0x5a41c280ed09ce 0x944124833c853b 0x196c32e8e032016)) (q (w 0xa744fc840d20fe 0x16642cf88a1033a 0x251c31784dd1cb2 0x244c5de8555037e) (w 0x6760b4838501da 0x1d6443c81fb0839 0x227444c87d12106 0x139c3228c932112))) (q (q (w 0x158c37380ed070a 0x3f6a124cbbd0ab6 0xc6c6df8891146a 0x1714312832b0c86) (w 0x4134010824913f2 0x3b41c289b90222 0x156c2b189130dce 0x922128c169177a)) (q (w 0x324c33d87d10bba 0x1b9c07683850c8a 0x9265de855b0ac6 0x40e414ec3bf0689) (w 0x31943a143e5845a 0x3f1c1a28fbd0432 0xf94501867114aa 0xcac2ee86bf0636))))) (q (q (q (q (w 0x251c4dc85c50662 0x5a45de80ed070a 0x27e450984e71226 0x8646f98c54883b) (w 0xcac35f8345144e 0x19c452a86970662 0x44c08a83e51406 0xe144a389b9083a)) (q (w 0x158c48986e701da 0x284c0b48bbd0ab6 0x284c128824913f2 0x27b40b489b9033a) (w 0x265c1298a17007e 0x5a44cb82531e7a 0x2e8c489419d942e 0xf0c11b8aa5128e))) (q (q (w 0x16e2128c3070493 0x245a129c4f91522 0x27b40ed85a9032a 0x23c41e18237154a) (w 0x24cc0888a7e832b 0xc1446681cf097e 0x16344e5824901c2 0x23c41e18237154a)) (q (w 0xfc1288a13032a 0x1ac20cac19d142e 0x3aec37c85b90cde 0x226c124c6e70b1a) (w 0x291c54788411616 0x139c07684f9102e 0x374a128c9ed0abe 0x1ad220ec91303ae)))) (q (q (q (w 0x107412845a989a6 0x67401f8307142e 0x41f2128c169032a 0x67401f8947069e) (w 0x6744e589ec833b 0x65407682511426 0x3b320caca1702d2 0x396c1d683af05ba)) (q (w 0xf320ceca851882 0xd5c82d42519512 0x41ea20ec195007e 0x15e474945cd86ca) (w 0x178e20c8dce8bbb 0x3822312c5351599 0x49c404465d8a6a 0x29c233dc15b1e26))) (q (q (w 0xfc0b48a8d0e8a 0x236a34bc19506ae 0x6541ab86971d62 0x3e445214697807e) (w 0x848418f5d13fe 0x355c088902b1e0e 0x2ef4483831b0ab6 0x139c3738c831c66)) (q (w 0x3cf44d1838501da 0x1ac60ca85db02d2 0x241c81582052015 0x3a0c49883571662) (w 0x8b454a833f0886 0x18c454686b113ca 0x3cf40ca8357007e 0x5a479e89e302d2)))))))) (q (q (q (q (q (q (q (w 0x16e2358c1950d8e 0x163475d8bd10eea 0x1d162af84e70dce 0x1b9c3a28b1f1329) (w 0x291c363898d0c62 0x226c5478841102e 0x262c2af84f91616 0x1a5c07686b109ce)) (q (w 0x10740ca803f02d2 0x1ac61b28eb08d2f 0x23ca3a2c58d14e5 0x1a5c0ca803f0d62) (w 0x139c2c683c08f23 0xf060d9816901da 0x1e444de841d13de 0x65434b86311332))) (q (q (w 0x2bd41de8914883b 0xcfc2218e8304be 0x1074502822d152a 0x18c401f83571d12) (w 0x27ea20ec1950d2e 0x1a5c20e87918d8e 0x29c4546441d832a 0x65420e8361007e)) (q (w 0x92618382488d2f 0x19bc2f0c55f0bc1 0x1ac44748ded11bf 0x19c42f049178c62) (w 0x2ecc2238b388bc3 0x177c18388df0d66 0xd8434b8a8d0c62 0x111e0ca803f083a)))) (q (q (q (w 0x1ac422385e111dd 0x65401f8697122e 0x7a40f58258888f 0x2a54221825e8bc3) (w 0x3e148234697845a 0xfc82d83611262 0x237e0ca841d06c2 0x291c20e803f0491)) (q (w 0x226c5478841102e 0x237c2af84f91616 0x5a4273844701da 0x27fe1e18a50922f) (w 0x111c46f8195083a 0x239a223c91702d2 0x65401f86c70d62 0x416c4f148df888e))) (q (q (w 0x10741b0803f0d8e 0x27fa223c447032a 0x210440b8a470492 0x13e4585889b151e) (w 0x111c27380ed0abe 0x107401f816911be 0x6f448a4249832a 0xd844a59047088f)) (q (w 0xfe0ca841d007e 0x106c77c41958492 0x3b544dd42498842 0x6e44998ecb01ea) (w 0x315c751441d8246 0x3b2c07a89bb15d2 0x244a46fc41d1266 0xf0c39d862f083a))))) (q (q (q (q (w 0x93c20e4917a10a 0x3b0c5828cd107ce 0x251c09181c30772 0x65448b89971226) (w 0x245e25f869e849f 0xcb47c3802d09f5 0xf3a4ffcaf7151e 0x23c250ec1b505ce)) (q (w 0x2bc065424f849e 0x13ec67e84f8944f 0x100c80c4a51951e 0x23c41aa824e94ab) (w 0x29fe80688a0849f 0x3722542c6930e75 0xe0c1e387b71dde 0x16344f64a9189ce))) (q (q (w 0x1d02566c9970e52 0x1d43b0878b20ae 0x20841be87591c3a 0x3db259cc4fb1c2a) (w 0x6bc59c8403080a 0x29443bf81470292 0x3f047b34b3981da 0x29545aac6bf0d76)) (q (w 0x191c8214bd58636 0x1d343a1845b0f62 0xe0c1be87591c3a 0x295427d8e151042) (w 0x2ce443a811314ab 0x8dc2738bd514a2 0x5a407681950de2 0x20947f381489673)))) (q (q (q (w 0x2944613c1150efe 0x26e437884e71672 0x5a41278acd01da 0x16442c987251426) (w 0x1d82620c19513da 0x9403a82010f2e 0x1e5e0a38149035e 0x13ec27c80010fe5)) (q (w 0x1e5c3bf8a8f13fe 0x139c1958be70706 0x6923cbc0ed0b8a 0xeac664904d20ea) (w 0x28f4346840d0826 0x137c50182ef089a 0x19c20c88cd1d3a 0x51c0a4850b035e))) (q (q (w 0x205c3c38a33148e 0x18a40df8a131042 0x1fce6fd84f88d1b 0x1aec3468a3d89f6) (w 0x1bc411b84e70f2e 0x2b342c280ed1372 0x164c3928169049e 0x6544f689130b22)) (q (w 0x2fa2346cc4113f2 0xbbc5db866705f6 0x8dc46685ab09be 0x3d62177c1bf128e) (w 0xb9c0a683cf00da 0x2f9c0f682ef035e 0x20841bd83830eb2 0x3b44dc84fb1c2a)))))) (q (q (q (q (q (w 0xcac3cd8be685df 0x2c2c3f9466781da 0x1dfc17786670f9e 0x8dc27389ff0fc6) (w 0x161407689b90de2 0x1c945098169159a 0x27b448985910b26 0x44462089f9032a)) (q (w 0xbbe127868d0226 0x21743cbca8f1479 0xf9450186710bf2 0x44428282ef0d7e) (w 0x26e437884e70d1a 0x284c0b4824f01da 0x244c2c885930e4a 0x31044fc819513da))) (q (q (w 0xbbc3cb8c2685df 0x1bc427385930b22 0x93c0ca80ed1372 0x10147bd42ef82d2) (w 0x1a3627384fb09f2 0xbba3cdc2d30d41 0x20047af42ef8b1a 0x1fce6fd85670cee)) (q (w 0x1ff419884c11a11 0x1c6478483c70792 0x100c3f984590dda 0x21e44548f9509f6) (w 0x2dfc0d78759151e 0x396c41688251052 0x1bc42738a2114e6 0x1ff60b480ed032a)))) (q (q (q (w 0x2f54528887514a9 0x10145f28f6493ff 0x3b427384fb09f2 0x3bac1e2869e94a3) (w 0x291c43c832b1422 0x205c40e87591466 0x19dc22a8a511042 0x1ff4089811513fe)) (q (w 0x5a40ca86f101da 0xb4c15a4a1189ce 0x1ed4784849d0446 0x1e747ca850716ca) (w 0x1d043a4875916c2 0x1c5420288ab114a 0x284435d831916aa 0x139c4ff84550cee))) (q (q (w 0x3b40ca86f1046e 0x1ff408a811302d2 0x179478487c48447 0x10143a484f91f2a) (w 0x109428342b589f6 0x1ffc15a87c71466 0x13ec27c840517ca 0x45408980ed09ce)) (q (w 0x3d6438c42b58dda 0x1d645238f951c3a 0x3b415a8821102e 0xad637681150226) (w 0x2afc59381af0981 0x1ed478482d30cf2 0x7ec3248952884b 0x1d2440a84251f2a))))) (q (q (q (q (w 0xc645aa840517ca 0x116422b82b50d7e 0x1ff408981150446 0x88e0b480ed09ce) (w 0x1fcc33b83831e55 0x22a427d84791bf6 0x17144128b7f151e 0x3b42738a2114e6)) (q (w 0x2bc41928f20856b 0x141c20c8e9d1406 0x205c5198b17148e 0xcac27d838306fa) (w 0x3b411b84e70cce 0x284c11189f902d2 0x27b439489970e4a 0x44c4dc82ef032a))) (q (q (w 0x280a192c24f022a 0x106474e8dfb0836 0x2c2c28384fb09f2 0x139c3e387cf1466) (w 0x10964fc80ed1372 0x315420d87971145 0x1aec1f28a030c7e 0xad40888425064a)) (q (w 0x3b448986f109ce 0x284c11189f902d2 0x27b439489970e4a 0x26e412782ef032a) (w 0x19bc30a8a02864b 0xf963768e9718aa 0x233431485ab1ec5 0x10647c4814d035e)))) (q (q (q (w 0x141c2008113022a 0x2a3c5b084fb0a92 0x22ac45188a50f0e 0x27e4192845707ca) (w 0x1c944cb8a130446 0x8dc27389ed0e52 0x93c07689b9032a 0x16ea192c2ef02d2)) (q (w 0x1d644208e1d1ef6 0x3b43468821151e 0xb4455f43e58366 0x7b43da8e470d02) (w 0xcac5f38f0906fa 0x109631780ed1f2a 0x2a6c40d84191e85 0x1f1c3e78a330f0a))) (q (q (w 0x7f4501822d084a 0x100420287490c5e 0x1bc427384fb09f2 0x4f428185af0a7a) (w 0xf9408a811309e2 0x3b40d981951cb6 0x26e412782ef064a 0x3ee440d41fd82d2)) (q (w 0x2a3c5198841084b 0x26e41f281fd102e 0xc940d982ef1cb6 0x7f60b4824f01da) (w 0x28ac2f583210799 0x22ac45186550fd6 0xeac8058b1d0502 0xf04501822d068a))))))) (q (q (q (q (q (q (w 0x10145f2862f10d6 0x7f435f8b550806 0x396c4898111022a 0x65437884e71426) (w 0xc940d989471372 0x5a412780ed05de 0x179c3cd87b483fb 0x2f9c27d874906fa)) (q (w 0x21e47ca8e1d0656 0x21044228759151e 0xf9425b85bf1096 0x44c0d980ed09ce) (w 0x2a140fe43e5822a 0x7f619285af0786 0x1f4c34c86770f5d 0x3edc144838d0bce))) (q (q (w 0xa26076832b17ce 0xa2458e83ab1291 0x6c42db88cd060a 0x22a427d8e5b035a) (w 0x2dfc3ac8a8f10f2 0x155c41688251052 0x26e45398a210aba 0x93c19283a101da)) (q (w 0x1bc4273816905de 0x7f44cb87271426 0x3f7c1bc424f832a 0x6f41f38b05158e) (w 0x444489834f0772 0x7f44cb83a1049e 0x11420fec947032a 0x16fc0338419096a)))) (q (q (q (w 0x28cc420814d1036 0x208440b8a8f0f0e 0x4f428185af0a7a 0x1b344fc424f89e2) (w 0x7f60ca81fd0513 0x15ec0e88a710ba5 0x161447881fd032a 0x15da177c58d13da)) (q (w 0x2282192c9ed14e2 0xc9483c8dc70b32 0x27b447881c514e2 0x6541c6c913064b) (w 0x3314499445783fa 0x280c4418a12893b 0x26ec46f822f0c5e 0x127407a80ff1162))) (q (q (w 0xc7c510835515e6 0x12761e185df02d2 0x73c1d088d31225 0x265c55289470a7b) (w 0x7f40ca8237093a 0x24ca24ec2ef11e2 0x4440708af306aa 0xc7c31788de8a93)) (q (w 0x17960b483c30bbe 0x1e8432190430441 0x13e42aa8d330e1e 0x229c1cb8a8f10f2) (w 0x2bc466782c31146 0x11041d58a1900ca 0x237c574822b1106 0x26e40ca823709ce))))) (q (q (q (q (w 0x1141e181fd128e 0x1f40ad822f1406 0x3b2c49980f51376 0x284c2ef8169063e) (w 0x15241aa8af30bca 0x2a2c50c42c38222 0x155c69982490ce6 0x14f2220c4e70aba)) (q (w 0x12741618997154a 0x65411b82ef08ae 0xb0e47881fd128e 0x244c1aa86290839) (w 0xb0e47882c313f2 0x51c3a98cdf16a5 0x2ce40d782e7022a 0x175450984df119a))) (q (q (w 0x16142c985911cb2 0x7f44dc86f109ce 0x15ec0b482c301da 0xbbe4f681bf032a) (w 0x18bc450892b15f1 0x251c6c58e590b32 0x284a20ec1bf0af6 0x654177841d0446)) (q (w 0x27b416181fd1372 0x2a0c38a42239226 0x1aec5ea8677096e 0x4542738eef07ca) (w 0x3b40d9858d1cb6 0xf96805834485df 0xf942aa86611a21 0xf0427c8a03045a)))) (q (q (q (w 0xbbc509862f049e 0x139c2c68e5b0222 0x251c4dc81950de2 0x6cc0b480ed03fa) (w 0xa2448982c30446 0x40541984223832a 0xb0e57b8a8f15d6 0x251c1a781bd0725)) (q (w 0x7f411189971226 0x65436281fd832a 0xbbe1ab8b30832b 0xe4e08d81211025) (w 0x31e21e0c5390bad 0x299220ec8dd1032 0x2f742df445790ba 0x29841f5449d8d32))) (q (q (w 0x152655584f88a7b 0x2e3a2f2c53b1c75 0x155427a870f0c86 0x1f0c37682488c2b) (w 0x28846fe8825206a 0x32fa32ac5db09ce 0x2c5c52385090222 0x92431f46679466)) (q (w 0x141a3cbc6bb0636 0x2224702479b905a 0x10f23d0ce851922 0x28ac7d7443d8362) (w 0x6c475547c595ee 0x1fce27086b48fa7 0x6c43d388430fa5 0x1bbc3ee8c4a8f4f)))))) (q (q (q (q (q (w 0x2bc474b85b9043a 0x291c4208f2118aa 0x13e440b8a8f162e 0x1bbe338858d09ce) (w 0x28823eec6bf1605 0x1e7c16d47fd9e3e 0xb6a40acf75048e 0x1d641238be70632)) (q (w 0x300c0a448838f56 0x1d6442a888691a7 0x37d246fc821103a 0x221a3abc33f0eae) (w 0x1c3c3ac8a2b0c86 0x14242aa882d104a 0x221a495c4e714e6 0x28ac45484fb1cca))) (q (q (w 0x1bc0358759151e 0x1ff4416882516fe 0x252607684e70a12 0xcac1b6878902c1) (w 0x102418d80d70fde 0x1ac54784fb1f0e 0x155c416882500de 0x14243fe85c50aba)) (q (w 0x3b42c684e714e6 0x20b43ac833081af 0x7d44958a2106f6 0x32f418c8b2a86db) (w 0x237c58b88810c92 0x3e722e2c5db102e 0x220465e871d0632 0x1c762ed8b17148e)))) (q (q (q (w 0x79e19881e7110d 0x155438e87c7109e 0x2c0c20285c509f2 0x171633881f50bb6) (w 0x1bb45f38c0116c9 0x1f6c20185c50d76 0x176c58184050e92 0x171607684e703ea)) (q (w 0x14f238ec1cb0ba5 0x1a14306453d8396 0x27fe652827e8f13 0x235a508cbe10291) (w 0x1a143554a518a76 0x15c438588a11a82 0xfb465283008e17 0x169c21889ba94ab))) (q (q (w 0x53c07f815101ea 0x2a0e058827e82a3 0x2a16362835111e1 0x3112545c1c31f61) (w 0x2a1447889130772 0x1fc0a94a858d8a 0x244a555c9bb06d6 0x1fc4dd4ac78772)) (q (w 0x2bce42085b895d3 0x2c1658b8a471e41 0x2ce60e181231981 0x244a5aac1fd12c9) (w 0xf4c180837902ca 0x6f44894b65928e 0x2fa656383ed17bb 0x3392600c6c516ca))))) (q (q (q (q (w 0x16343d38913194a 0x220c236879a9807 0x1d0c41c80711ed2 0x4540898be519ca) (w 0x16142d6892b02ca 0x134420281870baa 0x13ec22e8461091a 0x20cc46f866909f2)) (q (w 0x27b42bd8e270c86 0x1bc427385031806 0x284c07689b91416 0x221a3cdc1f50bbe) (w 0x2a3c51584f919ee 0xf7c3cd483395ee 0x30045428be907a6 0x417430543d38d8a))) (q (q (w 0x1b141e9828887bf 0x2f7456383ea87a7 0xf4e36283d30f37 0x1b1441cca0b03f9) (w 0xf4e36283d312ca 0x2b72441c4c51141 0x25921e9c3a107a6 0x8c44ff48399072)) (q (w 0xf410a49ff868a 0x27fc04e82a30312 0x1c144fc89490222 0x244c46687070d9a) (w 0x282c4bf80ed0f4e 0x2b3450189471372 0xd1c11b86c513da 0x2a141f083d507c6)))) (q (q (q (w 0x1b1439487271426 0x300c1f3403d87a6 0x3b45ee89130772 0x1c9c5098a8512fe) (w 0xf56362872913da 0xf521f1c3b51949 0xf61e9803d0da2 0xf21e9c6c51071)) (q (w 0xa2201ec3d30742 0xf4e4bf80ed1256 0x2d9450985c50511 0x44c48983b907da) (w 0x26e450583d3022a 0x2a144bf879b17ba 0x3d8c46643d38d8a 0x142c03380710832))) (q (q (w 0x1dfc41284010292 0x176c0fa88331606 0x17cc273863313f2 0xf564bf80ed046e) (w 0x2dc42ea86651105 0xf542e2c57b1c4e 0x115e419845687ab 0x141422b85c513f1)) (q (w 0x2d94509867107aa 0x27b448983b907da 0x1e6c1e985850b1a 0x25fc07684e717ba) (w 0x2d543688a850d8a 0x35a1e9c6c51416 0x1d3422040d79292 0x176c0fa8b03080a))))))))) (q (q (q (q (q (q (q (q (w 0x454089828909ce 0x26e450586ef01ae 0x25fc07687271426 0x1ca44f68acd150a) (w 0x2d54362803d07a6 0xe8436886c51416 0x35e1dc8fc2807b 0x2ffa1e9cbe10661)) (q (w 0x10a43c443d58aaa 0x1b1401e89968883 0x115e80589fe807b 0x354c46e8fb90d19) (w 0x291c5858a9b16b6 0x396c3e387cf1466 0x139c0fa80ed0662 0x314a2e2c1b30b1a))) (q (q (w 0x1a0455f463385ee 0x1d246b08f090f6a 0x44c34684fb080a 0xe0c1be824f022a) (w 0x3b42e281b31cb6 0x16344dc8a0b09ce 0x59c05288a0849f 0x2d9c346c1850312)) (q (w 0x1c160458ae88ddf 0x386a3c4c16d0aa5 0xef418b479b8d0a 0x9fc0b6878906f2) (w 0x1c2c450870f0cc2 0x251c28185af15f2 0x5b66bc879b0d8a 0x9fc48985990f11)))) (q (q (q (w 0x2be438788a10cc2 0x27b436289470af6 0x1b143cd8d7902da 0xadc356416d8c32) (w 0x1c341cb86870876 0x1b144a3861902da 0x5446588ed682db 0x48c0dc84570d1a)) (q (w 0x1e6c2788913128e 0x27e44f6824f11e2 0x5b439287070e12 0xf430c86c515ba) (w 0x3b40d98da682a3 0x288472884f882db 0x1eac5198b0b009a 0x5b442c884f10ae))) (q (q (w 0x3eba127c4e70b1a 0x1d6442a8f5d10d6 0x1524410881d0636 0x2c0c201840509f2) (w 0x3b427381f50bb6 0x155c1248b5a862f 0x213c1278a330aba 0x93e07380ef09ce)) (q (w 0x28cc3d4804d022d 0x1f1c3e684050636 0xcc41b68b031c66 0x3e40fa858d09ce) (w 0x2c721bcc03d0b8a 0x209413e443b957a 0x2c0c77781150aba 0x6cc72d816d1066))))) (q (q (q (q (w 0x7d401e84e701da 0x34d4703416d8bb6 0x15243e6855710aa 0xdf416c831b065a) (w 0x2c0c20184050706 0x381a13ec5db03ea 0x152442a85551626 0xde419886bb0f9a)) (q (w 0x21746a28a1904fa 0x20cc1b687a5104a 0x176c0fa86f109ce 0xb662c6803d02da) (w 0x39440278e4d1a89 0x5e4805877286db 0x24405780c7013a 0xdb46eb81b5119a))) (q (q (w 0x1c3c2b88d411142 0x244c32181230372 0x3bc12786151c0e 0x2be40b688f105b2) (w 0x1a4c01e84e70b1a 0x7d44a389b91416 0x358461f416d8bb6 0xdf418d87491656)) (q (w 0x1d641988fab17ce 0x1c3c3218e0710b2 0x101437883170aaa 0x209402685db1606) (w 0xf441987a503ea 0x78c47842d989ce 0x282c34982d9062f 0xc5a16cc9ed1372)))) (q (q (q (w 0x27b416c831781da 0x35840c8416d82da 0x44c6368b2b0e92 0x3bbc1c1837d022a) (w 0x16340d985c51cb6 0x7d45818403080a 0x34d216cc5db09ce 0x28ac44384f90aae)) (q (w 0x9f43d28af7151e 0x1bc45ad8a19009e 0x139c0fa8b030806 0x9f601e83830bb6) (w 0x219c6a2831b17e9 0x1d643e28861065a 0x7d441688251052 0x6d403943798bb6))) (q (q (w 0x1d944f483d100e7 0x1bb46998d351a6e 0x1f8c71985491c0e 0x2bdc18d87a910aa) (w 0x13c19881170f9a 0xde45ad8a1904fa 0x2c0c20184050de2 0xb642ed84e703ea)) (q (w 0x3f1c69a4117807a 0x3eac443837d18da 0x155c3ac8a2b0662 0x2884539882d104a) (w 0x139c5818403022e 0x176c0fa803d0de2 0x1e2c0af41178b1a 0x2c6c40783ad04fb)))))) (q (q (q (q (q (w 0x1efc26186ed0a96 0x20fc45485b91b6e 0x28cc5bf81b510c2 0x28846eb88251052) (w 0x2dcc1b6840309ea 0x3b407780e7049e 0x1c944f6858d022e 0x282c349803d09ce)) (q (w 0xb662ed81f51372 0x233425a80910c65 0x375c41f81b50b72 0x6e451084f51466) (w 0xdb4478839716e6 0x1714077824f1226 0xf4273858d022e 0x251c4dc8a0b0d26))) (q (q (w 0x45e1bd85db03ea 0xa04120900b1bed 0x2f944358ee31a76 0x3962127c1f50222) (w 0x28840a38585035a 0x4f41b38913049e 0x26e434983c30de2 0x100c202803d128e)) (q (w 0x381c2ed84e71606 0x15541c6897f03ea 0x21543c28b0b09f2 0x1f343e78a330f52) (w 0x7d427383310f8e 0x5b408b89ed06f6 0x27e40a88a0305b2 0x27b418b86c512fe)))) (q (q (q (w 0x25fc16c816d022e 0x5443628a0313f2 0x1b144b241178d9a 0xeb46364117822e) (w 0x28ba0a8c7190e2a 0x402c0d4416d8832 0xb667d58894849f 0x291c2c68f971b4d)) (q (w 0xc5e27384f9102e 0x2f8c12380490ebd 0x2a4c41681b50f56 0x16340fa80f90a0e) (w 0x208c284436d85c6 0x11b4028804f1702 0x163407c82e306da 0xcc418b854886f3))) (q (q (w 0x139c27c88210eb2 0x2e0442d85fc862f 0x152e26480c6871b 0x22522e2c8750d35) (w 0x7bc02786158eb2 0xc5c5d88a731042 0x1c1e2c684e709f2 0x12dc33b8b790d3d)) (q (w 0xde62c682e306f2 0x1712385c1bf0bb1 0x1c3638788330c86 0x34f23c4cc771c0d) (w 0x3c423c5cd53113e 0x2d6c026869f0cee 0x1f3451987a910f2 0x2c1c19885b70f8e))))) (q (q (q (q (w 0x2b2a3e2c1f505c6 0x37a442a8e61075a 0xcb43e387cd1466 0x101410e86490f2e) (w 0x19c458181910f12 0x1e2c17184e70bb6 0xc5c2ab855d0b1a 0x48c0ad479783ea)) (q (w 0x6bc6b4482386b2 0x309c5ea483380e2 0x139c27c8549151e 0x353a2a4c5910b26) (w 0x2d4c6ef88751456 0x1bc42c985910a92 0x1d247f54549807a 0xcb418d8fc49073))) (q (q (w 0x334a42dc7a30f8e 0x2444435c1b906b2 0x374441448838a76 0x34cc62585090cee) (w 0x3e427381df1e9a 0x77e2ab858d01da 0x20a63d288250099 0x22943d58b610099)) (q (w 0x19e453d404d9156 0x1adc0268715113f 0x222c2f6838306fa 0x155c0ef88291456) (w 0xb8c27384f50aba 0x3e42c681f50f16 0xc643da404d81da 0x3d3410e86490caa)))) (q (q (q (w 0x10840c887890e92 0x1341bc836d0ce2 0x3bc273858d0f16 0x7d407680f901ce) (w 0x2db446e404d85c6 0x1ff20efc4e707ee 0x20921b6c11500d6 0xad428485470eb6)) (q (w 0xad618d811314e6 0xf2c7d583af1129 0x87c210882a86f3 0x21147dd8e728a8f) (w 0x3bbc6d388671896 0xf1c3b587b71522 0x163437884e7075e 0xf41be838303be))) (q (q (w 0x228c2db8bfc8cab 0x19c45788b27157e 0x34cc6d3475b85c6 0x19541e387b70cee) (w 0x77c2c684e70706 0x77e01e83af075a 0xf437884e70569 0x1a6c23b8cdc856b)) (q (w 0x1ac0a543c79cde 0x1ff618c8ada8cab 0x1d6443c8fab078d 0xf1e1718821103a) (w 0x20ae2c98591147a 0x311a118c2310539 0x48c483429da016 0x24ae1698fea91bb))))))) (q (q (q (q (q (q (w 0x3ca24f4c6731e9d 0x28cc57b8aeb1432 0x3bbc1e887e10fc6 0x27c24749ff89ce) (w 0x10342c084d5147b 0xc9c7a546658cca 0xdf444f870c864f 0x155c3e2837b0706)) (q (w 0x7d418b85550aba 0xa2401e82e309ce 0x284c4dc8a0b0be6 0xf41e185af0e76) (w 0x16dc7308ec6862f 0x1f344ff8a3310f2 0xb642ae85570f8e 0x1d6c1d781df0e0e))) (q (q (w 0x280c33887970a8e 0x1bc4273858d062e 0x284c17189b91416 0x65c06341df807a) (w 0x58c08780870682 0xe9c04e8189030e 0x15244a48111209e 0xf417184f10af6)) (q (w 0x23340e484df03ea 0xf0c47883671066 0x7d40ef89ed128e 0x259450589b905c6) (w 0xf44bf81171426 0xa840c3410f8d8a 0x2c42e38bb701b6 0x8cc20080650896)))) (q (q (q (w 0x3b5c27d807f0862 0x251c321832f11be 0x2c609181c50bbe 0x1fc0cc80c70629) (w 0x29476b81870546 0x167c2cc88a10dde 0x36e2bd81c50b8e 0x228437781730aa5)) (q (w 0xc5426884c50546 0x115c06d90070ba2 0x15ec09181c5128e 0x25fc01782150162) (w 0x48c0e285df12ca 0xf0c27387090af6 0x4f41928a6f13da 0x259401e81df021e))) (q (q (w 0xbe08b86c512fe 0xcc2058c0ff17d5 0xbc48940db8fbe 0xbe36282890d8a) (w 0xcc2087c43b1725 0x44c3e387491fd6 0x87410f89490cce 0x101417186710322)) (q (w 0x7d427385db1606 0xf0c47883670a92 0xb8c0fa8a0b1372 0x284c4b2897f007a) (w 0x3e6a16cc1170d8a 0x291c6818e971412 0xb6409e885b162e 0x87c3248647080a))))) (q (q (q (q (w 0x176c0c887891606 0x26e450584e703ea 0x25fc01e81df05c6 0xbc501867112ca) (w 0xb6608b86c51426 0xf437884e71055 0x3e1c0378f44862b 0xdb433387a3102e)) (q (w 0x23c41b38315056a 0x26e450583c309ce 0x25fc01e81df05c6 0xbc501867112ca) (w 0xb6408b86c51426 0x3a5c20d83c6856b 0x205c5198a470a0e 0x30cc74b43178ce2))) (q (q (w 0x200443385670cae 0xc961d78f090ed6 0x19c3b5821d0489 0x106432b844b10ce) (w 0x2d8443c85070d36 0x229445384b50f56 0xc945788b271156 0x13ec27c840108f2)) (q (w 0xe0c1be8315062e 0xf417186f109ce 0x40dc28343258ce2 0xde2197ca33148e) (w 0x11e419787e10f8e 0x151c18b84fb09f2 0xb8c37884e7062a 0x29bc1928671007a)))) (q (q (q (w 0xbc50182d9056a 0x25944dc8a0b03be 0x45c3628a1312fe 0xbc0268288805f) (w 0x25fc08b8a1312ca 0x2882026c6c5007a 0x91c3d18a33201e 0x139c091815500ce)) (q (w 0x23c448980ed01c2 0x48c53f41df81da 0x174448984d1098a 0x3844a381df0b0a) (w 0x7d407688f103a2 0x284c4b2828905c6 0x15ec538803d022e 0xbc076804d13da))) (q (q (w 0xcaa017c6c512fe 0x1f8c5238af7163a 0x390a026c3cb0fc2 0x188c83f41178206) (w 0xad630c844083bf 0x78a16cc3551d45 0xd941d441e38e4a 0xc5e395865c862b)) (q (w 0x26ca192c6190f35 0xa1c6a8432f87f2 0xde607c875e86db 0x3e221d4c3f708d9) (w 0x75c81e43c787ee 0x11061a790468877 0x2daa22bc0ed1e99 0xfdc788446d87ea)))))) (q (q (q (q (q (w 0xd6e1ad838a8a8f 0x34e21c5c6210d2d 0xfdc12445498c6e 0x154e31c89e88493) (w 0x30222b3c4ed1ddd 0xfd47be46579aa6 0x1a5e66c8b528cbb 0x3a92011c023064d)) (q (w 0x12c1e34327865e 0x1bbe07a9032878f 0x19721adc1bd06b5 0x7146e3465d99b2) (w 0x131c34486b28e0f 0x1c264bc81688d13 0x55a386c1b91221 0x2c3c0918e851ffe))) (q (q (w 0x100471b4725920e 0x19c2008e7e8eb7 0x1e5e12485fc8ebf 0xba3cdc59918e5) (w 0x1b14505803d0446 0x19c41d4402f8da2 0x3c241e7403d8cee 0x402c65a8bb68447)) (q (w 0x1b460f9832c8753 0x2fb2087c10f0799 0x152a3e2c071035e 0x6fc2ea454b815e) (w 0x20ae26685d49003 0x3eb242dc679157d 0xb4c3db49498842 0x131472e49b385be)))) (q (q (q (w 0x2d6c20c860a93d3 0x48483849ff9466 0x29ee0fa8c0a94df 0x7d457b8a2b03cd) (w 0x2906520814683cf 0xc6c0898d670659 0x195e6af865694ff 0x216e784885b0f69)) (q (w 0x290627781131481 0x216e1be838310b5 0x3e5419881ff111d 0x216e495885a911f) (w 0xf32542caf71d89 0x2a142e24a919e12 0x1e7402482248b8b 0xdf41c182ad0eda))) (q (q (w 0x8960178ad68093 0x1aca3ced0670b7d 0x29f42df4ac78d0e 0x14bc26f8f6a94fb) (w 0x3c246b083ce9597 0xf3449583ce959b 0x2934827492b9e12 0x64c76880c695d3)) (q (w 0x2bc0d4419382ce 0x32a58dc59f15f3 0x2c9e05781a90946 0x9fa39fc73f0a0d) (w 0x8c41cb4b538572 0x2d5655e83d08463 0x18325b2c2df1e11 0x1c541d5866f172e))))) (q (q (q (q (w 0x16344ff86b9144a 0x2a52306ca471466 0x81474149ff87fe 0x4b44ff83372016) (w 0x6fc0c94a258266 0x3fac44741938136 0xf345b283d096d7 0x35e06b8c4e96cb)) (q (w 0x3faa2f6c0270bd9 0x24ae4958b6504c6 0x183a5b6c3190655 0x143455784190cde) (w 0x114a307ca33148e 0x3f44374b7989be 0x8a607e8228972f 0xe0c198828307a1))) (q (q (w 0x2f76028850c97ab 0x2f861fb83f90a0d 0x3d1a5f4c02f0ef1 0x1d047d24beb9e12) (w 0x195608a865497db 0x35822bfc57f16e1 0x2dc61e883cd075a 0x20e25fec16b0039)) (q (w 0xd40634839855a 0x13b428440358076 0x2fd43b880f28077 0xb9c45940f381f2) (w 0x474598477185c6 0x2ac0634bf586aa 0x30061af902697ff 0x79644581e50661)))) (q (q (q (w 0x243a341c7b70d05 0x290c19547df8fbe 0x1dfc3be8af71466 0x15440d44a43828e) (w 0x15460568b270342 0x532593c6c116b5 0x14c454643d387a6 0x300e2008b8e96b7)) (q (w 0x6a2604c0711c71 0xb2c1e7405d80ba 0xbdc13f4c0b875e 0x2ce61a88b3885ef) (w 0x199e62a86b90ccd 0x6ec6858cb7100d 0x30ce0378be4984f 0x299261fc06f1821))) (q (q (w 0x29f2620c6730836 0x16e253eca471466 0x151a571c5bb15c6 0x31162838509009e) (w 0x313e26a84c91fc5 0x1d32629c6711d2d 0x289a62bc0e901c6 0xc847034a278992)) (q (w 0x199e523866698cb 0x7fe60881ff0bd9 0x4a2f6c6b718a9 0x1d22263c4c709a6) (w 0x10842864c7381d2 0x13bc73e4c77822a 0x2ea60ea8ba889df 0x314608a842118a1)))))))) (q (q (q (q (q (w 0x265a63cc2e51ef1 0x2ae2643c71f0e4e 0x30c41f4488b9116 0x10b4310860a87d3) (w 0x32d629685169573 0x36fa660c55f13cd 0x7d469e88551132 0x200a662c63d0c6e)) (q (w 0x21ec0ad80f51c4a 0x36fc4c881d1106a 0x149c095863d0c6e 0xeac2c2871a99a3) (w 0x129a66fc33d0a2a 0x334466044a786b2 0x281a660c63d163e 0x36fc4c88cc10e5a))) (q (q (w 0x1b244f989791392 0x228c51a86c70d96 0x18e431e86370e36 0x283c25383ab06b2) (w 0x161428a44a78d8a 0x129e296812b094e 0x129c37286310c05 0x129e505852d06b2)) (q (w 0x27f2301c1371219 0x180c2894cc18bf2 0x18e42168cc08c07 0x224458b84190c76) (w 0x18f431b86f90c77 0x33460eb8e0e9983 0x33de365838512f1 0x264467b863b1a3d)))) (q (q (q (w 0x1494660855519a2 0x282c2928603141e 0x1b14505463b93b2 0x1674486463b8c76) (w 0x224231dc9d90c76 0x4dc1a04cc19f26 0x18f438b83ab121a 0x1b2c5054cd18c72)) (q (w 0x33b61a98cec99ef 0x33b25afcb5f09f1 0x24344c88cfd826e 0x229c6684d098366) (w 0x27cc31c8a6510c2 0x10b44fe84190d8e 0x299458c8d3c99a3 0x31ba58cc63903ea))) (q (q (w 0x1b1c4f94c6f85c6 0x33441ab895f1632 0x27f621689fd0832 0x180a58cc6c91391) (w 0x3b40a346038b0a 0x145c0888b1919a3 0x34246a988ab0f0e 0x282c29489fd0c06)) (q (w 0x18ec4f38cf712f2 0x129e4ec84a711d6 0x3702301c61d0c0d 0xc1c1f4463b86a6) (w 0x1a4477243e9844e 0x27f6136845d09a6 0x25da58ccc4b0b79 0x190c6df46118c22))))) (q (q (q (q (w 0x1d0c7de80f299ef 0x1cac50a40f381f2 0x4ac1a24d0993de 0xddc181827e9a23) (w 0x2c6c05781a31d4e 0xdde0ec84cb0c66 0x347e04a81b91045 0x9061208f3b0651)) (q (w 0xa8414d816f0085 0x19a421b843f07fe 0x1c3c36685111b5a 0x3922021c0dd02e2) (w 0x10c28a416f8ad6 0x1b144a389df1cbe 0x173c2e9846109ba 0x240a021c02f0ad6))) (q (q (w 0x10c0b781718d9e 0x1b0418d82c28087 0x10de0e48e9e82df 0x1c3a2b5c1af115d) (w 0x10a1cfc661073e 0x10e2cb87290a46 0x19864b7802f12e1 0x19a6362822513bd)) (q (w 0x109c28840438086 0x34d65158d4c8d9b 0x1b324a9c9531df9 0x244a366c59b0a46) (w 0xdc0534d378b3a 0x371201bc187030a 0x23da69cc5230b36 0x4c6ba85110b3a)))) (q (q (w 0x34e42378019003a 0x10c39481d70aee 0x387a021c6690a46 0x1c6a2bbcd7b005e) (w 0x13fa334c58f0cee 0x1e1c075814d004e 0x1ca64208a8f1096 0x34ee09c813107f9)) (q (w 0x34f61c3837f1d99 0x353e27083030199 0x352266cccd9140d 0x36f40a3814d008e) (w 0x228c11c88a49a93 0x176c6d58671186a 0x2398c8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,3173137230899041058820),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,402911936794586907784554544737503779397650),(20,1135008823070654488),(23,16979255381),(26,7674732831760427630725),(27,66498447197157976790220944),(29,1540282755714834454),(30,4169464099250867585028),(31,9297920189663474802773),(32,108312969494662),(33,16980385985),(36,262474118335261281219997130761),(38,28412155116929533650272276),(41,84929621543246900267909127),(46,67102725648525156399890567),(47,7969822193993922060423),(49,131404995559591),(57,653661659592031801468912713732),(65,65288783476248604302254213),(88,8117414157133347430533),(90,113260906021007),(105,155035032051733),(106,12544200348019135275027),(107,963876435478732952),(109,19647332235247981995261972),(120,2619671858843062804484),(121,2535563671855190409825249164050436),(124,548888),(135,28412155116929533650141204),(139,84122639843412),(143,65289927187903518518485139),(161,1121523314164293729),(168,7748182557097831983063236356874284),(180,761166616981053492),(181,122060556427411),(182,60147527905544420282515464),(183,8458012418422712550114701357514758),(184,16979837012),(197,7047381403118297317523),(198,477901681466873220910678270105),(200,33249260523574189116170278),(201,68007944116079295816859781),(202,92915846799445),(205,7748497031952146771630088902131764),(206,1182057927910400594859019443361271211098275857),(239,132506520756388),(240,127008022667411),(241,139104395993241),(242,69292256807205571728195901653097193508),(243,1032519373351505834276999733268),(254,1116985623434682453),(255,881497936505247464562423439365),(256,10773348923201055662084),(263,8707908163811694452869),(264,810742502202318980),(265,564557484216872358152156381316),(266,1026919682362613892),(267,1026919682631049348),(269,8412530502476195242009),(272,1324083581899038726),(273,122113314174702018609119264),(274,2072663),(276,8117526762517664358547),(279,8523422683936004055175),(280,9335092936725677465750),(282,1035923583082487942),(284,4612194981816908365865),(288,3434717672510510550702773716087641512719187972),(292,262474421489161483201370275844),(293,999917878961758361),(294,97020466425127798177136672),(295,67101729398244386517729422),(296,19647332235236435579535368),(297,29319919527918515348176916),(299,279794096136818097629750763528),(301,1117016417277452494),(309,1806001728584532012),(313,13245325257006199382081),(316,2535576054278599099717986134999084),(318,216057927393298),(319,102266259734690),(324,16980574308),(327,130870204740245898366582796),(331,12416524340),(332,125355601207437),(334,1121490876088180889),(341,886461785994385625646570528800),(346,132506654990502),(351,8191183127276483240086),(353,69288037731723697135210547218877661190),(355,8781442908838572581009),(364,1044928033289609351),(365,14610330271413866733609),(373,277330607695589446404865884176),(375,136904701190294),(379,8892168410377017901201),(384,1085473625552068770),(394,1121489226686472342),(395,1121528813467713696),(398,19949416080169151068422148),(402,16175128783),(403,462804790350093481308189430282135533568004),(407,32039670540121858879045636),(410,1116980129165262980),(413,13614260143428863828028),(420,1085468676608802961),(429,7121258456904046469268),(437,1116980129031184516),(438,37480832969660160073408558),(439,4612100385331395133472),(440,32038858743756181790359570),(443,40047557464889357628407711282840608904),(444,885524789128048197636),(453,1040450823283671209),(454,255046177085610725577148669990),(456,9445602261633315627153),(457,7084265880767993774144),(458,103915996954786),(459,139100905914530),(463,9445872508950931841197),(468,67101729398244386517729425),(480,77380439947316950446899353),(483,3689691127350883926025),(489,18135842811238431282331656),(490,1265632997030903828),(495,1080991469421314214),(497,106115490078879),(498,774710406245769366),(500,633898145016045479703627489442),(505,80273342496835),(509,218259904036963),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(517,990910679573176468),(523,1026937276964839556),(526,508963388446498869),(529,1468220762757849094),(530,871613154393576500822507380768),(538,1035945575865442438),(539,9445746397716004724881),(541,1085491218207932578),(542,10330613552982870114321),(544,1153027618821652640),(547,138551418429564),(555,382835106928304134),(557,15053020595190753755202),(559,923326993851793540),(561,1153058409308422337),(562,932334193106534532),(564,115154353777909426801123369),(565,986377388634980484),(566,32040223973969267557703684),(567,119860593524899),(575,70126110225840185325715588),(577,9445818464106941358256),(586,1657386791655301168),(590,34156213174251582665654304),(595,876630),(597,2535563671855448907461402672087084),(611,132505782591621),(631,1540282755445891091),(653,1013431976379195542),(655,1121518367436087446),(656,8560262142083107987609),(670,633893309312758013987875209375),(674,1711436585125814331),(675,32040297760945562395926534),(676,309519165997544756919495245870),(677,7637672709877039988872),(680,37222724788103240020365959704943403144),(681,279808000370424893023302664236),(690,262472305979671137239970709570),(691,3579078225700204052500),(693,711647910324084761),(699,9335034403677772824780),(703,1139532766214004895),(723,70126110225840184721842312),(724,9445818463007429730480),(725,136348636086288),(737,277331515939669825596911108140),(738,279807698323486957053413761044),(742,1121528813467279513),(750,8302030248547540205592),(752,1044936280432255139),(753,1540353681462583378),(754,1121502420356219028),(758,1720437186975522910),(759,13134644792563807584292),(763,89464606292576719482421256),(767,886432171481282684980134993958),(769,136905171460294),(770,57430433512784046031290513),(774,15238055567002373464151),(775,15238051027663786270742),(776,7748497031952146771624041587916852),(778,71946615370702779726509972858693910534),(786,9445854494552758124704),(793,72845455265533977341075592),(794,1860091657854001255),(797,1121528813937426625),(799,36876406926329292692013126),(800,7969952812678377578646),(809,13429734148748914294828),(810,10330568516987066195975),(811,63477776509001441591300705135129624608),(814,1010270297401675909507230244912),(816,1139528367697461300),(818,139103590523025),(819,15237839329344845758551),(820,1720437186572705854),(821,1135039063399170220),(822,1135037413527748780),(829,564565946697515074516696465508),(833,277332120402588641210264829996),(836,9445818460806728515759),(837,131957436235982),(838,614084758006532751171349897364),(839,131957436039342),(840,131407076245678),(843,911161349783844494285801537584),(851,131951664226416),(852,6789163014883583901829),(856,140754199847065),(865,1927607717301207090),(870,15101255887),(872,11363433067675876753413),(881,1531332181376016466),(885,1711436585125773371),(887,8191345248616664211603),(890,107599010185718710017753149),(895,1711436585126035516),(896,309521885785527021148983107625),(897,14020088505352482988085),(898,136349710696585),(899,9445746394416597426329),(900,810740847498403892),(901,9445746396616225063071),(902,131952201113712),(910,77379554490089514531823775),(914,1008925076136075360),(916,13023815693936053395461),(923,1134994527406293116),(926,1265559329550417942),(927,4501501001627026997318),(928,1769950938648330244),(929,1787965337157812228),(930,3579082729299831341076),(931,124824616366432827151122451),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(935,208919893876828),(936,15385147558008749203476),(937,27808430166941764950343700),(938,116561185874004),(939,77379738826909367880057000),(940,3547445),(941,12544781373947744239636),(942,1711436584052031539),(943,8892375602351108038665),(945,3318025),(946,3350793),(948,3350799),(949,1751958533056086060),(950,1769972931565568044),(951,124825649438156246720233486),(952,756683909819277361),(953,7010478905023045746830),(954,9445818460800285515857),(955,14497276039),(956,16980574292),(957,3350807),(960,3449113),(962,3514649),(963,3547417),(964,34156213174254881670037540),(965,58830650851364),(967,3318043),(968,138555176222820),(970,3350817),(971,59485103001838242485684987619474292740),(972,3252517),(973,1117016417612955807),(974,34156213124710336557350944),(975,3252519),(976,7969858232136789860416),(979,34155733495824480477544465),(980,3481897),(981,3547433),(982,1032561983153050853043941572626),(983,14352044320389790793794),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,14794766178158820032578),(989,14942340130748496445506),(990,124826092304153396034289690),(991,277330608654923736974124138512),(993,1878068121400131634),(994,19647332181198187853430801),(996,1873533183275270176),(997,1531274456545517588),(1000,14056905428455328612372),(1001,10330613552982870097937),(1002,3350845),(1006,30528513261094473547677716),(1007,250083535267882063511752671273),(1013,3547457),(1014,3187015),(1016,3252549),(1017,9445818463007429492881),(1018,3318085),(1019,3252551),(1021,3318087),(1022,2150158270771006118239079124811820),(1024,9445746397716005126303),(1025,80273342496875),(1026,14610298737421724516418),(1027,756685010740740136),(1028,1026900988382969956),(1029,954843394345042004),(1033,864771401797632064),(1034,6003873049170070558240544252821510),(1036,2941269),(1037,1540284404713824326),(1039,4501428928088392564768),(1041,9187451414198470516872),(1043,37782695435645196773670965),(1044,15348082927576656674823),(1045,77379554490089513927573649),(1047,1134987379439861884),(1048,1080944183911415920),(1049,19646815640836177815306257),(1050,7969862722541807911060),(1051,963850593599782998),(1052,17613609744135224265723279428187897860),(1053,12950091770787864870978),(1054,1035908187637710950),(1057,2892057),(1059,3121493),(1060,684627416702812184),(1062,1008886589873487968),(1064,10331032466363766743060),(1065,3449189),(1066,3481957),(1069,1000289707808124493122297569312),(1071,3449191),(1072,3481959),(1076,33853944789819434383802372),(1077,1121515065142616212),(1078,2271904730338006202848682145497134),(1079,810728206269186100),(1080,136354543149262),(1083,34156213174254881468710950),(1084,3481969),(1085,7969822190145161576581),(1088,1860053722890649650),(1089,1121528258879455344),(1090,37783101318059662709923844),(1091,107605761626495690282967060),(1092,864775251229179968),(1093,250084442072927238925756735520),(1094,1085494518890045575),(1095,51177428023221085793878941840464576518),(1097,1715933587817988144),(1098,51177427936563469212387987541813526534),(1103,279808000481105357465559973932),(1104,136354073264332),(1112,136349710737540),(1117,4612194980714644938793),(1124,29319919527907518755242016),(1129,14508622630532926236950536),(1134,123155571204192),(1135,12581165902558564524052),(1142,4612194981816908169281),(1146,9445818456959310536864),(1147,86871217586308),(1152,84122774044758),(1159,11363649245956354228265),(1163,13577312605487772336145),(1165,4612122914324513988628),(1167,14020088508101866037301),(1170,1080990366486618164),(1171,77380144848956866029813934),(1172,810732055700734004),(1173,122113314206249757130006560),(1175,1153058409375523000),(1177,6789163015433339715732),(1179,12987016787981436035104),(1180,130857454854313),(1181,1044953866242154565),(1183,1914089222039158820),(1184,139104395829441),(1186,1013430876867518624),(1188,31133049908314295937155076),(1193,267425577478387965482737369108),(1200,37783101291024319976538160),(1206,107599010140683813456879657),(1213,1387177408666705956),(1218,77378373745326614956474513),(1225,1720442134777831503),(1230,810734804546527253),(1232,1747442840008957956),(1234,20771479608898340437291402634765606944),(1236,1117010915759415428),(1237,8301863579623441465480),(1238,564567155771016743521914978452),(1239,97926090784100854744162325),(1240,15385147566807594008612),(1241,15089945617330784911409),(1243,63472786966907651102848931733105393708),(1245,136349240836228),(1247,210014908588079),(1253,4612194978517433884692),(1261,25994340330651076257693700),(1268,8302025743848468381855),(1274,14295490707),(1278,8892375605099149762725),(1279,70126220694607953212260484),(1284,210014103412795),(1286,8302025743298779676831),(1288,1391626030229389320),(1292,12618036870511105556559),(1293,101167217877125),(1294,11806425167262682431505),(1295,210015110283326),(1296,1540282755446382614),(1297,779213455983067284),(1298,574474000741916625953220649096),(1299,7637744768021773295752),(1300,32040297639337375192899590),(1301,3416421),(1302,34156213174253781957345348),(1303,28412966809682178847457288),(1304,11363577188362718978073),(1305,3383639),(1306,3416445),(1307,37782916796576829731733536),(1308,4612172460519766794272),(1309,37783433323428041827393568),(1310,8707854109071898083473),(1311,1265563178176782358),(1312,3468379716618840866835),(1313,232759023736076107084845989908),(1314,1531274456680013844),(1315,3383679),(1316,3137917),(1317,6936791011218947203212),(1318,12349366422),(1319,123709488226454),(1320,1121515615501484056),(1321,37783433377478385121067088),(1322,633898145016045481902180925599),(1323,12987016787981905371153),(1324,228705801322558),(1325,1482876),(1326,1157562001754161216),(1327,1535760461839106067),(1328,869299742987010207),(1329,65289115531152180200521864),(1330,1612349146651205702),(1331,119309091897396),(1332,119309897203776),(1333,14563876948),(1334,14563311640),(1335,6641544022998964535348),(1336,14563409944),(1337,3468402264857574031380),(1338,136350247157824),(1339,1535779155818987590),(1340,3121473),(1341,250079908047615781915729231880),(1342,124834577819939200553312288),(1343,26296092093637178211598355),(1344,4501501003276764282912),(1345,6862963503626974257287),(1346,15385071001762416369684),(1347,3121461),(1348,1445673074249859080),(1349,9445602263833815277721),(1350,1153058408301527209),(1351,3416405),(1352,122113314174702019414425632),(1353,3579082729299630407712),(1354,127558852591785),(1355,127558852731049),(1356,127558852731046),(1357,3514721),(1358,6896247072203837819571025601413124),(1359,2629941),(1360,1878030185027371028),(1361,127008090284182),(1362,101709120864280),(1363,210015110414430),(1364,3449173),(1365,614073875976925149342383358084),(1366,1013428677843869846),(1367,14094852763866106617878),(1368,1540340480477945941),(1369,29319845709414273399390228),(1370,475424591909008455480214552640),(1371,210015110414398),(1372,127008022798502),(1373,999917878961684615),(1374,3137857),(1375,4058707070319363227680),(1376,4612194981816908087334),(1377,1445688469291827220),(1378,1153058409979486392),(1379,77380144830941916288123055),(1380,119309092462644),(1381,9445746396616023335057),(1382,1000352269719158941943463223328),(1383,210014103650355),(1384,1724940787072729168),(1385,3023207),(1386,16711122996),(1387,2072660),(1388,1080943079768596521),(1389,262470492037476332793191841836),(1390,2072628),(1391,4612122915425703436341),(1392,968383332164452484),(1393,7140240110045289805723028951760961),(1394,12349259839),(1395,118761685434503),(1396,101166613782678),(1397,15384967400829514850324),(1398,4612100396326377136148),(1399,92369782513704),(1400,1720437186975481918),(1401,1873550777609060432),(1402,105015844151461),(1403,3416373),(1404,67103020796430335752716433),(1405,1535760461839237140),(1406,25692699239112873404039188),(1407,14563876950),(1408,196828688343107),(1409,30528992889958886600376340),(1410,1860048775423967270),(1411,279804976653788186213557207060),(1412,4612194981816908349520),(1413,3514709),(1414,9297843613625530097688),(1415,10805780576),(1416,828755251108577392),(1417,1153060607593250925),(1418,8302007728899599098006),(1419,3383655),(1420,67797767473017683897890858555283095584),(1421,68009715161141307633746065),(1422,210013029646387),(1423,14020088513050473963612),(1424,1531270607113969684),(1425,9445746394416664543325),(1426,4612194985664729186352),(1427,1540284404713701427),(1428,4612194985665198800944),(1429,2150190453584585897409895756611588),(1430,131407076188334),(1431,77380144857964063808397509),(1432,127005942423702),(1433,99516473852051),(1434,4612122915425703395350),(1435,972883634532065416),(1436,1153027619224281241),(1437,116558501437524),(1438,3121509),(1439,37783433282875301464145940),(1440,118761551667348),(1441,7932820611758193541265),(1442,208915598639164),(1443,435603969843311442845647254391972895924284),(1444,1044953874766004233),(1445,1616859344019447902),(1446,4612235516961863745596),(1447,136901613223960),(1448,4612122919274463871008),(1449,860289795288826018),(1450,1724914395437727776),(1451,19647332181198188725927944),(1452,554661822473859659052858130574),(1453,1153058408100200617),(1454,96718677692073663508422681),(1455,102770058275970783923052564),(1456,3449175),(1457,1724930340168548422),(1458,122113314206249757130063904),(1459,139104865722574),(1460,1589839396126556220),(1461,67132261031769992436841700808414363654),(1462,1387141674538803220),(1463,139102919516319),(1464,122113314174702019414401056),(1465,13134545706772720951337),(1466,4501442454832206561312),(1467,15385071001765033975876),(1468,8560302678877800636552),(1469,1724931989905834064),(1470,3121495),(1471,3514711),(1472,10920927384338698674214),(1473,4612122915425703477313),(1474,29319919505397767626555414),(1475,1711436585461653596),(1476,1531278304836354068),(1477,106113677852696),(1478,29319919527907518889558048),(1479,13134568224770857803817),(1480,9445818439364708155552),(1481,19647332235247982129446932),(1482,37783433305411993916112928),(1483,7859123705255805616180),(1484,633901471333153050184327495884),(1485,1531291499445788692),(1486,37783433354935644281241632),(1487,14020088513050473668653),(1488,88521356894224),(1489,9445602261634255175839),(1490,9445602264933528436896),(1491,3910998008641085620268),(1492,1013431976714764433),(1493,72845455256526777146785932),(1494,1333157302144147492),(1495,13577366650333441073200),(1496,3579082729299831734292),(1497,633901471333153050184327233708),(1498,136903559774294),(1499,67101803230257777208451222),(1500,1711436585126060123),(1501,117658348167263),(1502,4612100396326712680473),(1503,14020088513050473570349),(1504,963862685744357416),(1505,14020088513049064480837),(1506,1950085029682266120),(1507,7748358370276404903083675552161841),(1508,990898033041555609),(1509,15975263196342934249477),(1510,869296994543485073),(1511,475423382946137693177195593753),(1512,37783433354950489835978772),(1513,8276094665860639745236720700375072),(1514,96725429056282854917668884),(1515,114861087508179586625601596),(1516,37782916774043986845630496),(1517,15385147560759206117436),(1518,12617996332613679366151),(1519,34156139337732942207516704),(1520,188022797295683),(1521,89464680070542517336350758),(1522,15089828501747556081668),(1523,11363577184513824161817),(1524,16980574295),(1525,1000352269719303060980098236441),(1526,6003845802397697481859374094794756),(1527,136901949825174),(1528,2629913),(1529,1265558230038773780),(1530,127004935659667),(1531,138551418675324),(1532,8191210140627843072147),(1533,136897519493157),(1534,999920077381402771),(1535,62870046294216368882516103),(1536,58336906516566133330575495),(1537,13134969048988199067689),(1538,1445673074249875476),(1539,1121513967375269952),(1540,15347907264650865221649),(1541,1441187618040913952),(1542,136903425556564),(1543,141303955832982),(1544,10330415389651463372805),(1545,87421241950355),(1546,119988322751631005075972102),(1547,136901614051380),(1548,7084410007500874743955),(1549,138549270880380),(1550,10805780544),(1551,1121524414547886164),(1552,8117553784115428581524),(1553,1153058409375269017),(1554,7969822189595405762708),(1555,62870636630566821218623528),(1556,8191075032088595030158),(1557,1540314091527749702),(1558,11806208974137992675345),(1559,15790975944126590918748),(1560,106115557081250),(1561,123615875086324775648419849),(1562,4612194984565821653040),(1563,4501514520122959978537),(1564,140754200363161),(1565,15053034108739421585474),(1566,1715922041267961924),(1567,10330415394599735599109),(1568,13208377720165559361615),(1569,77380144799410672119316625),(1570,6936846558568276579038940627583052),(1571,136901949644953),(1572,9334975842585475760268),(1573,123314603042287727034376258),(1574,1020100375804530819952653279273),(1575,981899629007347752),(1576,15237506057473787895815),(1577,1720437186975457367),(1578,1720442135448969310),(1579,15089733919008555704326),(1580,963857191877664901),(1581,1607853794636169276),(1582,1711436585125765173),(1583,1013430327178879174),(1584,118761685827731),(1585,13577312605488041033805),(1586,107598382906348208862437427),(1587,8486475169635755163801),(1588,13356171399),(1589,131957435981998),(1590,33551491928950896100589612),(1591,279807698323495988993156718633),(1592,77380144799408473029337248),(1593,122406174444903459155230726),(1594,7969961819876021706900),(1595,12618036868861837647879),(1596,10920981420936351916049),(1597,9445602261634255175840),(1598,1657386792527913008),(1599,115465624150921100168577086),(1600,9445746396616225038496),(1601,309521885785468468857410125844),(1602,517249969098023311461261407400700556984364),(1603,141304224686144),(1604,9445746394416664543327),(1605,633898145016036472503902929055),(1606,9445746394416664912032),(1607,9445746396066469306528),(1608,972878685320454277),(1609,14020088513050473963580),(1610,9445854494553160745144),(1611,9187564043226247266488),(1612,1153027619828392096),(1613,477902286077402023408285507729),(1614,12348547095),(1615,127006345199791),(1616,8117504253864033755205),(1617,18777495616067495222851165422361100332),(1618,104466222637215),(1619,846777897163235461),(1620,1080990368634101844),(1621,37783433377477284535599152),(1622,4612194984565083340848),(1623,9445602261633180622909),(1624,127005942268039),(1625,138548733993084),(1626,1121514518004048022),(1627,7674638256169192398983),(1628,16040525999),(1629,8302007723402040770693),(1630,1612349146651205670),(1631,115465624470698664615796830),(1632,25569353822),(1633,72846082459336082153635976),(1634,4612167959117216260137),(1635,8855121781692070961176),(1636,8781650092015765151889),(1637,8855391997672062066729),(1638,11806425149670160670752),(1639,4169428086951623770150),(1640,10330559516384881221654),(1641,7969822190145564254356),(1642,136905372737720),(1643,846816276540187612969203023894),(1644,202326246514736),(1645,136903627292807),(1646,307042076661112988414421516332),(1647,115460385735012014806450286),(1648,968361341395042451),(1649,118209647992979),(1650,1116998822943662096),(1651,7121289988699447361695),(1652,4612235513113841639501),(1653,1585320401323024416),(1654,136902150971542),(1655,118210453504159),(1656,118210453479583),(1657,7969880750134456926341),(1658,1585320401255964704),(1659,14020592917858610585653),(1660,29319919527918514005606420),(1661,127008492937429),(1662,136903627645087),(1663,1026918033095172228),(1664,1117015317564457119),(1665,1612350795918647366),(1666,13208985767694482415717),(1667,981897982156210240),(1668,9482761497890326970464),(1669,936845490254913669),(1670,2398355975300804935697),(1671,126035018141782973071532082),(1672,118210252030105),(1673,1116972981131706408),(1674,118210386124864),(1675,999917878961758343),(1676,13134644792563942072388),(1677,71637415128356456358346950),(1678,12987070831176964505632),(1679,1121515065813754009),(1680,1711436585461653564),(1681,114857251049340192068108348),(1682,210013029539887),(1683,126035128889805808591347748),(1684,210014103388219),(1685,118761685508231),(1686,7969961827575153287318),(1687,1711436584052031547),(1688,118761685827743),(1689,123314344747336099095494722),(1690,1878060425154437188),(1691,136354543165655),(1692,1153045214095073440),(1693,968382232652865668),(1694,2535563672459985595237813312790574),(1695,114859759342597481028755488),(1696,136355616866513),(1697,1711436584052072507),(1698,1612345298024325127),(1699,10330559509787811454981),(1700,56497869158021764166160151371535556628),(1701,108211847827261846859669536),(1702,1603340847884836932),(1703,8892109854234201129096),(1705,25636462686),(1706,136354408882380),(1708,12147720276),(1709,130857454854359),(1710,8892375587506359509128),(1711,14094897806459651350560),(1712,14905446628855839596585),(1713,1026940575633997924),(1714,10920927381589449711621),(1716,14508622630536774728974344),(1717,14094897793815267631136),(1718,118210252030111),(1719,972895727079120967),(1720,14610325754071686414352),(1721,72845418376549429549342860),(1722,8043748802220791185540),(1723,2271899778577775274351287710793772),(1725,981902380337037398),(1726,1950127362490720288),(1727,9150521906050125414545),(1728,7674638256168252850309),(1729,4612122919274463854624),(1730,14942340134597927993410),(1731,14610298741271156064322),(1732,12987070831177568526368),(1734,9445602263833815416977),(1735,1265564827913945120),(1736,29319919473846178935898120),(1737,126035128889805808591347780),(1738,72845455265533976401526924),(1739,1080983771162443888),(1740,1044953874564259973),(1741,1715907196182986784),(1742,118761685901471),(1743,8560262142083242008711),(1744,8892375597402098376839),(1745,1044953874766020741),(1746,70126110225840185393381574),(1747,29319919527918515347783700),(1748,936845490187804805),(1749,1720443784716410974),(1750,122060287959175),(1751,8117490733720645304465),(1752,72845455265533977341075596),(1754,1468220762757849127),(1755,1612345298024800335),(1756,11806208974138261053457),(1759,14020088513050138124341),(1761,1121528812863496376),(1763,9445746394416597434527),(1765,1035950524204638342),(1766,6198822165229935296552),(1770,77380144830940816776732848),(1771,29319919527919614859411478),(1772,118761685827737),(1773,4169450602750603173905),(1774,65288783381672462371586183),(1776,34156213124709237045723168),(1777,7969822190145161560199),(1778,8302034753247149424800),(1779,633898145016045481903791554720),(1781,756688860038086696),(1782,1121527164670107745),(1783,136900943011993),(1784,815243901531111464),(1786,1035932380249309352),(1788,12544200348022960726041),(1791,9187523510828929777860),(1792,4501514520123564343376),(1793,9445818463007429894320),(1795,1603340847884836900),(1797,633883637721715640168799756436),(1798,4612194980714980483113),(1799,75263934305763913476087968),(1800,9445746397716005191833),(1801,1116971878934913049),(1803,9445818456959444811991),(1804,120960776315013),(1807,981901280825409620),(1808,10920936384940078211079),(1809,7969714099905612644485),(1810,972895727280791687),(1812,65289115531152180200521876),(1814,30528992813381748808515604),(1815,118761685901462),(1816,7969709596305985274001),(1817,36875853429412795251048468),(1818,1121520016703086742),(1821,9187451432340009697428),(1822,11806353092076256960529),(1823,1121523865665151129),(1824,1724939137335443526),(1826,7969822190145161576583),(1829,1540278906014343187),(1831,12987016787982039588881),(1833,1585381974309847132),(1834,123709487833223),(1835,8302034753247350726816),(1837,28412966877236173258014740),(1841,1878034033519509524),(1843,8302034751047790600351),(1844,9445746397715736690893),(1845,123709958086810),(1846,72241878047170970334658756),(1847,13577312605486631624745),(1848,37782916774054983438344217),(1850,1324083581899038729),(1851,4058720597062372016160),(1852,7674768869354546274440),(1853,8892253978219376681096),(1855,8892375602351109079176),(1856,9445746396616225063105),(1857,8560329682881567031432),(1858,972878685320454279),(1859,1139547610023395497),(1860,140754200232105),(1861,4612181467719021535264),(1862,711647912471830561),(1863,711652310518341665),(1864,136904298913951),(1865,981897982155882520),(1867,210014103625815),(1869,6789122479188201341073),(1872,136899869220927),(1876,7121298999747529801873),(1877,10330361346455935025169),(1878,65289927187891973176606855),(1879,1153058409174278328),(1881,15385147574503101579341),(1882,1720497661390233703),(1883,15385134050510213890067),(1884,14093875484396838723671),(1885,1720443784515035223),(1886,12544348973408069525524),(1887,9445818456959444689056),(1888,103366625956788304536084501),(1891,61147003104704680988997221355635703874),(1892,14020088513049064382509),(1894,262472003526792244406432153644),(1895,1715907196317302832),(1897,1062184593820167800035664404501),(1899,136349710721158),(1900,8276094660117651752209828521984032),(1901,130857387729111),(1902,262463237744553761983627837444),(1903,152464114477142015958780054190553332850734),(1904,8412679160296561352741),(1906,8892402627796626940069),(1907,19948751844240868136501252),(1908,32038674249289998237229062),(1912,1720435537305329726),(1914,1008926177124515936),(1915,9187564039927108141225),(1917,122060287959187),(1918,11363649242107862130708),(1919,8560118009301034123397),(1920,99517547618454),(1921,119687567288493311217205314),(1924,1819512527936544812),(1925,1153058409308422328),(1926,1720443783642538046),(1927,9445746397715736731808),(1929,7969822190145161552008),(1930,15385147574503235821645),(1931,1720443784716410942),(1932,1860055373164896318),(1933,4612194981816908103728),(1934,8301863583471933505684),(1937,7969961814928219381896),(1938,11363649245956354154516),(1939,15089914069593136472110),(1942,534850247008244319655849689222),(1943,12349390871),(1944,990895282853200005),(1945,1612345298024652847),(1946,7084410014099555164311),(1947,7932928701997742473364),(1948,8560262142083242074257),(1949,2150190453584401461496005454520324),(1950,4612122914324849532953),(1951,17614238560735380151424580822902341649),(1952,8560257638483614703761),(1955,11806353092076257017881),(1956,1711436585126027349),(1960,7932928706946014584982),(1961,119989023840511190087385094),(1962,10330568516986596392967),(1963,98538375230493961503506473),(1966,8296352310013454361379438493581316),(1968,14094852772111974023247),(1975,123314344738325600836091970),(1976,123706333732904),(1977,14020088513049668362285),(1979,1013431426019229760),(1981,17614238568164834107961725334996574212),(1983,247614304797877565876598923268),(1984,3689691126247949647876),(1985,247614304797868534487954014212),(1986,12953329760),(1989,27039040427022260400586103174857123343236390338564),(1990,7010605009111549657230),(1991,1711473419906539573),(1994,11363649248705133256724),(1996,104465752596630),(1999,127558852591751),(2000,106115221520534),(2001,227056332455986),(2003,1657386792527716423),(2004,7121289988698641997972),(2005,11363487112520941248532),(2009,1720437186371239983),(2010,59847953106111429574983815),(2011,210013029638203),(2014,119688268305299409180672066),(2015,9445818456959444320409),(2017,12752191651),(2020,596755108134178589692453453983),(2021,8302030241950336450612),(2022,855785095411523719),(2023,13577312604387119996969),(2024,8301863582922177691793),(2025,1135026966690889852),(2026,1135030815786934396),(2027,1035947774888738918),(2030,981897982156111924),(2033,981897982156013608),(2036,114859316620739711664037924),(2037,14905446628856040955950),(2038,8264952076524132671509),(2039,1603338098971279396),(2040,8855247886883912065045),(2041,8412399899736201928725),(2042,8412526029114077519893),(2043,10805780496),(2044,9445818463006959730857),(2045,53199193144132843315757192),(2046,10330320810210796642311),(2047,1008890439170834528),(2048,8412404431376664789092),(2049,783720904035393691),(2050,15100813376),(2052,125355131347044),(2053,105014904504479),(2056,126035128804232467466305562),(2059,106115691282594),(2061,13577312601638340788271),(2062,127006345199785),(2063,1715940185089040446),(2065,123707944345664),(2068,1013411081966788743),(2069,1008893737839919200),(2070,15089819494548301324294),(2072,1720442135448633391),(2077,6789217066326187851929),(2079,14094753691269427855407),(2081,1657386792527601711),(2082,2150145887743171664255145149112326),(2084,8302007711854551572628),(2085,2150175607069896720337864199553028),(2086,136350113390724),(2087,828756900309098646),(2088,3023169),(2090,14094969864054763257903),(2092,13577312605488510509093),(2093,1153058408905506985),(2095,1294388),(2096,15033172020),(2097,12080611380),(2098,9187491959788853706900),(2100,98966315393076),(2101,131957435982015),(2103,309514329408786528776199782420),(2105,123709890871443),(2107,123707139039284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a6a8c0911169 0x24404588af0236 0x355e0ae81571bc6 0x13e40238027065d) (w 0x359e0a3814d09fe 0x1efa025c04b0bf9 0x318a3dfc2d105a6 0x48c7cc4c638976)) (q (w 0xd0c11981169af3 0x49c08b423386b2 0x14e464b41178466 0x240c0918c248467) (w 0x45e29d8359022e 0xaf411a81d100bd 0x14e42e683410686 0x3a1411a405f86b2))) (q (q (w 0xaf44818d1f0372 0x307c3728c0f0686 0x1a4c1ac813d14da 0xf2a08bc1171676) (w 0x1b144e84c25870a 0x362e7068c0c992f 0x45c4e686cb12de 0x36ce6768902822f)) (q (w 0x240c68f811712a9 0x29b464b8db3130e 0xb8c4b04117827a 0x45e59d81169a3f) (w 0x2cee0eb8c3107d5 0x30b26d9c0d90275 0x187c7414dbb835e 0x33dc2f84dbd86ae)))) (q (q (q (w 0xcc419581ed0d76 0x2244ff4cf7870a 0xd54116825d05b2 0x7ac30542d997ea) (w 0x11ba496c92d085a 0x18ac611446f8ada 0x308e18385e093ff 0xd647e18f351499)) (q (w 0x23544a3827b04ea 0x11be2bc846e84f7 0x395a2cac83b0b29 0x39c7a9483b8af2) (w 0x32062b98c809b83 0x37161b1872d13fd 0x23da6e4c12311ed 0x5c008801b0772))) (q (q (w 0x373c6e4833c9b9f 0x5c008801b06a2 0x235613d88d503d6 0x17e26e4c13711ed) (w 0x26ea6dac5fb1b6a 0x373e00b801b0022 0x9742f080930625 0x178635b893e8627)) (q (w 0x7ac0f4826f0625 0xb8c6b4431384ea 0x372406b493f8366 0x4400d8353149a) (w 0x372609e8dcf002e 0xe146e8c6cb1239 0x18c41ab83129ba7 0x248c6e989a51232))))) (q (q (q (q (w 0x20244a58813127a 0x6c3498dcf0d8e 0x204c0d980170022 0x5c008801b1b92) (w 0xc4e46a8dcf0d8a 0x248e397836120b5 0x25b442786351f85 0x1b144a58923100e)) (q (w 0xd4c372861d107a 0xc4c49885350e5e 0x374400b80110036 0x5c008801b1012) (w 0x1a4c1ef43138d8e 0x7ae30e827503d6 0x19c4373833b0d35 0xeac694433b8c8a))) (q (q (w 0xd5c7e18ee9148e 0xa9c16f80511122 0x2b0419d8a651926 0x24f413986710dce) (w 0x24641c281eb107a 0x6c18988131c1a 0x1b2c43780170022 0x5c008801b1296)) (q (w 0x7ac363893483d7 0x6bc1e841eb8d8a 0x6bc755431385ce 0x440f589ba927b) (w 0xd120f5c0170036 0xea24d2c1370772 0x14942884dc9826e 0x149c0928b149b9f)))) (q (q (q (w 0x8c6118870e8a4f 0x1be258ac55b0df9 0x14a428b4dd18c96 0x7ac1ff88f7026e) (w 0x3ac3a44dd39376 0xb043474ddf81ca 0x30526f4c60b0c0e 0xc6c18c82db00d6)) (q (w 0x7d477e8b810486 0x20143fb8db4982b 0x37de0568c309be7 0x2bd61f58af507e1) (w 0x22ec1bd8a8b11ed 0x38fc39786271012 0x38343638d629bf7 0x11ac6fd8dfd9026))) (q (q (w 0x37ee0f5845f08ca 0x22846fd83631bf9 0x7ac22f846508d6 0x37f636389ba9bf7) (w 0x31e42ec84df003d 0x237c27c87a50aaa 0x202c27380ed150a 0x228429a872f0d92)) (q (w 0x7d47068d0703ae 0x21246fe88090c8a 0x11946e98d7b1bf6 0x37ee0f5846b08be) (w 0x37ec41786cf0aed 0x11ac22f84651ba6 0x191446f4dfb83d6 0x1b1c2af880909f2)))))) (q (q (q (q (q (w 0x212427380ed105e 0x14c429d880b0aee 0x37ec77a8dd31af6 0x7ac235845f08ca) (w 0x2f442f0881c9c0b 0xb9435045e189f2 0x574048801f097e 0x3b47498363039e)) (q (w 0x341c43a85e101c2 0x19140fa8e0d1a4e 0x20bc363855f1012 0x35ec405857709ce) (w 0x11946fd8ef51ba6 0x38140f5846b08be 0x26ea683c9bb0d92 0x24c2724dfb8d92))) (q (q (w 0x7f2272c449089e 0x201c4018d630d8e 0x37ec6bd880b1a0e 0x119422f846b1ba6) (w 0x200c0fe4e0583d6 0x11ac6e9880b1af6 0x7f60f5846508be 0x3bd4424855f1ce1)) (q (w 0x19140fe85350a76 0x139c68388071c0a 0x15dc417880b1af6 0x117c2358dd31bf6) (w 0x2a220fec1eb08ca 0x3b41c28313035e 0x248c424801f1026 0x139403380950126)))) (q (q (q (w 0x7f44508631089e 0x37ec4058577105e 0xff43498d07100e 0x11942358dd307fe) (w 0x26ea0fec1eb08be 0x7f4235c86f0d96 0x139635c850a83fb 0xaaa2bbc1011355)) (q (w 0x2ffa155c5db1e66 0x29e466649ab80f6 0x10a46d24a898dfe 0x1d744874d078c3a) (w 0x30b23aecaf7146a 0x28d47f4490f836a 0x176c6a54c2d95ee 0x38c0fa8a7e9af7))) (q (q (w 0x38162b085c09ba7 0x9b4148829b124d 0xa6e1798c308523 0x324a493c5a10a29) (w 0x22641948e098d76 0x381c42c88550eb2 0x12b42894e158c8a 0x15bc00944a98952)) (q (w 0x176c7164e1b8afa 0x36406e81809c3b 0x142c24a8f569c4f 0x3ff417444958a12) (w 0x1db43a487c1022a 0xf441e682a90f6a 0x1bbe0dc86ee9c57 0x387271bc3511d59))))) (q (q (q (q (w 0x165c28a4e1d83ea 0x132c39585ce9c73 0x1bd635b86f49c7f 0x2d642a882b71f69) (w 0x15d46f245518156 0xa14141833096b3 0x37963628288850b 0x23626c1c58d1b05)) (q (w 0x390e0da81b31aa2 0x35d66ba84270025 0x37a422e84a51a0d 0x12047ee44a58c06) (w 0x23ea301c54d0946 0x1b9c38c83ab188e 0xcec6578f1a9c8f 0xeac80f86fa995f))) (q (q (w 0xb241f883ef06f6 0x32be3738645195e 0x21ea711c0ff1c45 0x41a429c8c1703a2) (w 0x39263978cae982f 0x3f72726c16912dd 0x3a144374e518af2 0x14e40e8906501ea)) (q (w 0x305c494813d169e 0x2d3e33b84aa9253 0x305e4b8859d11f5 0x419202fc23300bd) (w 0x1bb462a423381ea 0x1fe43fb87b31b0e 0x17ec10c83449caf 0x24dc6a58df29cb3)))) (q (q (q (w 0x397626d8db09be7 0x3f7272fc13711f5 0x35a2265c4cb09ae 0x174a0fbc1f701d6) (w 0x39866388ebf1f96 0x174c2ec85970995 0x132c2cb8e508997 0x132e0eb8c711cc2)) (q (w 0x10b430e86cd1bd1 0x1b1c4ba4c718d26 0x155438e88fa9ca3 0x8e42348585163e) (w 0x1b9c292872f0c8a 0x1a4c4928e5115aa 0x132a38ec94d12ee 0x32ba730c5250e5e))) (q (q (w 0x1b7c730897d03ae 0x1b1c4ba872f12ee 0x132c4be46df95aa 0x1b7c37283610e3a) (w 0x3352265c72f0a4a 0x1c244b746df86a6 0x1b8465747098d92 0x23ec2aa81cb1c1e)) (q (w 0x8e42348585163e 0x1cbc4be89250c8a 0x1c244a68ad50dce 0x1b1c4ba84cb12e2) (w 0x146a265c6df12ee 0x12642ca451b826e 0x2c7c0cd89748b2b 0x210441f8a35148e))))))) (q (q (q (q (q (q (w 0x369a0cdcad50dce 0x25da36fc55f09ce 0x1c7620c842d1a06 0x2da62af8b690b71) (w 0x6c421e84bf1b1d 0x363e61883ec887b 0x23ea730c5291519 0xd4c4bf4e65826a)) (q (w 0x32563968c949ce3 0x23ec739c1370a29 0x397c67688fa9cfb 0x33b44bf4e8392fe) (w 0x25dc0a184a49d27 0x25d41c882390db2 0x22d436386c9067e 0x44409188d9087a))) (q (q (w 0x247447d83b91d26 0x1a4c4bf8e7115aa 0x10f674189710b1a 0x25fc21e8dc312f9) (w 0x1c74252443d9ce2 0x2c7c4b88891162e 0x1b244b7855f02d2 0x1a4c37389790c3e)) (q (w 0x36d236ccad512ea 0x2c5c523871d9cae 0x224425d84b71caf 0x157c0b48b1f14a6) (w 0x1914373897912d6 0x1b244b74e838bb6 0x1a4c4928e831d27 0x25344ba86d912ee)))) (q (q (q (w 0x1b1c4bf8ad5087a 0x18b437246d992fe 0x253436c897d0e5a 0x10f64bf8e71087a) (w 0x30c41ce86871765 0x322c17a8c308db3 0x2ece5d181bd05eb 0x25fc396891d11f6)) (q (w 0x1842645c97f06a6 0x184656a86e71e2e 0x226c3088b1f12e9 0x1b9c40b8b0b148e) (w 0x3b4c454461195aa 0x139c50f861109f2 0x157c46c89710b1a 0x25e45338ac90a52))) (q (q (w 0x25f421e897f15aa 0x32945e646119916 0x4b44378d0b07ba 0x18441d583410266) (w 0xe442dc84b5037a 0x23640cd8a57116a 0x16345648a670abe 0x14a44b888fb15aa)) (q (w 0x24747388c8b12fa 0x118a0cdc43d12fe 0x132c21ec72f0a6a 0x66e4bf819b12e6) (w 0xa6e63d829b1309 0x2532231c5351e15 0x1cbc231416982d2 0x18462698dd48997))))) (q (q (q (q (w 0x14624c2c4b90b71 0x6f40d24ac9826e 0x37dc0d34c8b826e 0xac0784dd587ce) (w 0x13e427b85071442 0x210441f8a8f1466 0xae273858d0b72 0x15b424084c51fb9)) (q (w 0x14a44bf4df792e6 0x25ba738c6031cfa 0x3a0e2c68a210ade 0x6ac05e80b50689) (w 0xeac7418111034a 0x23ec5198a47143e 0x25c42c685bd107e 0x155425a81b31ce2))) (q (q (w 0x66c4b48df70c06 0x25fc56a854f08ce 0x6ae296824a817b 0x25bc0d5802b12e1) (w 0x2f446c88fb0ade 0x37dc3018555096a 0x1b242c1402b92fe 0x1bc424085af0056)) (q (w 0xae4bf8ad51bee 0x393205ec6e71e29 0x286456d41ab8d92 0x2c5c5238c7e8497) (w 0x18bc290454f8ce2 0x16842d18fdc8a43 0x180e6ba85128b7b 0x1af428884190bf1)))) (q (q (q (w 0x184c160860a98ff 0x1a2e345868f085a 0x33226f9ccf51be5 0x5843a344a98952) (w 0x28e051848e82c3 0x16f447d4747881e 0x332603b8bfe8b7b 0x174a6e4c1bb1b91)) (q (w 0xd0a6fbc5d70056 0x14745734e4d8262 0x34d443a4ae79cca 0x2b4e56986989a6b) (w 0x2e5a732c27314c9 0x16f2573cae70216 0x102c2de4b978afa 0xec25cbce7d172e))) (q (q (w 0xacc7db8adb070e 0x1f6c3738719154e 0x2b9c5cb47db8f76 0x165c2cd8fdc95cf) (w 0x2b9e28e8ae6972f 0x39c65158a3517ad 0x34d63388d350d35 0xd7e1af81c31265)) (q (w 0x130421187ed1019 0x30d4028849305ce 0x9cc2fd8e651c02 0x191437385db0ce2) (w 0x3c2423e87ba8fdb 0x1c5c37d86fd0b26 0x291c44e8e97154e 0x24ce37387c70eb2)))))) (q (q (q (q (q (w 0x2d4a53ec58d14f9 0x26aa149c3750526 0xed47c64b5389aa 0x682732c1bb179a) (w 0x3a0e0b28345016a 0x3a564f485991fa5 0x13ec27c84791f01 0x1b0435e8e2c9d2f)) (q (w 0x10c47cf4e2d89f6 0x20c60fe88309d33 0x20c24a1c1eb1285 0x4dc47c4e9d8212) (w 0x3a7607d8e9c9d3f 0x3a8e4aa802f12ad 0x3a964e7802f13bd 0x3a9e274855b2021))) (q (q (w 0xff44188619089d 0x134c2294eab87fe 0x287c1598aa69d5b 0x71429c88229d63) (w 0x2bee57d84fa9d7f 0x15a62b485731141 0x2c42761c165034d 0x308c4a141eb83d6)) (q (w 0x146e2ce851a9623 0x2c2545c3511515 0x14dc38340b1839a 0x2c6e0e48b1a8e0f) (w 0x32d2600c1c31801 0x188c3084c238256 0x32d62948aa28c23 0x322a71bc1271c6d)))) (q (q (q (w 0x18e43414c8b8772 0xea60dd83a88d07 0x20ca683c45d1a0d 0xb843e2483385c2) (w 0x29fe0718a7e8f8b 0xfa21bbc59f06ed 0x99c3df43e9869e 0x7de03781f684cf)) (q (w 0x1f6a133c2671dbd 0x3f420547bf9aa6 0x25429b84508fb7 0x23cc07689809d8b) (w 0xc1c1a782589d97 0x1cc40ed8fbe9da3 0x26760df899c83b7 0x311274ace950ba1))) (q (q (w 0x2c3c2e84d539aa6 0x200276ac5af0a6e 0x36e2400c56d0b32 0x3e8c22d4edf870e) (w 0x4540898be5063a 0x18dc31e82691b7e 0x2e62134cbe508b6 0x4c418431d965e)) (q (w 0x3b8e0b38163165f 0x310a775c3ff1bb1 0x2d842844c438e56 0x315454088a5027e) (w 0x123a776c58d0ce2 0x3ea2052c0a50cc6 0x27c5a94eef820a 0x30c404e818696a7))))) (q (q (q (q (w 0x3842779c3bb14c2 0xd6402f4e118ada 0x2e461a98b9080bf 0x144a6cac4e31b29) (w 0x11e46e84ef9826e 0x60414981a69ba3 0x1ca614cc2902c6 0x15e47e940738366)) (q (w 0x3c1e71a89149e0b 0x2452785cced1229 0x283c0ca4f11826e 0x278478fc6c913a2) (w 0x4072788c9671e22 0x289662c8a2506ae 0x259a62ccf111e0d 0x316662c89e11e3e))) (q (q (w 0x3842783c2c904b1 0x384629c8fd50b32 0xf042cc859f1e09 0x14e40e28e110bb2) (w 0x21ec41741c5922a 0xf0629c83592052 0x384646784191e71 0xf02782c3590685)) (q (w 0xb8c1e781ad0466 0x2f8c3d487e706b2 0x27ec62c8f050432 0x7146848a5d0d8e) (w 0x32cc1ac8ae50b5e 0x12146d241c595aa 0x2bc01a43c18892 0x5243af84fa806b)))) (q (q (q (w 0x20b44128787151e 0x368c27384190a16 0x44409b873713c2 0x1b2c76584dd11e6) (w 0x18ac36489d1038a 0x13e239bc535142a 0x1dfc54781bf1646 0x266426e8c59127a)) (q (w 0x139c3658ecb0c76 0x18ac39b8e3513c2 0x285436489d10a6a 0x71447985af1a12) (w 0x13e420c8a768ebf 0xc5c2aa83c10b0a 0x1d7c46781c91886 0x1cdc71a89e109ce))) (q (q (w 0x7143658ecb09ba 0x18ac36386c913a2 0xf0648a8535142a 0x141a39bc7dd15f9) (w 0x28cc43f84f90d2e 0x1e943d187ab151e 0x11240338419048e 0x139c39b840108a6)) (q (w 0x3a5234bc2e303ea 0x13e43218555147a 0x100429a8a8f150a 0x137c62c81f50e6e) (w 0x19c0a08cd68ebf 0x1d7c3d28825048e 0x1cdc20081ad122a 0x233c26f82e309ce)))))))) (q (q (q (q (q (q (q (w 0x14d41e081f51066 0x50662c81c511e6 0xf0450787e31255 0x3cec33a81908ebf) (w 0x1d7c57b8f9516d6 0x1014507831b0e92 0x187450284e70e6e 0x20cc46784df0d2e)) (q (w 0x1ac4de85af0a6a 0xf0417181411ad2 0x31640e288f303ea 0x2f9c57b875e8d2f) (w 0x1ac34b8dd30e92 0x26f417181411ad2 0x7144798737080a 0x31641e081f509ce))) (q (q (w 0xdec5fb87568283 0x7d411b8af70662 0x1d5e0888f0a8d2f 0x137c0ee8c891441) (w 0x209463c88cf0eae 0xd4c23186970f4a 0x16bc0a0899914ba 0x278429a81c511e6)) (q (w 0x50662c81f50782 0x5040eec6c913a1 0x2ab20a0cad50f22 0x14d448a83c1826e) (w 0x15d470c41418282 0x71476581dc88c7 0x35d20a0ca5b0282 0x59c73541c59076)))) (q (q (q (w 0x68c2a685828d2f 0x311c48a4583830e 0xa4410b475f8756 0xa461838ed11dfe) (w 0x1bc2028bf31821 0x1e1c4258a7c8fbb 0x212c2124a3d8efa 0x2602212c58d105a)) (q (w 0x3a5c7738bef1dfa 0xeac27d8027142e 0x22a46af8ef10d76 0x12e440b881b16fe) (w 0x16fc53e8493092e 0x1d642c684e7137a 0x3bf44b34a5d884a 0x285c5f782ef1302))) (q (q (w 0xeac35d84fb078e 0x126c5028e770e2a 0x291c40d8a190926 0x210441f8a8f1466) (w 0x139c212875914ba 0x50450b44258b1a 0x41407b882e8937 0x19546a38f8281ef)) (q (w 0x2a3c3c084fb19a2 0x297627387e30fca 0x20946a382491035 0x28f46a34a778efe) (w 0x3eac74b837d15b6 0x29dc57b8a8f0586 0x157408a8a5d1816 0x369c2b38e5b1482))))) (q (q (q (q (w 0xb0e2c684e70366 0x29765f28bcb1041 0x1aec523875f0e31 0x29de27d8afd102e) (w 0x290451e84250299 0x163472d81150222 0x20b2212c49b13de 0x116c6228be51796)) (q (w 0x159c72d855d084a 0x26f450781b31b4e 0x126c4f7858d09ce 0x11245b08ab0955b) (w 0x29dc38d8401114a 0x2fec351866f0ebe 0xd643728ded15aa 0x139c55688f30a76))) (q (q (w 0x27bc502858d142e 0x384440d4a778936 0x22943f58b611c7a 0x19bc3af871b1156) (w 0xd643728ded0d46 0x27bc2c68a170a76 0xb845ab4ab18936 0x55c4678067035a)) (q (w 0x285a5abce3102b2 0x30543c84b6b95aa 0x26f4507833f0432 0x1eac1dc8a1506a6) (w 0x285c510882d0eb2 0x259c5b5858d01da 0x1d5c24d89ef122a 0x17923abc999142e)))) (q (q (q (w 0x21ea2f2c82f01ea 0x2f2e50b83530a76 0x285c1a9853b1d09 0x285c5e585e497ef) (w 0x311a2f2ccb317ee 0x73c2f24bcb8772 0x17964cc875711e6 0x111c396894b1721)) (q (w 0x111e50b89990bca 0x15743ee84251ef5 0x396c53b8da70586 0x283c4798ecb0366) (w 0x126c4f784e7137a 0x259c2238b6b063e 0x169a161ca170c56 0x8d45ab8c6900ae))) (q (q (w 0x48c6f783430432 0x14ec363835912ce 0xb0c558875f122a 0x18ac4b3844709e2) (w 0x126c4f7858d142e 0x10960f9874c8587 0xde6011890f06f1 0x1fac3d58829048e)) (q (w 0x3bc07388591456 0x139c39b8fef01da 0x39c1bc45e583ea 0x1cc2b3437981da) (w 0x1d343a0865d0ec2 0x3fac0398b068acf 0x155c69987bb0eca 0xcb43e78b0b09f2)))))) (q (q (q (q (q (w 0x8741bc85670636 0x21d45c082471432 0x139c3f187a5104a 0x1794202840303ea) (w 0x154c0c8407385c6 0x13e418c8f3b0aae 0x19245478af71dfa 0xde60fa8a2b1c0e)) (q (w 0x2882011c0230481 0x8c3d18a3308ae 0xde407387431e06 0x2bdc5158e070c92) (w 0x100c0fa84e700e6 0x8e17185e5080a 0x8c10f84210719 0x187450280238bb6))) (q (q (w 0x285c4de8a0f13f6 0x2854171849b13de 0x189c4b384470586 0x285a039ca1716d6) (w 0x8c4fd42418d8e 0x27bc4de8a0f0482 0x26044b38a1505c6 0x126c16184470d96)) (q (w 0x14ec4114023942e 0x23cc7658aac8483 0x259c2238a170d96 0x1cc50b8c390046) (w 0xb0c22383c30e72 0x8e507803f0936 0x3d0201fc6190869 0x14ac7224073885a)))) (q (q (q (w 0x8c4f083798252 0x4f401486d713a2 0xa40958f36871b 0x278409e838d01ee) (w 0x306c36b89d10046 0x3de21584508053 0x2f9403580530ca9 0x41ba029c0eb205a)) (q (w 0xac402984f914ba 0x2b6c6b08f47055a 0x139c0d9845b0f76 0x3622029c5870b16) (w 0x2a3c42082b18b1a 0x2f4420438d8366 0xe3427b84731a3a 0x198401184e70366))) (q (q (w 0x2b3205ec96f12e2 0x1e1c69f86551bbe 0x6cc4b589790fd6 0x8c6a184e709f2) (w 0xe364b8866112de 0x6cc1c6884b0561 0x25bc4b886610046 0x19548258d888563)) (q (w 0x227444d87871536 0x13e407280eb0562 0x139c0d9896b12f2 0x25bc4b886610046) (w 0x40b40a342b1817a 0x162c2c3850508b6 0x19546c48d4300a6 0x1e1c420889b1a7e))))) (q (q (q (q (w 0x20845478b0b0fd6 0x198401180bd0562 0x6cc4b5897912de 0x30cc0a6405392e2) (w 0x19445ec40bd828e 0x3812158c2d7070e 0x162c2c3845b1896 0x2b9c4b7438d97a6)) (q (w 0xa84246866c8857 0x111e2c68eb08543 0x2a9a246c6c912fd 0x3acc5238f731d9a) (w 0x21cc1d783ad146a 0x1b9c5d78b2910ea 0x3b3c375449b89ce 0x1822282c37f075a))) (q (q (w 0x19bc4bf861d175a 0x1eac43c8977175e 0xe1c44e88990676 0x159e3738b9f03e2) (w 0x25ba2c5c7af1341 0x10c46cf448d891a 0x30dc5a7849a8863 0x1744638858512e2)) (q (w 0x418c322896b12f2 0x179629a855505c6 0xe1c4b984fb133a 0x2ddc35b86bd06fe) (w 0x12d42f48bd71b26 0x418c51a8645151e 0x18746ff45e99456 0x13c42af80528cbb)))) (q (q (q (w 0x14142f28b8680a7 0x25cc83b86e70ace 0x17a4200865d00a6 0x191446c84b505c6) (w 0x88a2f4d063146a 0x203426081af1dbe 0x156c2b187bb0f5e 0x1f8c4b589790abe)) (q (w 0x17a443a8baf092e 0x25dc4bf848d11b2 0x377a111c2e320c6 0x13e424a8497822a) (w 0x1ed42738aa90ffe 0x410c4b888970f6e 0x31c42b38505170e 0x418c322896b12f2))) (q (q (w 0x25dc4bf848d05c6 0x12546f68972892b 0x21d45d7866f0446 0x23642f487a5104a) (w 0x123430e82e320c6 0x30ba111c97712fe 0x13dc4128b0b09ca 0x100408884e71b26)) (q (w 0x114c79689710832 0x3544218807308a2 0x25cc2af84bf116a 0x12d411189290a76) (w 0x123430e9063123a 0x29ba039c97712fe 0x55447d802b0162 0x390c45a80e108a6))))))) (q (q (q (q (q (q (w 0x2f7c6ed84f9035a 0x10043508875151e 0x1bfc35c837b0dea 0x14ec4b9855f1956) (w 0x28d4515861d1252 0x191417186a110ea 0x6cc68e402ba0c6 0x19141718cac8163)) (q (w 0x139c7b04223a0c6 0x31c460589710956 0x25e41e8837f070e 0x179224ac2e312d6) (w 0x137c37385670a0a 0x12540d681af116a 0x236405889730446 0x28cc5238a9b0056))) (q (q (w 0x21fc439887d0fd6 0x25fc24680730d42 0x25dc831864505c6 0xac0cd89688057) (w 0x3c4c03088308057 0x17ea039c15b1922 0x1eea058c675043a 0x3c245dc84991ba2)) (q (w 0x249478d823908d2 0x25e437385671a06 0x17cc322869312d6 0x88e17190630056) (w 0x14d4533805312e5 0x12360cd89690a52 0x191469a82730445 0xae171802b20c6)))) (q (q (q (w 0x25a2111c55f0855 0x1402015c19b0056 0xac7284415882a 0x141c20c8de88057) (w 0x25bc01581688857 0x37da015c9790d92 0x3fe224ac8fb037e 0xc0c17b425584aa)) (q (w 0x13960df8c8c85ef 0x20042728dc71fb9 0x123426e88fb037e 0x25f43958709129a) (w 0x24a446c8ad50056 0x1cac5cb84948057 0x123601589710a4a 0x121424482551cfd))) (q (q (w 0x39a40158c1684ab 0x1cac01589710a4a 0x24e2246c4dd091a 0x11c43f644958c3e) (w 0x317c6e78fdd0b0a 0x1b1c4ba88ed0832 0x16bc0cd89690d9a 0x31c44bb8ad50a4a)) (q (w 0xac4b8848d12fa 0x12362c28b748057 0x23ec1b281250d51 0x66c4b481b311b2) (w 0x2b522b3c02b12e6 0x88e01589730446 0x303c28a83ab0919 0x1b9c111802b12e6))))) (q (q (q (q (w 0x159c7448e5f15aa 0x1ec427487ac891b 0x1804327867f18da 0x217c6a186f91d92) (w 0x1c6445188a5146a 0x8642c283ab0dce 0x393477d8419181e 0x176c0678c610262)) (q (w 0x2a5c3bb897710de 0x3a24364897512de 0x25e431883570d8e 0x66c4b48ad512d6) (w 0x23ea246c48d0446 0x39459545679a62 0x176c4c985fd1a92 0xdfc728842d12ee))) (q (q (w 0x1e1c5478b17148e 0x20fc3948b95051a 0x362451c884b1082 0x25ac4bc88d90366) (w 0x66c4b4802b12e6 0x1614246894d0446 0x25bc37385670832 0x369a146cad515ce)) (q (w 0x1e3c2748ea701a6 0xdfc1c38f0918da 0x2e545ba8e8b1082 0x25ac4bc86e70b76) (w 0x88c0cd896912e6 0x2b54573896f0b0a 0x25dc2de802b08e2 0x3cb2069c567085a)))) (q (q (q (w 0x6d445a842f0122 0x66c4b4891d01a6 0x159c287802b12e6 0x3a4a069ce7d051a) (w 0x34c0cd896900a6 0x88e015897315aa 0x253406981ab12e1 0x22aa0d5c9790446)) (q (w 0x88e4db8adb1afa 0xe1c16b8d9b1ee5 0x123655e8c0a851b 0x1f843f48a9b14f9) (w 0x157c27384f689d3 0x288420280f08acf 0x2a3c5b084f709f2 0x22942af84e71706))) (q (q (w 0x1b24723896f1146 0x6ac46c819b12d2 0x25c401589730b1a 0x34e7288ad501a6) (w 0x14ec46c805302d1 0x25cc56a819b12d2 0x14a44b88a670056 0x23d2015c97901a6)) (q (w 0x2eaa029c7310396 0x14bc23140d3813a 0x16e423b86f881e3 0x1c9c6f341698ac2) (w 0xc2c2708cb68337 0xae015897e8357 0x71227bc55910d9 0x59464d41c58a46)))))) (q (q (q (q (q (w 0x2eec5a845bd8302 0x11e45e145e58756 0x142a38e4a8bd3 0x17f669282ea800b) (w 0x6ec0d381771b61 0x4848004601815a 0x197649a900a8243 0x68405580df1011)) (q (w 0x1986099880881bf 0x5ec06f867593ea 0x37e0bb81bb0136 0x5ee2cc859f1ac5) (w 0x1aa609a812f1011 0x1bae2d185a11ac5 0x27449a900b01bd 0x30606084b281bf))) (q (q (w 0x10cc15e82c500ca 0x59c09a80190352 0x6ec11481851012 0x1bac05680df0136) (w 0x1aa40d146f5813e 0x6ec37586f502f2 0x1aa6056809b013e 0x1bd60bc86750345)) (q (w 0x302384c09b0ce9 0x1284065405980b2 0xb1415c805900ca 0x6438481a9057a) (w 0x8a40c2880902ce 0x26c04f81bb0dea 0x154202cc0ad01be 0x26c0dd82b90cea)))) (q (q (q (w 0x3062b78c2080cb 0x2fe05f8057058d 0x2b405f80650195 0x128c256817b0d52) (w 0x6ec06f80c11ac6 0x202202cc059013e 0x16604d805913ea 0x1974032c6750341)) (q (w 0x24d402c827f02ca 0x358c057809b013a 0x27c0dd80df0182 0x5cc0dd806480b3) (w 0x16407e88090156 0x27449a900b0136 0xe6c1ad821280b3 0x24d40708ff5068e))) (q (q (w 0x2ee05d8e6480cb 0x2fe1f3835313f1 0x6ec0bb86051861 0x29cc08880bb017e) (w 0x24d480585850376 0xbc4fd855f013a 0x1644e2817b13c6 0x19404f86eb13aa)) (q (w 0x26c02c89c5027a 0x2fbc4fc4065813a 0x3cf40158dd70222 0x402c032898d0366) (w 0x139c2c2809d126a 0x275401789fb0abe 0x27c0bd89e30dd6 0x27e202cc059138a))))) (q (q (q (q (w 0x239c04e8935053a 0x5fc652405980b2 0x358c13f880902d6 0x24d405780ad0156) (w 0x16404d809f013a 0x6a40b1866080cb 0x26c0dd8065034e 0x24d404e900b00b2)) (q (w 0x3cf41dc898c80b3 0x15c483989fb13c6 0x3ec01580f511ce 0x35da032c0fd138a) (w 0x1c5c24f8adb2062 0x1945fe40bb943e 0x1960cf80af1ac6 0x9fc14f8445091d))) (q (q (w 0x17441498375019a 0x2fe83984d9030e 0x33415180930429 0x30c45e684810912) (w 0x263453083b51de6 0x1640dd89351e7a 0xe5c62440df8056 0x2fc4f180df13f6)) (q (w 0x3ec4e288e700ca 0x6ec49a80fd01ea 0x2b4057816300b2 0x3c344ea4065833e) (w 0x2d144488ce1148e 0x41cc4fd89e30756 0x60c1bd83970aaa 0x2bc05680650302)))) (q (q (q (w 0x58c02c81bb126a 0x12042518d6280cb 0x60c149854d0192 0x275205fc9350302) (w 0x5ec3758583005e 0x27140dd81a300b2 0x27ec15c80de82d7 0x12042c089e30192)) (q (w 0x2fc0be816b0af2 0x27140dd80590346 0x5ae0d98d9081bf 0x5ac4f184d902f5) (w 0x3140648067096a 0x61c7798293131a 0x3d407d88e701be 0x161405f80e101fa))) (q (q (w 0x6ec49a80650346 0x30c2032c16300b2 0x4b403240bf8776 0x239c62389f880cb) (w 0x278c2be89c51e7a 0x6942a690731ac6 0x27ec1ca802b015e 0x58c0d080ad072e)) (q (w 0x354a06fc9350376 0x28cc523816b9ec2 0x328427d417389ce 0x5cc44888171b7e) (w 0xd041ab82350be6 0x2ef44fc855b068a 0x11c426c84e70dce 0x278c2ce817b13aa))))))))) (q (q (q (q (q (q (q (q (w 0x3d44e288e71e7a 0x37c0c180e101fa 0xe541cb802b13f6 0x6940d08585015a) (w 0x1640dd8935025a 0x37e0328163002a 0x60c2a684811ac5 0x68406480d90946)) (q (w 0x30c405682f3034e 0x6ec49a80df131a 0x366032816300b2 0x3cf44c68ced13f1) (w 0x41cc2c089e313f6 0x2bc6b189c511ce 0x153401580fd01ea 0x292c0c081a50342))) (q (q (w 0x19406c8e27030e 0x19602c81bb02c6 0x202406cc1bb16a5 0x1a5457940df80ca) (w 0x157c27c8bd1151e 0x3bc073803c82e7 0x275475d882702e6 0x37c0bd86eb13c6)) (q (w 0x19440480451b56 0x6820bec6e70b0a 0xbdc18181650cba 0x24d40908077018a) (w 0x202405580590376 0x394c064407780ca 0x2634547830b1082 0x239c7fa8f3d09f2)))) (q (q (q (w 0x1640dd855f00ee 0x161403288090156 0x2d4c0bd4077863e 0x5f44fb807713c6) (w 0x1de03288090376 0x157c2dc84b51355 0x2a6c06f817b13c6 0x1640dd80771152)) (q (w 0x1de2c280651012 0x275406fcb530dd5 0x6ec03b89fb005e 0x37a03bc0651012) (w 0x275403288090376 0x26aa032c07709ce 0x15b42bc8d63099a 0x21c4044077837e))) (q (q (w 0x13340648c29018e 0x15b46b180af00b2 0x24d40df857902f6 0x311202cc05900ee) (w 0x3262c680779ec2 0x377206fc2f51745 0x46c418412180fe 0xaa0bfc12102fb)) (q (w 0x3d441842138736 0x3a146e2883510f6 0x85629d8363039e 0x85408e8c911061) (w 0xd8c0e78e851b8a 0x33b448842158a76 0x8c4e842298222 0x1b2c015429393c2))))) (q (q (q (q (w 0x7d407688d2853b 0x307c164822900e2 0x31ec36488cb13ee 0xd4c14d8eaf0dca) (w 0x8544778943053a 0x248c4b185350e5e 0xa8e1b08e60853f 0xd4c15cccef1221)) (q (w 0xee45dd8a72858f 0x27342af8df501da 0x285430e8c990452 0xd4c36286e50d92) (w 0xb1e47782c713ba 0xb1e16383611519 0xa6a17ac9430881 0x1f4c46583531286))) (q (q (w 0x20843c382f512c6 0x8c273855f09f2 0x27744e680ed005e 0x23bc16385290a62) (w 0x1b244e642c793d6 0x16341148a7285eb 0x3b42af82b913ba 0x27ac477835305ea)) (q (w 0xa7c1638723142a 0x2d32114c29d042a 0xe84149429f8dce 0x2eec3568643053e) (w 0xeac13f8a61058a 0xfc41ce837b06ea 0x1cb4562862b07de 0x246a14fcdc30a52)))) (q (q (q (w 0xecc5d242b981da 0x35c396829f0602 0x1fca06bcdc30a52 0x1f4437c429f8c86) (w 0x8541a980d6858f 0xf6436c40d78452 0x33544988b9086b7 0x29ca1b1c72d06a6)) (q (w 0x371c481437581da 0x8a406b8362873b 0x33b45dd8d8881af 0x41bc54781111082) (w 0x6b47c284e71d7a 0x1b04550422981da 0x3b4668906f0efe 0x33e46768bba86c7))) (q (q (w 0xd8c08883410756 0x8a477089d30abe 0x8a61a981ad01da 0x1d521b1cc6d0d05) (w 0x335429482930452 0x1b1431583530c76 0x2b12114c6c701ae 0x8a6114872d06a6)) (q (w 0x3e141d9c58d0dbd 0x2d6c3aa81ad01da 0xfa21dac72d06c2 0x274c2af81bd0bca) (w 0x248c0d683b51382 0xa441518b1116b6 0x1cb41b0831f0c56 0x2a34183838b0d8e)))))) (q (q (q (q (q (w 0xa4a148c72d06c2 0x2d6c06b82910d8a 0x1cb411483610546 0xacc0278edc8453) (w 0x3bc5ba83890702 0x360c7458dd701ce 0x16341d98a930dce 0x2e2a148c55f09ce)) (q (w 0xa7410a80d70452 0x35c0de89108453 0x166434b40d78452 0xed623d88688547) (w 0x155437b8c030a01 0x55403f88308777 0x15cc20543e99c46 0xd7c600817c8817))) (q (q (w 0x35220becfa90412 0x784633435f99d6 0xde47a8887b1062 0x3fea0f0c12b0a56) (w 0x26c2de8c3107ba 0x6821bcc391010e 0xaa1c8c1a5095e 0xc6c75b4347868e)) (q (w 0x1106291846287bb 0x118e09c81311061 0x368a240c0d71425 0x1aca24fc619085a) (w 0xfc65d44a18d22 0x3429b808b1cfe 0x176201fc40f08ba 0xcf2207c5d70a9a)))) (q (q (q (w 0x112202ac05700aa 0x4e40988d3b07fe 0x318471c8d748947 0x385a256c5230262) (w 0x186449644af8b2e 0x102e297840a899b 0xcc2280c6d70055 0xa4479454d8516)) (q (w 0x8361068eee8053 0x3aea13cc56104f1 0x29e46df4551948e 0x2d8c5534571984a) (w 0x3af42a888168ae7 0x2d8459383288b07 0x3aec45588a50eb2 0x16e61be8a308653))) (q (q (w 0x16f66058feb16e1 0x23822f2c5290525 0x30b44204605822e 0x3cf44e6463b8b76) (w 0x1b9c5ce465d942a 0x197632e88ee8cc3 0x3af233ac3390a2d 0x1aec731469581da)) (q (w 0x36fa34bcb9d0fc6 0x5044f746a98d76 0x1b5e01789d28d5b 0x182236cca871b7d) (w 0x187c19f8a9520d6 0x3d1a30fc22d06ae 0x4fc5e846df980a 0x4fe2af86e71472))))) (q (q (q (q (w 0xeea375cd851255 0x28ac4d88a8501c2 0x30dc56d43bb83ea 0x136626c85d88deb) (w 0x157c37387d1163d 0x359404c47098c8a 0x22740d787ab051e 0xe1c5cf828d03e2)) (q (w 0x19e43d78adb0ece 0x1b9c24d85050cee 0x156c2b1864505c6 0x236a04cc02f0046) (w 0x3f420f8c35906a6 0xd6430f88f90246 0x15c475088f8851f 0x1dc470686450dce))) (q (q (w 0x235c706861f051e 0xa3e14e861f1c1a 0x324440988890465 0x132c74c81d10937) (w 0x236a282c28f0c3a 0x7c414785050996 0x8cc0fe428f851e 0x7441ac8cb110f6)) (q (w 0x324474281fd023a 0xa3c473835903a2 0xcaa147c5350d8e 0xe1436086b90db2) (w 0x1416354832a8997 0x208458587591136 0x16140b54571870a 0x15542ad85d102d7)))) (q (q (q (w 0x10b425246a9977a 0x320c35489570e33 0x22cc35d81d509be 0x28cc52383130656) (w 0x227444887eb0eb2 0x14d4265861d123e 0xe142f984f101da 0x2552354ce0d0c8a)) (q (w 0x383435487418d92 0x1946cc817a8d53 0x187426f85d11212 0x31840fe406583aa) (w 0x137c21684311b46 0x1944e2417b8c3a 0x1c412b40658d92 0x15545de4257835e))) (q (q (w 0xe1412b88c300ca 0x14d436489c501da 0x2632032c6a912b6 0x205212bc065087a) (w 0x100422980671eaa 0x26240fa80ed1c5a 0x264445b84df02f6 0x31e430e8535087a)) (q (w 0x237c542877f0f4a 0x5ee07685f303ea 0x5ec218c43d129d 0x95c32280650702) (w 0x5ee14786c70c3e 0x1940bd88bb0861 0xa3c363861f04ae 0x95e364898682f7))))))) (q (q (q (q (q (q (w 0x187c147806502f6 0x19614e843d0d8e 0x19603286c50281 0x3841d58ad901b5) (w 0x3afc8248c470122 0x27dc0fa83591222 0x10f44ca83850a6a 0x36e36281410056)) (q (w 0x137c2e885e30891 0x13e4465855503aa 0x28cc3c28b0b127a 0x2bec3e387cf0802) (w 0x36c4778ff10662 0x27344fb81f509ce 0x26541c285350c3a 0x1b140a0802b087a))) (q (q (w 0x36c38c89dc81b7 0x36e4b1861d0a6a 0x5ee0fa8af703c9 0x5ee0bd85550eb9) (w 0x19436586c901b5 0x327a032c61f0d8e 0xbc17a40db876e 0x4f4364865c83cb)) (q (w 0xbd62408994851f 0x1b2c01589eb051e 0x2442147c1e500ca 0x228a1dbc8ef1796) (w 0x273450f855f0eba 0x311c36483ab0b1a 0x28544ca838513d6 0xa3c47783b71222)))) (q (q (q (w 0x1b2c015896313ee 0x1b1c30f81e500ca 0x10b4611865c83cb 0x1b2c01589eb0d92) (w 0x26540f289dd00ca 0x1c620f2c4810d8a 0x23ca147c61d0a52 0x7c44718e0d044a)) (q (w 0x3cf43a043b791ce 0x253c4ab822512ce 0xd4c1ac861f11ae 0xa4a218c34d0056) (w 0x1206112843d8d92 0x27822f1c02b1c1a 0x38342f186a98d8a 0xe322f1c34d0056))) (q (q (w 0x1e0454d86550e9a 0xe1466687e50fd2 0x27cc4ea822513f6 0x38c07481b30bc6) (w 0x26f22f1c34d0056 0x269c4cf8e0d044a 0x2f41c647198056 0x1f943f487811536)) (q (w 0x38341c289f3199a 0x1c640d9802b0902 0x276c77e4481869a 0x2f8a3aac7e315ee) (w 0xcb43e687a91452 0x1d541e7800b0636 0xdf425382e3028e 0x1bc0d98b070706))))) (q (q (q (q (w 0x20e23aac93f00d6 0x3bf460a83cf0636 0x1e1457b87a90fd2 0x2c1c171877f0f06) (w 0x24fc3aa806b00de 0x3b844ea81b3094e 0x17cc38c85e30902 0xac0f2861f0d8e)) (q (w 0x95a240c431069a 0x266432288df1d7a 0x2634603822503ca 0x10c41a6802b0d8e) (w 0x95a2f1c48106a6 0xd4c24085e301da 0x10c41db834d0056 0xac1ac81e50d8e))) (q (q (w 0x1241234257869a 0x1e9466683cf17c6 0x12617181f50fc6 0x1b1c1dbc6c9051d) (w 0x1c2212bc2570863 0x261c4cc81f501da 0x4ac65a4481931a 0x86e10d802a8bc7)) (q (w 0x228c384c3b1143d 0x30dc13587d9150a 0xe042c686450dce 0xf2135c8bb0712) (w 0x206c75d8a21009e 0x228c07380ef0b1a 0x157c69385e1104a 0x17860dc8904807b)))) (q (q (q (w 0xc641be83ad0fbd 0x262470689e08e33 0x1d5e09189048eab 0x3b440b81730aa1) (w 0x1b9c2c684e70d2a 0x239c29d84a482e7 0x27ec413841902e6 0x17cc4ea89c5005e)) (q (w 0xf22a8c6c90c3a 0x101a01ec64509ce 0x28ac51a85ef0bd2 0x20945ee82428bd3) (w 0x1ac08a85e90f4a 0xe043d887f10e86 0x22ec07480e30712 0xf4302899b04d6))) (q (q (w 0x383432286e7186e 0xf60fa858d0f16 0x1b2401e82250525 0x1b1c0f284310aa2) (w 0xde40b181fc807b 0x2f440e380e11baa 0x16145dd83ab117e 0x1c5438b82c905ca)) (q (w 0x3a646f6866f175e 0x225c42985eb0d7a 0x349c5c388751146 0xa4c32286e70abe) (w 0xf44e086c50eaa 0x7d4364861d1286 0x79412b84310aa2 0x8944ab403d8d8e)))))) (q (q (q (q (q (w 0x187463584a484d7 0x5cc5288ded1972 0x259c36489550c3a 0x1b1c01e895704d6) (w 0x10c412b81e50c3e 0x139c5e8403d853a 0x7f408e8e3a84af 0x3a640e78c911ffe)) (q (w 0x38344c5853b0c3a 0x278c365802b12b2 0x3ef4002874284d7 0xa3c4e98f551ec2) (w 0x17cc2f7840509e6 0x1dfc27889e71346 0x3d2454288a3104a 0x7d43e88b870ac6))) (q (q (w 0x2d3a002c9e30c8a 0xcfc1d587172062 0x21643ac8c150432 0xe243738b87000a) (w 0x1e9445188bb18ba 0x23947f68a850fa2 0x279c4d1864504d6 0x278c365802b03ea)) (q (w 0x1b144f7400592b2 0x1b244e14005800a 0x187c0f2800504d7 0x1601e80650d8e) (w 0x27bc11283b713a5 0xd4c015898b1c1a 0x278c4ac8005069a 0x187c03281e5007a)))) (q (q (q (w 0x368c42640058d8e 0x36ec4608da109c2 0xe141988af70fc6 0x10b429486ad18c2) (w 0x7d430b80ed0d8a 0xf42f188e4807b 0x1b1c4f1800504d6 0x3b45618dba807b)) (q (w 0x23941ac872480cb 0x8dc161838500ca 0x19453881e5805e 0x270c01782c3070a) (w 0x8dc27088c10d92 0xa3e46e8cf284d7 0x3aac78981c1120d 0xa3e0488931051e))) (q (q (w 0x90604881c10481 0x2304048828f08a5 0x29c41ac81e51d32 0x7d4135861711ca) (w 0x270c00286c713c6 0xf920f2c03d13a6 0xa8404e86af00c6 0x24c468580cd2056)) (q (w 0x161403b40638376 0xc0c61585f30752 0x1b1c226841900c6 0x156c27389e71262) (w 0x185c01782c30ac6 0x44c5f64063800a 0x241c03180670292 0x291c3d487851eaa))))) (q (q (q (q (w 0x1f3c20084051466 0x2bec46087c70f9a 0x3b40328331177a 0xb0c273838503ca) (w 0x268c2f989c3005e 0xf44e9826b046e 0x1436389e303ea 0x8a44c5403d8d92)) (q (w 0xf60028693007a 0x672031c22d1571 0x23947f681af1906 0x1b9c18f89e71346) (w 0x148203bc4e7070a 0x14ec02084950d46 0x1dc16c8bf50d62 0xd2411789c31182))) (q (q (w 0x8b418f86170d92 0x274c1ab86c50d5a 0x278c03182ef0222 0x256449880050d8e) (w 0xc1c1c54041807a 0xd5c020898b192a 0xa74002803d12b2 0x10666a8004807b)) (q (w 0x4a031c065115d 0x127c09d82a309ca 0x1cac26e8535056a 0x4a006c00d001e) (w 0x12007c5790ada 0x10419c8359001a 0x1062aa870a801b 0x173c839846f07fd)))) (q (q (q (w 0x1de03084dd0e56 0x21240c78b2306e9 0x44441b813b1016 0x75404b413b8b0a) (w 0x1184207841708a6 0x1dc09d812d0b5a 0x1cac365802b09ba 0x10b4030835706b2)) (q (w 0x1b8430586090d0a 0x185c00686c90d8e 0x1466a8339000a 0x335401e400d807a) (w 0x190c5a34061800a 0x22745a28dbf0aaa 0x137457b87590fc6 0x387a03bc3850dce))) (q (q (w 0x3b448184e50546 0x10447c40978056 0xcc40fa8955177a 0xac1c28077012e) (w 0x408c2ec409789ba 0x137468380971eee 0x50436386170d92 0x1439585350d8a)) (q (w 0x2ef40208908812f 0x1b1c04b89c5131a 0x50426e802b0d92 0x1439585350d8a) (w 0xd5c1a9803d0d96 0x17742ec404180c2 0x1dc198899d081e 0xe1453884dd1a0e)))))))) (q (q (q (q (q (q (w 0x7c40fa86c50282 0x10446b88e70c0a 0x1b24006805f0d8e 0xf439586cb0056) (w 0x1841ab80050c2e 0x16ec51d84f6801b 0x163475d844714fa 0x2a6c4488a470dce)) (q (w 0x289410b403d9136 0x110c17e81eb1b7a 0x182c1c58b31085a 0xd5c11686e50a76) (w 0x1430b86cb0d8e 0x3b43a289888083 0x3aea02fc55f1e7a 0x27040d9838516aa))) (q (q (w 0x160c4c4406194d2 0x18404bcf3d01da 0xe1461688a280c3 0x7d42af813b9d76) (w 0x239c53688e311b6 0xa7c6df418f91ae 0x1b9c170803d117a 0x29a44e089550366)) (q (w 0x25c4e289c91336 0x35c0c780610592 0xac34986c70be6 0x37b433780410d96) (w 0x1b143648293001a 0x18600286170dca 0x18209dc1f50275 0x1430b86e50a76)))) (q (q (q (w 0x238c09d81f080c3 0x25c1ac88d711ce 0xcc209dc3530abe 0x1d642de865518e6) (w 0x22ac6e987eb0f0e 0x3aec0d9838503ea 0x266c4e0898712aa 0x4ec30289c51392)) (q (w 0x1b1c149806106a6 0x1b2402086cb0056 0x346f6866f0d8a 0x24ba020c0050c2e) (w 0x18602080050c2e 0x2a6400681430ce9 0x1430b80610dc2 0x228c32b40418082))) (q (q (w 0x1dd409f40619082 0x139c02f809704a6 0x1634281855f01da 0x4ee159868280bf) (w 0x204c6d186a31bd9 0x14a42168c610eee 0x104396800d0c2e 0x185c6f6413f800a)) (q (w 0xa720c7c005001a 0x26640c7866f012e 0x1cb44c3813f0e3e 0x1b2400680050082) (w 0x2a3c3718448831f 0x3aec41388a30832 0x19bc351802b09ce 0x4fc6f686cb1312))))) (q (q (q (q (w 0x157c30b85f30a76 0x63c46d86c9022e 0x1cb438f8999001a 0x287a08bc0050082) (w 0x163409fcb5d157a 0x1d2432a8e2a831f 0x223a0cec0e901c6 0x6740a68a43008e)) (q (w 0x3c2411184e9147a 0x2bdc0c783af075a 0x2e547b9855900c2 0x16340d98a3b007a) (w 0x18144e4899b138a 0xf61c286e71382 0x311a030c04f08ad 0x241448081570316))) (q (q (w 0x2a8a0c5c8e3106e 0x3b84198419d8946 0x20dc0c58bf501c2 0x1d645238ebb11c6) (w 0x157c37e889d1122 0x45c36386e7070a 0x1b2c0158e990dba 0x67436486050cde)) (q (w 0x37b4351872d04f6 0x185c02086db001a 0x1c7c0ce8293000a 0x37b435186db0d92) (w 0x1cb413d8617001a 0x238a0c5c0050082 0x50c41383430eae 0x127c6d182930832)))) (q (q (q (w 0x1c7c2f986050316 0xac36d86dd0d92 0x346f686a30d96 0x50e02080050c2e) (w 0xf614980970079 0x2a8c24f84cd0945 0x1a8c0a1803d0a06 0x1b6c6f6802b0cde)) (q (w 0x17cc08b86cb0d92 0x3430b86930d8e 0x14020872d0e3e 0xbc75e8022800b) (w 0xee2c3803a801b 0xf60098e1b0829 0x227a020cbbf1909 0x2cf45c341178706))) (q (q (w 0x62e4bd90448287 0x34b20cec6d71385 0x191416341e5824a 0x70466441eb83ea) (w 0x88e08189548383 0x16b2117c1010055 0x2cba135c5cf09ca 0x41cc2b6828f8032)) (q (w 0x74147429f8af2 0xace0ea84d8851f 0x1660e480590ba1 0x158c2018c3d163d) (w 0xb661ca802a8587 0x1792172c52912ad 0xdf45c942ef8a62 0xde679e89c08693)))))) (q (q (q (q (w 0xa3a1c5c72b00ed 0x11cc350439589a2 0x1cb406f43b7971e 0x210c52b40df837a) (w 0xc146c644158fa6 0x115e54287a48863 0x24c47483131189 0x2924690446f812a)) (q (w 0x277224fcdab092b 0x2734488859d032a 0x5ba251ca070d92 0x3b45108be1022a) (w 0x24242ce89d482df 0xcaa26cc6c7094b 0x348a0b7c0ed02de 0x13640b786c90d8e))) (q (q (w 0x1d6451a8b611a42 0x161445588a3114a 0x10d20b7c1410946 0x3f5c462845116a6) (w 0x167c2cc831308de 0x227448587eb0b3a 0x315436389f11a42 0x128c2c2800502de)) (q (w 0x17242e385350c62 0xa740a086e720b6 0x1441538ee882df 0x5be1ab816e854f) (w 0x1ce04a80731d89 0x23a4363849f11cd 0x416c2e385c900e6 0x18c429a816f06ae)))) (q (q (w 0x128c0a08585000a 0x1cc1c2829c80e7 0xa9c61a40738282 0x31746818cbd02df) (w 0x217c0158645177e 0x2294365898d146a 0x19c46d586c71146 0x248c4c789910dce)) (w 0x161411b800500e6 0x39c4a30282 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(5,3173137230899041058820),(6,1531277205459083284),(7,123709890871429),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,138546787311701),(20,138550612819992),(21,1474612),(23,16979255381),(26,62871780459304331032797317),(27,66498447197157976790220944),(29,1540284404982276118),(30,8043753310768690528389),(31,8892344071105664983173),(32,4237311749177297981555786200275051154778791982),(33,16980385985),(36,8437762201608271202782193664729120),(37,13208332681416278089735),(38,28412155116929533650272276),(41,8892344074404737065119),(42,104465953792135),(44,564568668182813988851511599204),(46,67102725648525156399890567),(47,42540184500293999265374862395813830681),(48,382845004546236437),(49,3204977269800350130288406307307545),(50,210469453936931386624741416977),(57,9298280541413325922473),(59,6267898465674821210160729810280501),(65,65288783476248604302254213),(75,529896369865665727575628357657),(76,18777495625971922452900379875065798681),(81,8707854109071898083461),(82,8892321549808993599661),(88,13208377720165357707305),(90,113260906021007),(93,4259612494375747470105333765986047986839797804),(94,1012719580152844817852717539348),(95,869299744127860895),(96,8080633274370245255316),(100,63477573692331231921579323170702901324),(105,8892267487368991350926),(106,12544200348019135275027),(107,16711688304),(108,112710613344391),(109,127006546526383),(111,9187564022332774432927),(120,15101239429),(121,2535563671855190409825249164050436),(123,8560262142083845914759),(124,548888),(135,28412155116929533650141204),(139,18777597050398434003827652823878156341),(143,65289927187903518518485139),(144,7969822190145564254343),(157,33854018585804027585839148),(159,37782510954681564624494617),(160,138555177050236),(161,1607853794032132188),(168,7748182557097831983063236356874284),(176,8377333391694153308158770339282963),(180,114860939934234693262360653),(181,7748727286984035891006530724184140),(182,60147527905544420282515464),(183,170159960996672405284409139145213296836647),(184,16979837012),(185,37783101264014818383667225),(189,1032507282617142320124358205481),(190,594269556464569953976008777876),(191,594276507640364204413951336580),(197,419248647384176214040378803629365930401798),(198,477901681466873220910678270105),(199,37782510923156367232901145),(200,33249260523574189116170278),(201,68007944116079295816859781),(202,92915846799445),(205,626470504780333200254396809376),(206,1139533865390080096),(213,8892199926227688104071),(224,7674561691126296838279),(226,68010268689594547740885152),(237,1085491220154163353),(238,138555176222804),(239,132506520756388),(240,1080982120418246809),(241,139104395993241),(242,7969961827575153287321),(243,1032519373351505834276999733268),(245,309521886228262389716424663060),(248,136901613322264),(251,30528513107957241534947333),(254,80273342496881),(255,881497936505247464562423439365),(256,10773348923201055662084),(262,7121289988699245977733),(263,8707908163811694452869),(264,810742502202318980),(265,12953559092),(266,16711688345),(267,1026919682631049348),(269,8412152194057900466201),(272,1324083581899038726),(273,756688860037677096),(274,2072663),(276,136905372475504),(279,10268876852),(280,633901773380108981305634709654),(281,9187491959788853706899),(282,1035923583082487942),(284,4612194981816908365865),(288,136899869221009),(292,262474421489161483201370275844),(293,3813571725788089097428966604677465285943738412),(294,97020466425127798177136672),(295,67101729398244386517729422),(296,19647332235236435579535368),(297,29319919527918515348176916),(298,5192893615759762749718937801793705),(299,37783433354950489970221076),(301,1117016417277452494),(307,18611342099260499994968268333807779889),(308,37729248325347791434723999827214144285145443786756),(309,5192853998051469881770124124995789),(313,13245325257006199382081),(316,309518561313305554164122075180),(317,12886237208),(318,216057927393298),(319,102266259734690),(322,1387137825576951828),(324,16980574308),(326,37783433323410446352719904),(327,131956026753228),(328,309517049934625066598818816032),(329,138552828133500),(331,12416524340),(332,125355601207437),(333,9445602261633315635345),(334,2039860),(335,131956496638158),(336,138554371768461),(337,15101288607),(341,108210667235642776568061984),(344,37782658519626953905217568),(345,9445746396616225038481),(346,132506654990502),(348,4612122914324513988633),(351,8191183127276483240086),(353,37783433377473435775156301),(355,309521886043794948979329105940),(364,103915527094324),(365,14610330271413866733609),(370,1121515615501860904),(373,277330607695589446404865884176),(375,138555176984700),(378,16107044928),(379,1085469776657268881),(384,1085473625552068770),(393,11806425149670160539665),(394,1121489226686472342),(395,1121528813467713696),(398,633901471333153050184327495877),(402,16175128783),(403,462804790350093481308189430282135533568004),(404,309518258860444672981253660708),(407,32039670540121858879045636),(410,1116980129165262980),(413,4612194981816908087344),(419,12953526324),(420,19647332230744382502076436),(429,42540407629094653310382290514216427682),(431,479174070493839378320782106385083955093524),(433,2271904725501417417617634327117868),(437,1116980129031184516),(438,37480832969660160073408558),(439,4612100385331395133472),(440,32038858743756181790359570),(442,28413151353713248545480726),(443,4888617850065619619588397310550152),(444,529902414494705247877689942041),(453,6267881134514271214836881222541365),(454,8276094665860639745236720230613024),(456,7637807818416556556438),(457,7084265880767993774144),(458,1080987620258488526),(459,139100905914530),(462,77379554463063518116839508),(463,9445872508950931841197),(468,8191129076934062030993),(473,4612122915425703165972),(474,4132561619850535206916),(475,7464808181607925262507409217552425),(477,8458299659199629918006480336232489),(480,123709555400863),(483,3689691127350883926025),(489,18135842811238431282331656),(490,1265632997030903828),(494,15385134050510213914643),(495,1080991469421314214),(497,106115490078879),(498,774710406245769366),(500,72543518890977656095015058),(505,80273342496835),(509,218259904036963),(510,887298196832829572),(511,896305396087570564),(515,1459212463857246212),(516,1459221259950268420),(517,123709353992340),(519,9445746396066469249184),(522,34155733486817281222803473),(523,1026937276964839556),(526,508963388446498869),(529,1468220762757849094),(530,123615100264526885496700934),(533,846823530980706680752644481106),(536,9445602263833815359633),(538,1035945575865442438),(539,9445746397716004724881),(541,1085491218207932578),(542,138555176960124),(544,123709488275589),(547,1720443783642538031),(555,10957852424072123981844),(557,15053020595190753755202),(559,923326993851793540),(561,131955824976004),(562,932334193106534532),(564,115154353777909426801123369),(565,80273342496820),(566,32040223973969267557703684),(567,792351144612887769305015918652),(575,70126110225840185325715588),(576,41875306781559091843070366139881431065),(577,9445818464106941358256),(582,1724914394565255200),(586,1724947384343765052),(587,122406949352292283289100309),(589,5050877129616022994351152713220160),(590,34156213174251582665654304),(591,4612194981816908365884),(592,633898146455071674634689970350),(594,1026944425064693846),(595,876630),(596,549710667370000337710940864657),(597,2535563671855448907461402672087084),(598,1013428127349883027),(599,9445818456959310586071),(611,132505782591621),(613,4612172452821238980628),(614,132506654629974),(626,9445746394416664912031),(628,1445708812538994720),(631,1540282755445891091),(640,1744948),(642,940927521757171778295085572116),(653,123709488275615),(655,1121518367436087446),(659,1013428126947205273),(670,633893309312758013987875209375),(674,1711436585125814331),(675,32040297760945562395926534),(676,309519165997544756919495245870),(677,7637672709877039988872),(678,11363685274753373151252),(679,1860048775423770686),(681,279808000370424893023302664236),(690,262472305979671137239970709570),(691,12544348973408069525572),(692,1117016417478811854),(693,711647910324084761),(696,12581242467601325924372),(697,4612181466069284307014),(699,8301863595016805597320),(703,1139532766214004895),(709,262470492258846274375257702404),(714,262472306053458114634186285122),(723,70126110225840184721842312),(724,9445818463007429730480),(725,136348636086288),(732,11363577191111498047513),(734,122113314174702018944639008),(737,277331515939669825596911108140),(738,279807698323486957053413761044),(742,1121528813467279513),(752,117658549952598),(758,1720437186975522910),(763,89464606292576719482421256),(766,7748157799203740523065223198113808),(767,886432171481282684980134993958),(768,596754201993243226928542113937),(769,67103426741923787264245910),(770,136903425425432),(774,15238055567002373464151),(775,15238051027663786270742),(776,1153054011127603376),(778,71946615370702779726509972858693910534),(786,9445854494552758124704),(793,72845455265533977341075592),(794,1860091657854001255),(797,309514329740872973494287368224),(799,36876406926329292692013126),(800,7969952812678377578646),(809,13429734148748914294828),(810,10330568516987066195975),(814,623994323171112632275012427829),(816,4612172442924828983328),(818,139103590523025),(819,15237839329344845758551),(820,1720437186572705854),(821,1135039063399170220),(822,1135037413527748780),(829,564565946697515074516696465508),(836,9445818460806728515759),(837,1080995317578129614),(838,614084758006532751171349897364),(839,131957436039342),(840,131407076245678),(842,102763306790158905553362969),(843,6510963000425403027725480324497428),(851,131951664226416),(852,136903559970902),(854,138555176222816),(865,1927607717301207090),(870,15101255887),(872,11363433067675876753413),(876,11400650854583381794869),(879,240180014953544966570481205268),(885,53171412006154455839760145351451254816),(887,999920074226868371),(890,1360499282686944387093446715847649129130197033),(895,1711436585126035516),(896,309521885785527021148983107625),(897,14020088505352482988085),(898,136349710696585),(899,1153045213557809305),(900,115464148465429600222527534),(902,131952201113712),(908,3726535069304258691113),(910,4259929636046356571905761915381018138847576130),(914,1008925076136075360),(916,13023815693936053395461),(923,30528513261094473681895444),(926,1265559329550417942),(927,4501501001627026997318),(928,136900472635432),(929,1787965337157812228),(930,3579082729299831341076),(931,1062970472298815621),(932,1823994134176776196),(933,3318039),(934,1842008532686258180),(935,208919893876828),(936,15385147558008749203476),(937,27808430166941764950343700),(940,3547445),(941,12544781373947744239636),(942,126035128835757662777286697),(945,3318025),(948,3350799),(949,1751958533056086060),(950,1769972931565568044),(951,124825649438156246720233486),(953,7010478905023045746830),(955,14497276039),(956,16980574292),(957,3350807),(960,3449113),(962,3514649),(963,3547417),(964,34156213174254881670037540),(967,3318043),(968,138555176222820),(970,3350817),(971,59485103001838242485684987619474292740),(972,3252517),(973,1117016417612955807),(974,34156213124710336557350944),(975,3252519),(976,7969858232136789860416),(979,34155733495824480477544465),(980,3481897),(981,3547433),(983,14352044320389790793794),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,14794766178158820032578),(989,14942340130748496445506),(990,124826092304153396034289690),(991,945823972414286739894553821245),(993,1878068121400131634),(994,2398355975300804952081),(996,1873533183275270176),(997,1531274456545517588),(1000,14056905428455328612372),(1001,10330613552982870097937),(1002,3350845),(1005,990910679573176467),(1013,3547457),(1014,2535581006038903828712371236995137),(1016,3252549),(1018,3318085),(1019,3252551),(1021,3318087),(1022,2150158270771006118239079124811820),(1024,1153045214363517087),(1025,80273342496875),(1026,14610298737421724516418),(1027,756685010740740136),(1028,1026900988382969956),(1029,954843394345042004),(1033,864771401797632064),(1036,2941269),(1037,1540284404713824326),(1039,4501428928088392564768),(1043,37782695435645196773670965),(1044,15348082927576656674823),(1045,77379554490089513927573649),(1047,1134987379439861884),(1048,131951194325124),(1049,2398261396959851085841),(1050,7969862722541807911060),(1051,963850593599782998),(1053,1013431976446238880),(1054,1035908187637710950),(1059,3121493),(1060,684627416702812184),(1062,1008886589873487968),(1064,10331032466363766743060),(1065,3449189),(1066,3481957),(1069,1000289707808124493122297569312),(1071,3449191),(1072,3481959),(1077,1121515065142616212),(1078,2271904730338006202848682145497134),(1080,136354543149262),(1083,34156213174254881468710950),(1084,3481969),(1085,7969822190145161576581),(1088,1860053722890649650),(1089,1121528258879455344),(1090,37783101318059662709923844),(1091,107605761626495690282967060),(1093,250084442072927238925756735520),(1094,1085494518890045575),(1095,51177428023221085793878941840464576518),(1097,1715933587817988144),(1098,51177427936563469212387987541813526534),(1104,136354073264332),(1112,136349710737540),(1117,4612194980714644938793),(1124,29319919527907518755242016),(1130,1335320),(1135,12581165902558564524052),(1142,4612194981816908169281),(1147,86871217586308),(1159,11806353092076122742801),(1163,13577312605487772336145),(1169,136904298733737),(1171,986407080079646870),(1173,122113314206249757130006560),(1177,6267574085787558647063809985314860),(1179,12987016787981436035104),(1181,1044953866242154565),(1182,10330469437794794242065),(1184,139104395829441),(1185,1966243),(1186,1013430876867518624),(1188,31133049908314295937155076),(1193,267425577478387965482737369108),(1200,37783101291024319976538160),(1206,107599010140683813456879657),(1213,1387177408666705956),(1218,12986944728738600443921),(1225,1720442134777831503),(1234,118210453356703),(1236,1117010915759415428),(1237,7674566198024459092103),(1238,564567155771016743521914978452),(1239,97926090784100854744162325),(1241,15089945617330784911409),(1245,136349240836228),(1247,210014908588079),(1253,4612194978517433884692),(1268,8302025743848468381855),(1274,14295490707),(1278,8892375605099149762725),(1279,1153058409979248793),(1284,210014103412795),(1286,8302025743298779676831),(1288,1391626030229389320),(1292,12618036870511105556559),(1293,101167217877125),(1294,11806425167262682431505),(1295,210015110283326),(1296,1540282755446382614),(1297,779213455983067284),(1299,7637744768021773295752),(1301,3416421),(1302,34156213174253781957345348),(1303,28412966809682178847457288),(1304,11363577188362718978073),(1305,3383639),(1306,3416445),(1307,37782916796576829731733536),(1308,4612172460519766794272),(1309,37783433323428041827393568),(1310,1265564827444174880),(1311,1265563178176782358),(1312,3468379716618840866835),(1313,232759023736076107084845989908),(1314,1531274456680013844),(1315,3383679),(1316,3137917),(1318,12349366422),(1319,123709488226454),(1320,1121515615501484056),(1321,37783433377478385121067088),(1322,633898145016045481902180925599),(1323,12987016787981905371153),(1324,228705801322558),(1325,1482876),(1327,1535760461839106067),(1328,869299742987010207),(1329,65289115531152180200521864),(1330,1612349146651205702),(1333,14563876948),(1336,14563409944),(1338,136350247157824),(1341,250079908047615781915729231880),(1342,15238595925285077114912),(1343,3209972179399069605907),(1344,4501501003276764282912),(1345,6862963503626974257287),(1346,15385071001762416369684),(1347,3121461),(1348,309519165960660268824102510624),(1349,1153027620096696473),(1351,3416405),(1352,122113314174702019414425632),(1357,3514721),(1358,6896247072203837819571025601413124),(1359,2629941),(1361,127008090284182),(1362,101709120864280),(1363,210015110414430),(1364,3449173),(1365,614073875976925149342383358084),(1367,14094852763866106617878),(1369,29319845709414273399390228),(1370,475424591909008455480214552640),(1371,210015110414398),(1373,999917878961684615),(1374,3137857),(1375,4058707070319363227680),(1376,4612194981816908087334),(1379,77380144830941916288123055),(1380,122060220711071),(1381,9445746396616023335057),(1383,210014103650355),(1384,1724940787072729168),(1385,1616854396015837264),(1387,2072660),(1388,1080943079768596521),(1389,262470492037476332793191841836),(1390,2072628),(1391,4612122915425703436341),(1392,968383332164452484),(1393,7140240110045289805723028951760961),(1394,12349259839),(1396,101166613782678),(1397,15384967400829514850324),(1398,4612100396326377136148),(1399,92369782513704),(1400,1720437186975481918),(1402,77378373745327715944538272),(1403,3416373),(1404,67103020796430335752716433),(1405,25692699239116721896062996),(1406,25692699239112873404039188),(1407,14563876950),(1408,196828688343107),(1409,30528992889958886600376340),(1410,1860048775423967270),(1412,4612194981816908349520),(1413,3514709),(1414,9297843613625530097688),(1415,10805780576),(1417,1153060607593250925),(1418,14020088513048997437500),(1419,3383655),(1420,67797767473017683897890858555283095584),(1421,8301967182756440096913),(1422,210013029646387),(1423,14020088513050473963612),(1424,1531270607113969684),(1426,4612194985664729186352),(1428,4612194985665198800944),(1429,2150190453584585897409895756611588),(1430,131407076188334),(1433,99516473852051),(1434,4612122915425703395350),(1435,972883634532065416),(1436,1153027619224281241),(1437,77379554359468630516023458),(1439,37783433282875301464145940),(1440,118761551667348),(1441,7932820611758193541265),(1442,208915598639164),(1444,1044953874766004233),(1445,1616859344019447902),(1447,20771479621279251839931340023090495532),(1448,4612122919274463871008),(1449,923325895212671111),(1452,1013431976244936864),(1454,96718677692073663508422681),(1455,102770058275970783923052564),(1456,3449175),(1458,122113314206249757130063904),(1459,139104865722574),(1460,37783433305411993446514748),(1462,1387141674538803220),(1463,139102919516319),(1465,13134545706772720951337),(1468,8560302678877800636552),(1469,1724931989905834064),(1470,3121495),(1471,3514711),(1472,10920927384338698674214),(1473,4612122915425703477313),(1474,29319919505397767626555414),(1475,1711436585461653596),(1476,1531278304836354068),(1478,29319919527907518889558048),(1479,13134568224770857803817),(1482,37783433305411993916112928),(1484,633901471333153050184327495884),(1485,1531291499445788692),(1487,14020088513050473668653),(1488,88521356894224),(1489,9445602261634255175839),(1491,3910998008641085620268),(1492,1013431976714764433),(1495,13577366650333441073200),(1496,3579082729299831734292),(1497,9445818439364708155551),(1498,136903559774294),(1499,67101803230257777208451222),(1502,4612100396326712680473),(1503,14020088513050473570349),(1504,963862685744357416),(1506,1950085029682266120),(1507,7748358370276404903083675552161841),(1508,990898033041555609),(1511,475423382946137693177195593753),(1512,37783433354950489835978772),(1514,96725429056282854917668884),(1517,15385147560759206117436),(1521,89464680070542517336350758),(1522,15089828501747556081668),(1523,11363577184513824161817),(1524,16980574295),(1525,1000352269719303060980098236441),(1528,2629913),(1529,1265558230038773780),(1532,8191210140627843072147),(1534,999920077381402771),(1535,62870046294216368882516103),(1539,1121513967375269952),(1540,15347907264650865221649),(1541,1441187618040913952),(1542,136903425556564),(1543,141303955832982),(1545,87421241950355),(1548,7084410007500874743955),(1549,138549270880380),(1550,10805780544),(1551,1121524414547886164),(1553,136903627686041),(1554,11806479192865823432752),(1555,62870636630566821218623528),(1558,15385147558008749203492),(1560,106115557081250),(1562,4612194984565821653040),(1563,4501514520122959978537),(1565,15053034108739421585474),(1567,10330415394599735599109),(1568,13208377720165559361615),(1569,75264524615085071063580817),(1570,6936846558568276579038940627583052),(1573,123314603042287727034376258),(1574,1020100375804530819952653279273),(1575,981899629007347752),(1576,15237506057473787895815),(1577,1720437186975457367),(1578,1720442135448969310),(1579,15089733919008555704326),(1581,1607853794636169276),(1585,13577312605488041173069),(1586,107598382906348208862437427),(1590,33551491928950896100589612),(1591,279807698323495988993156718633),(1594,7969961819876021706900),(1595,12618036868861837647879),(1596,10920981420936351916049),(1597,9445602261634255175840),(1598,1657386792527913008),(1599,108207052182773762571952211),(1600,9445746394417000456352),(1603,141304224686144),(1605,999917327729549466),(1607,9445746396066469306528),(1608,972878685320454277),(1609,14020088513050473963580),(1611,136903425753172),(1612,1153027619828392096),(1613,477902286077402023408285507729),(1614,12348547095),(1617,18777495616067495222851165422361100332),(1618,104466222637215),(1619,846777897163235461),(1620,1080990368634101844),(1623,633883637574033570398586331237),(1624,127005942268039),(1630,1612349146651205670),(1631,115465624470698664615796830),(1632,25569353822),(1633,72846082459336082153635976),(1634,4612167959117216260137),(1635,8855121781692070961176),(1637,8855391997672062066729),(1638,11806425149670160670752),(1639,4169428086951623770150),(1640,10330559516384881221654),(1641,7969822190145564254356),(1642,136905372737720),(1644,202326246514736),(1645,136903627292807),(1646,307042076661112988414421516332),(1647,115460385735012014806450286),(1649,118209647992979),(1650,1116998822943662096),(1651,7121289988699447361695),(1652,4612235513113841639501),(1654,136902150971542),(1655,118210453504159),(1656,118210453479583),(1658,1585320401255964704),(1659,7708078290577981584557795260669972),(1661,127008492937429),(1662,136903627645087),(1663,1026918033095172228),(1664,1117015317564457119),(1665,1612350795918647366),(1666,13208985767694482415717),(1669,936845490254913669),(1670,2398355975300804935697),(1671,126035018141782973071532082),(1672,118210252030105),(1673,1116972981131706408),(1674,118210386124864),(1675,999917878961758343),(1676,13134644792563942072388),(1677,71637415128356456358346950),(1679,37783101291024319976538153),(1680,1711436585461653564),(1681,114857251049340192068108348),(1684,210014103388219),(1685,118761685508231),(1686,7969961827575153287318),(1687,1711436584052031547),(1689,123314344747336099095494722),(1691,136354543165655),(1692,1153045214095073440),(1694,2535563672459985595237813312790574),(1696,136355616866513),(1697,1711436584052072507),(1698,1612345298024325127),(1699,10330559509787811454981),(1701,108211847827261846859669536),(1702,1603340847884836932),(1703,8892109854234201129096),(1706,136354408882380),(1707,7969822190145161560080),(1708,12147720276),(1709,130857454854359),(1710,8892375587506359509128),(1712,14905446628855839596585),(1715,56497869158019043824780075127055523860),(1716,14508622630536774728974344),(1717,14094897793815267631136),(1718,118210252030111),(1719,972895727079120967),(1720,14610325754071686414352),(1721,72845418376549429549342860),(1722,981902929958592674),(1723,2271899778577775274351287710793772),(1724,104465752645785),(1725,108211847827263496127111200),(1727,9150521906050125414545),(1728,7674638256168252850309),(1729,4612122918174616682528),(1730,14942340134597927993410),(1731,14610298741271156064322),(1732,12987070831177568526368),(1733,616558217244753923615154937897),(1735,77378373754329416970027168),(1736,29319919473846178935898120),(1738,72846082454832482526281868),(1739,1080983771162443888),(1740,1044953874564259973),(1742,118761685901471),(1746,70126110225840185393381574),(1747,29319919527918515347783700),(1748,936845490187804805),(1749,1720443784716410974),(1750,122060287959175),(1751,8117490733720645304465),(1752,72845455265533977341075596),(1753,7895918115861831000198),(1754,108210888628097960200814670),(1755,1612345298024800335),(1756,11806208974138261053457),(1757,11806208974137992618001),(1759,14020088513050138124341),(1760,14647097636781151133702),(1762,136905372475545),(1763,9445746394416597434527),(1764,8191322737215798501521),(1765,1035950524204638342),(1766,6198822165229935296552),(1771,29319919527919614859411478),(1772,118761685827737),(1775,14942245541958624911366),(1776,34156213124709237045723168),(1777,7969822190145161560199),(1778,2072676),(1781,756688860038086696),(1784,815243901531111464),(1785,3992312526887182991684210175118659438808416288),(1788,12544200348022960726041),(1789,117107787350148),(1790,125903880372356),(1792,4501514520123564343376),(1793,9445818463007429894320),(1795,1603340847884836900),(1796,14020088508101865996339),(1797,633883637721715640168799756436),(1798,4612194980714980483113),(1799,75263934305763913476087968),(1801,1116971878934913049),(1802,37783101291044111051563044),(1803,9445818456959444811991),(1804,120960776315013),(1805,121510330744965),(1806,31133566403653505653219348),(1808,10920936384940078211079),(1809,972865490711134341),(1810,972895727280791687),(1812,65289115531152180200521876),(1815,118761685901462),(1817,36875853429412795251048468),(1819,7969961819876021706887),(1820,1013430327178879126),(1823,75264524615086170844102863),(1824,1724939137335443526),(1828,5050877122664404275556220410847333),(1831,12987016787982039588881),(1834,123709487833223),(1835,562165247730158334401667718816080211836994),(1836,13208724523175994253410),(1837,28412966877236173258014740),(1838,72845344585069535083765900),(1842,58337201673478511736791182),(1843,8302034751047790600351),(1846,72241878047170970334658756),(1847,13577312605486631624745),(1848,15385147566807593812028),(1849,122060287959199),(1850,1324083581899038729),(1851,4058720597062372016160),(1852,7674768869354546274440),(1853,8892253978219376681096),(1856,9445746396616225063105),(1857,62266690315162514047025296),(1858,972878685320454279),(1859,1139547610023395497),(1860,140754200232105),(1861,4612181467719021535264),(1862,711647912471830561),(1863,711652310518341665),(1864,136904298913951),(1867,841829452995864751357164568580),(1868,15571148935),(1869,6789122479188201341073),(1870,131953543258246),(1871,118208775512104),(1872,136899869220927),(1873,1139528367697362984),(1874,139104865665236),(1875,15385147559110341468186),(1876,7121298999747529801873),(1878,8892375597402568556680),(1880,210015110283311),(1882,1720497661390233703),(1884,14093875484396838723671),(1885,1720443784515035223),(1888,103366625956788304536084501),(1889,8191210155471317229710),(1890,8560302674479888539801),(1891,61147003104704680988997221355635703874),(1893,9297969744653746610197),(1894,262472003526792244406432153644),(1897,1062184593820167800035664404501),(1898,1013431976714698905),(1899,136349710721158),(1900,8276094660117651752209828521984032),(1901,130857387729111),(1903,11806479192864682352657),(1905,8855365009064680710278),(1906,8892402627796626940069),(1908,32038674249289998237229062),(1909,65289927088808932613865604),(1910,2474733777227801225469692737691669),(1914,1008926177124515936),(1915,9187564039927108141225),(1916,999917878962077855),(1917,122060287959187),(1918,11363649242107862130708),(1920,99517547618454),(1921,119687567288493311217205314),(1923,8560118005452542083121),(1924,1819512527936544812),(1927,9445746397715736731808),(1929,7969822190145161552008),(1930,15385147574503235821645),(1931,1720443784716410942),(1932,1860055373164896318),(1934,8301863583471933505684),(1937,7969961814928219381896),(1938,11363649245956354154516),(1939,15089914069593136472110),(1943,12349390871),(1944,990895282853200005),(1949,2150190453584401461496005454520324),(1950,4612122914324849532953),(1951,17614238560735380151424580822902341649),(1955,11806353092076257017881),(1956,1711436585126027349),(1962,10330568516986596392967),(1966,8296352310013454361379438493581316),(1968,14094852772111974023247),(1975,123314344738325600836091970),(1976,123706333732904),(1977,14020088513049668362285),(1979,1013431426019229760),(1983,247614304797877565876598923268),(1984,3689691126247949647876),(1986,12953329760),(1989,27039040427022260400586103174857123343236390338564),(1991,1711473419906539573),(1994,11363649248705133256724),(2000,106115221520534),(2003,1657386792527716423),(2004,7121289988698641997972),(2005,11363487112520941248532),(2009,1720437186371239983),(2014,119688268305299409180672066),(2020,596755108134178589692453453983),(2022,855785095411523719),(2023,13577312604387119996969),(2033,981897982156013608),(2038,8264952076524132671509),(2040,8855247886883912065045),(2041,8412399899736201928725),(2043,10805780496),(2046,10330320810210796642311),(2049,783720904035393691),(2050,15100813376),(2052,125355131347044),(2053,105014904504479),(2059,106115691282594),(2061,13577312601638340788271),(2065,123707944345664),(2068,1013411081966788743),(2069,1008893737839919200),(2070,15089819494548301324294),(2077,6789217066326187851929),(2079,14094753691269427855407),(2086,136350113390724),(2087,828756900309098646),(2088,3023169),(2090,14094969864054763257903),(2092,13577312605488510509093),(2095,1294388),(2096,15033172020),(2098,9187491959788853706900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c419584f50dfd 0x2992153caf7146a 0x158c25585531f4e 0x191437f85451e92) (w 0x1a8423a85528947 0x1b1403944d98d36 0x13ce3958e8880e7 0x380a039c53500e6)) (q (w 0x2cb415d826d0cda 0x9b626e8da51732 0x1a6c3fd82831e11 0x21e46da8f171c0e) (w 0x22646db8a4710a6 0x2e1c5298891112e 0x191433882730bb6 0x100451642838dce))) (q (q (w 0x254762844f096a 0x224431a833e89ef 0xe145608c930432 0x1b2c363802b11ce) (w 0x1b9c00288e906ae 0x13da290c6c50282 0x176c32288ed0832 0x324433d44f78ce2)) (q (w 0x2541b2853503a2 0x14d431884f70d8e 0x5fc48544f78282 0x14d40e88c91062a) (w 0x148427b800506ca 0x23f227bc6930d8a 0x7446488ab502fe 0x16bc29a89230d26)))) (q (q (q (w 0x8dc27b88db154a 0x1a9c18a417f9246 0x23ba18ac5cd03a2 0x14d40bf831509e6) (w 0x28d470482a682ff 0x86478342a78c8a 0x114a18acac10676 0x72426f85d10eb6)) (q (w 0x11be237890b118a 0x23b46a6893b0d31 0x225c429846f0ce2 0x324c18984cb0ae2) (w 0x21d437380ed0c8a 0x2142237c3850fc6 0x132e1e683ab06ae 0x365c229803508fd))) (q (q (w 0x20ec15184df0126 0x132c0d681af1196 0x1dfc36380ed1222 0x14d423783850fc6) (w 0x173a01ac0050c62 0x3bdc26e826d04aa 0x14d431880050e56 0x1bec2f38b2084ab)) (q (w 0x2a3c51a83310656 0x1b9c076803515ee 0x27a41474035870a 0x15540df82a31076) (w 0x11be1c28a35168a 0xc4c46184df00b1 0x27dc484846f0fc6 0x14d43638255006a))))) (q (q (q (q (w 0x145201ac141070a 0x1cc01a4059825e 0x343a01ac6c502fe 0x381c6a68b870642) (w 0x21745158a35054e 0x2624288841914ca 0x26342ed8645032a 0x26444ca86710d8e)) (q (w 0x5043738005131e 0x13cc49185350d8a 0xa7429a8073006a 0x38540f68314806b) (w 0x18c47438141070a 0xac00289c706ae 0x303449189870d96 0xd429a84f3139a))) (q (q (w 0x12ec72b40358d92 0x191458f8a531122 0x1ce37385db0ce2 0x2e1a0a0ccfd1229) (w 0x241a0caca350956 0x2b4c38e425599fa 0x264c03985610b62 0x191437385db1b56)) (q (w 0x139c77689ca862b 0xc52237c6e70abe 0x7ec3c443158ce2 0x12a223fc2df0c92) (w 0xaca254cd750b46 0xa5410742b38af2 0x13442cb8fe2841f 0x34e429185d90ba6)))) (q (q (q (w 0x132e09288f8852b 0x8a2279c2f71b01 0xa7c2e942298d26 0x72c29a8dc70452) (w 0x134427244f78e5e 0x371c27b85991fc6 0x23e439781cb0a6a 0x14c4237895489ef)) (q (w 0x144ae8a5105ca 0x14865bd8daa8a23 0x258c27b851112b1 0xbc4aa45118452) (w 0x14444b382e50a62 0xee46528c9a8a23 0x246415c837b06a6 0x154645984f712b2))) (q (q (w 0x255a1cdc39b07c5 0x1544015846f19e2 0x144ae81b111f2 0x8a44b184f712b2) (w 0x6b42888c9087c7 0x3d409081fc88df 0x6b42888dcd02ae 0x2a94114896308de)) (q (w 0x23e41f188d70786 0xf8e363895a8243 0x25744af895100e6 0x16342c7855f000a) (w 0x257433886e71502 0x157c1148963000a 0x1d0409084f712b2 0xc545248b8680e7)))))) (q (q (q (q (q (w 0x2c5c4258df28243 0xc56338877d0f0e 0x1ce03986c512cd 0x38a2237c6b91501) (w 0x40c5a044f7824a 0x74c1858e788a23 0x15f428e87da8aa3 0x79621381e48aa7)) (q (w 0x12b22c1c07312c9 0x395447c44ad8aa6 0x16b62d088f88aa7 0x171e32490590bd5) (w 0x17264ae800512c9 0x23e22e6c53512c9 0x43401545278a4e 0x17764a78385021b))) (q (q (w 0x2d0a2f1c59b1c7d 0x136c04f81c11bd6 0x253c0d681b51166 0xdba2f2c12500e6) (w 0x3cf446b85e51d42 0x23e436489550abe 0x259c039894f070a 0x4841f1436f853a)) (q (w 0x144ae895f12a2 0x25542af89630a06 0xdbe364896706de 0x4341f1c5311681) (w 0x22cc6278c268a63 0x17964a8874300da 0x22cc04f81bb17fd 0x3c0c2df84b50172)))) (q (q (q (w 0x257c4a882c90bca 0x44c022846108e2 0x9a22f4c06711f2 0x156436080251432) (w 0x28d43a8832b0662 0x1f843f18a3315ee 0xc643d84269870a 0x212c3ac832b050a)) (q (w 0xb2415485e90bca 0x25741348b5d07a2 0xe140d98461000a 0x257c2388073129e) (w 0x23e4089804512a2 0xc64154824a808b 0x15645ae83d10d82 0x28cc3f4832b17aa))) (q (q (w 0x1df43c28af70ea2 0x92e0d983850efe 0x92c0a380450299 0x38408580fd100e) (w 0x257c4a881b307c6 0x253c238800512ba 0x40c1f1404580e6 0x14c44ab804511ae)) (q (w 0x334a022c36f12ce 0x29441ac88f915de 0x1b2c5e740fd827a 0x157c03980fd11ae) (w 0x3f6022895512ce 0x21040d98bc11b11 0x1cc4a7800d151e 0xe1457643e392ae))))) (q (q (q (q (w 0x406080802b08e3 0x3f407083e311ae 0xdbc02289550abe 0x116039894f12ce) (w 0x253c4b3855f0201 0x3f611180e100e6 0x37c2080c1351be1 0x3f8c2d185130866)) (q (w 0xac47c8101124e 0x235c02289671e7a 0x406039894f01fa 0x147c71785ad1fc5) (w 0x11408089551d3e 0x92c2b087508203 0x254408681358efe 0x253c002895d12be))) (q (q (w 0xf8c4aa85dd12ae 0x2f52111c07301c2 0xca2125c2870db2 0x9e43a4841b004a) (w 0xf441258f0915b6 0xebc2ac856104d2 0x4340c78d83075a 0x53408a81130dce)) (q (w 0x25542ee8223028e 0x257c4a8895707c6 0x6cc070800512ba 0x4020c7c073129e) (w 0x235c0c7850305ca 0x34b207ec96701fa 0x24644938fe31aea 0x11447c8529026e)))) (q (q (q (w 0x2f543fe832a808b 0x4061e683d10552 0x63e37485591729 0xa440da83591aad) (w 0x235c4af89510372 0x2944039894f1e7a 0x1cc4a78f3d11f2 0x259c3648955053a)) (q (w 0x116022895701fa 0x3f632784bd146d 0x256c32286610539 0x1c9c1cf42238d8e) (w 0x9a61ae802a8497 0xaa13cc3a30055 0x286c01542038406 0xb961a6802a850f))) (q (q (w 0xaa1a6c3990055 0x42401543338666 0x3ee07d802a8213 0xaa082c1050055) (w 0x824015435d8daa 0xd2e1a5802a8413 0x8421b3c31f06cd 0xc7c10b4211863e)) (q (w 0xdbe1d2802a842f 0xaa1ccca5b0055 0x329c015439f966e 0xe96671802a8747) (w 0xaa1f1cd590055 0x26b4015443399ce 0x14c6705802a8a3f 0xaa2d6cbc90055))))))) (q (q (q (q (q (q (w 0x20c015411f823e 0x1776780802a8107 0x3fc22f2c31f1fd9 0x2ccc01545e9863e) (w 0x182681d802a8bdf 0xaa305cfc90055 0x3ea401546179af2 0x15de2bb802a8c3b)) (q (w 0xaa18fc31f1d95 0x5f4015461f9d3a 0xa6014802a82fb 0xaa106c20d0055) (w 0x1b045f3402b8736 0xe6e013802509f6 0x18d64e78005138d 0x56c07a807f106d))) (q (q (w 0x36d232bcc9102ae 0x102336c5db0ce2 0x10342474675a0aa 0x7bc198448f813e) (w 0x4cc09688368cf7 0x1a6607486d08d07 0x1baa34dc3c3180d 0xbc4eb46a38fd6)) (q (w 0x13141ca46a78c6a 0x131604380c6872b 0x6bc17386970625 0x2a1c2514697870a) (w 0x38540fd86bb0656 0xe14153887510ba 0x51473a804a8947 0x223c3d88d450f3e)))) (q (q (q (w 0x36fc44e87591462 0x19141e882d30946 0x38540fd85db01da 0xa9c42e877f0fc6) (w 0x96c2ec404b870a 0x34e42918871191e 0xe240fd8e14828b 0xa9e1a5834084b7)) (q (w 0x128e57b8a350a09 0x23da256c01b0959 0x148c3bb851b0882 0xbc0114441895a) (w 0x2bdc5478b5e8047 0x14ac0948154895b 0x3d422f450580fe 0x11f4329451b81fe))) (q (q (w 0x1ac61c286fd1b7e 0x9cc65e82190685 0x125478b46bb8ce2 0x1b2e2af8120892b) (w 0x2bfc48281230cad 0x17864ef83590bc2 0x406a0e5c1cb0c15 0x30c359460b859e)) (q (w 0x337435045d78bae 0x2f432a8c568caf 0x1634557438d871a 0xcb2359ca471466) (w 0x2ea211dc23b1e76 0x7242e846d18a5e 0x24cc44e8bbe8dab 0x259236bc6e70eb2))))) (q (q (q (q (w 0x1b1c4b246d98d92 0x1adc58b8e588db7 0x23e409b83ab18aa 0x1b764ab86710e36) (w 0x253a028c0511dd1 0xebc7d946e18b06 0x26c08481888dc7 0x1c76169869e8e17)) (q (w 0x1c9e41d8ee31915 0x1db435b87f91b69 0x88a3a0cd290e2e 0x258c45982e7035e) (w 0x253c29a83171752 0x4c428c422380e6 0x13fc2398d668263 0x1ae475a8c7e862f))) (q (q (w 0x4ac52746b98ce2 0x1d562bc856d1fc6 0x149c21f8a0d11f1 0x14ac6f584cb02aa) (w 0x10fe2a9875503a2 0x1c0c5ed85e71859 0x132e51a855f070a 0x149e4b286c50089)) (q (w 0x259221fc43f12b2 0x71477c4553808a 0x16740df8a0d0ada 0x1374291891911f2) (w 0xe3a0e2c52712b2 0x1f545b285c71412 0x36143f58873114e 0x2c5c43080ed1896)))) (q (q (q (w 0xd7c2e085bb10ca 0x19c467a89371be6 0x28ac54785db062a 0x318c2e38ada862b) (w 0xaac50485890b1e 0x2c5c52386dd10f2 0x212c41f88450fd6 0x256c2ed895112be)) (q (w 0x2b6a155c6710db6 0xd7e2c785b10e3a 0xd7c3718ca30b7d 0x21cc45385c71412) (w 0x37cc18a8b1710c2 0x28ac1558cf5126e 0x1b644aa895112be 0x19c436d895b0bb6))) (q (q (w 0x210442e8df28557 0x1bc42ed86710556 0x2594002804512ba 0x1b6c4ad895112be) (w 0x25540e289630a06 0x1b8421f88d70db2 0x1140d986e0808b 0x2592022c43f11ae)) (q (w 0x160c4a78dbf053a 0x258c36d895b0c8a 0x88a155c6e7038a 0x144ae8dab0b0a) (w 0x22445238f7112ca 0x258c21f88d70556 0x259c0228959038a 0x155414185c88557)))))) (q (q (q (q (q (w 0x256c4af89670556 0x7144b185030db6 0xa520e2c583129e 0x7142bd87211ee2) (w 0x1164b2804512b2 0x14395862b04d9 0xa56230826c838b 0x71636d86d90389)) (q (w 0x71422e857904d5 0x173426e862b052a 0x1cac0028ea30db6 0x71602286d912ca) (w 0x40b45e885550445 0x23e4210845b037e 0x23b42c885930586 0x25444af85850dce))) (q (q (w 0x253c002895d09ce 0x258c322896500e6 0x8c36d895b038a 0x1b644aa804512ae) (w 0xb7c1bf81948447 0x127c62088a305a6 0x9cc3388aa7186a 0x257c11180230c8a)) (q (w 0x257436d895b12a2 0x2594039894f000a 0x1144ab86d912aa 0x1aea0cac1c512c6) (w 0x235c47c83590246 0x253c0e28963032a 0x2594002807312ba 0x255c01186db12b6)))) (q (q (q (w 0x1ce36c8955008a 0x3a8c039855312b1 0x20aa022c6d9008a 0x2d2c68140738b3e) (w 0x140c57f8aba832b 0x1d242de41298252 0x1e44dd41c5987e 0x31403cc045010a)) (q (w 0x333a042c2c905c6 0x1ba458a40c58432 0x18642708ee48447 0x22b4663891684d7) (w 0x157c31a427391de 0xa562f98005142e 0x1dca155c65d1329 0xb4e0dc8391016a))) (q (q (w 0xb7e45e802f117d 0xc56074806f07a5 0x2bf46368cbd0811 0xb5c11e87f50aba) (w 0xc6c06a84eb075a 0xf341e885bd19ea 0xf4c0358315038a 0x2a6c58587c7162e)) (q (w 0x1e140a38af70fc6 0x7160d983310f9e 0x39bc3ce86a310fd 0x7bc0e2423d85c6) (w 0x1eec55f8f0910b6 0x155c11e84b70b62 0x19c40d982e30aba 0x11bc6d3435f81da))))) (q (q (q (q (w 0x2a3c3c08d66871f 0xe3c37587e30fca 0x10266f084bb096e 0x1c5a211c4230329) (w 0x163c4c2443f95a2 0x112e263844a88c3 0x240a130c2610089 0x73c08f446f8abe)) (q (w 0x47e295826911ee 0x1fc08f822f09ed 0x1784134808b0a56 0x8361a6820c823f) (w 0x47c2f0852b073d 0xd3609585dc823f 0x47a1cfc5670045 0x70c55544eb97d2))) (q (q (w 0xac18044f784d2 0x29840c683eb0e66 0x7a413481c3041a 0x17ba015c4eb0c3a) (w 0xae01584f706d6 0xa642458431014d 0x9c42d681810072 0x9a41ae8af50a62)) (q (w 0x1cca01cc1cf0c3a 0x5c2053c039053a 0x29e08f80a7005e 0x29c01c872f1225) (w 0x3c72053c17d0073 0x147a08fc8310236 0x47c6f181718b96 0xac0e18cff07e2)))) (q (q (q (w 0x9a41ae8039053a 0x57208fc0a70c3a 0x8341d1853d02e2 0xa74015835d023e) (w 0x70c30e81e904d2 0x244a01cc0a70072 0xae01c8dc50056 0xe401581cb20bd)) (q (w 0x84c134861d03d2 0xe630289ce8057 0x112015c22f0055 0x14ec392407d80fa) (w 0x5fc45d8044814f 0x5c612e8044823f 0x5f62d185a11de9 0xf441d682d70f6d))) (q (q (w 0x5fe6058f27079a 0x6a40d280ab0669 0x72e7478906831b 0x413a0f4c0570685) (w 0x304c0f489bb050e 0xd2c09190650aee 0x8bc1e1813d04f6 0x14ec489420da0be)) (q (w 0x3a34483425d8246 0x9a412e808284d3 0x48c093811d11ee 0x20e106834b035a) (w 0x54c01985dd0c11 0x9ec1a581ad020a 0xce04183c3027a 0x54c0f48c131099)))))))) (q (q (q (q (q (q (q (w 0x6b4483834b045e 0x4160198083041a 0x7a12ec34b1d35 0x97413481e91826) (w 0x4140da822f02a6 0x20c106834b035a 0x64c0c040338066 0x2ffa041c09b0746)) (q (w 0x6cc460405780ae 0x6d44724105915a 0xa744784181835e 0xcc83081b30327) (w 0x2b426f8d8083d3 0x413466a8830841b 0x4b409982b7041a 0x20a106c3bf067e))) (q (q (w 0xa7482640838212 0x251a041c2d90106 0x834041894319aa 0x20e0d681e920be) (w 0x2332019c0330325 0x64e01981af053a 0x27c5ff40838106 0x402c1d480550f36)) (q (w 0x138c4a380ab01a6 0xa1c2f789ba841b 0x8341a0825da016 0x251c12e4269928e) (w 0x2ca41cc425d8682 0xd7404e89f9010a 0x19c41a083ab2016 0x5465880ab1406)))) (q (q (q (w 0x251c1348a1304ba 0x20c0c9829d1226 0x1d0a00ac1ad03d2 0x9e4385408389de) (w 0x26ea042c18d0752 0x36c416c870b00ae 0x21c4042879b013e 0x15e27183451636)) (q (w 0x35cc0cb8871030d 0xb6404e830301a6 0x21627183bf2016 0x214385904d00ad) (w 0x365404f879a80af 0x138c16c8601015a 0x413476184f2831b 0x21c43cd8b1b015e))) (q (q (w 0x6120c9c4e30af2 0x15c0cbc16301f6 0x2334042818d0326 0x69c19b81a280af) (w 0xcc0d78056810b 0x251c0d6801505ca 0x27e202bc01505ca 0x284c50b8a030472)) (q (w 0x26ac0438464831b 0x2140b18179018e 0x137c2cf80af00e6 0x664262845e80e7) (w 0x2d4c30f818302c6 0xa7c14785d5013e 0x6b426f880100e6 0xb9402b87351286))))) (q (q (q (q (w 0x23341e18add002a 0xcc0d7801505ca 0x6cc00a82e513da 0x5417289130066) (w 0x18ac348831c802b 0x11744a3872b0d8a 0x140c2668275082e 0x20c426e844107fa)) (q (w 0x1b244a340339bfa 0x1b1c4a3405787fa 0x30c228407387fa 0x1ad421a85d9061a) (w 0x121424380d7006a 0x137429a862b08ba 0x143958073082e 0x20c40198057128e))) (q (q (w 0xff413a826f03fa 0x9d434886aa8067 0xff400288310c56 0x20bc79e829c806b) (w 0x235449080350e3e 0x21341fe81fd01ae 0x20c4269880b0066 0x26ec20b848708ba)) (q (w 0xd606b89ba8067 0xff44a386c90065 0x26ea019c9bb0d8e 0x11202bc82f0d8a) (w 0x13741ca40738c5e 0x30e29581e4810b 0x5f2063c1370d05 0x60408241798b3a)))) (q (q (q (w 0x5f65c18022820b 0x304a0c0c1c70355 0x1a540114183825a 0x6661d980228327) (w 0x320201ec10b0079 0x136c2a8410b8a5e 0x6ae2ba86d0834f 0x8a0f2c8270045)) (q (w 0x3c5401141e99b12 0x9a60e9829a84bb 0x13ca0b9c1730045 0x18dc2e1426f8022) (w 0x9ee31c886c84eb 0x162a147c6371aed 0xe14251429987ea 0xc362c68ed28537))) (q (q (w 0x8a18ec3bd1d05 0x1b9c81f42918522 0xcde0de8a54866b 0x1b7a1cac4e30bad) (w 0xf6c1ad43998366 0xe8e32383b686b7 0x5ea1cdc0eb0735 0xd94022417b8776)) (q (w 0x1121d9c6e506cb 0xbe402243b78c5a 0xbee17d804485f3 0x11217ec2fd0089) (w 0x80c0224205840a 0xbb617680448407 0x112182c3050089 0x18c40224307860e)))))) (q (q (q (q (q (w 0xf3631480448777 0x1121f8c61b0089 0xd5c02243fd8c42 0xd861b0804486af) (w 0x1121a7c34f0089 0xbc402243098612 0x23e047804485e3 0x112049c0930089)) (q (w 0x2240224095812a 0x20604080448113 0x112104c2090089 0xa5c022435586aa) (w 0x89e1138044852f 0x112116c22d0089 0x82c0224207840e 0x23604680448417))) (q (q (w 0x112115c22b0089 0x97c022425984b2 0x8d611b8234808b 0xc42108c2370421) (w 0x8dc187425f846e 0x8de11b8366861f 0x2ea09ac3850269 0x298419b40bb8c6e)) (q (w 0xcde18380448623 0xd9e03980931ab9 0xffc04a8073089d 0x20c409e88d50066) (w 0x26ea1ffc9bb0a76 0xd644dd44178a76 0x20a40c5800c8863 0x1d64554833509ce)))) (q (q (q (w 0x1f8c45188370e02 0x7d42ed889d112e 0x20245a2875d1dd6 0x200c1f986c7070a) (w 0x1b9c1ff82151026 0x1b24405855f107a 0x213409e800511aa 0x105c21886e50e56)) (q (w 0xa7402b89bb1062 0x20c44dd862b1376 0x3cf41c5884c8317 0x35c31585291026) (w 0x2124418805703fa 0x204a1c5c9bb0316 0xe2c1988385006a 0x3b402b81fd03ea))) (q (q (w 0x202201ac18b1092 0x204a01ac0351bfa 0x15c0fe8f3d01ae 0x1b921c5c18b1092) (w 0x1cac29283f386ae 0xedc1c5884d07ff 0xd64dd8831006a 0xe2e01a86c91015)) (q (w 0x105e116834f0679 0xf9c218c2271861 0x4dc1dc8a4d067a 0xe2c4dd4435869e) (w 0xc1c1a783ee889f 0x6bc76f8a9088bb 0x11960fe80d688bf 0x2134242c35719a9))))) (q (q (q (q (w 0x15c23288131e7a 0x21246fd880b1062 0x372c1ca44658316 0x14d42298e6d0892) (w 0x213400f872b09ba 0x18ac4098f3d1066 0x1b1c40481f501ae 0x3b44dd800508ca)) (q (w 0x7f42278dfb1016 0x2124019883100ae 0xce235801f8316 0x26c18481d51985) (w 0x62e1a7833680af 0x5c419f8205202d 0x10e428a41fd869e 0x104c4d48d010a32))) (q (q (w 0x2a102c5f1081a 0x53418d8047004a 0x3b466883310656 0x1e1c017837b06de) (w 0x35c4c843378eb2 0x1b144cc436f9416 0x1af44a9439581ae 0x7d446f84f90d82)) (q (w 0x23a410a898e8873 0xbc413f444f800a 0x157c381446585fa 0x3b5c2178dd888d7) (w 0x14ac0958159085f 0x178a243c355012a 0x1674481448b8a4a 0x49c01944a39382)))) (q (q (q (w 0xca262cf1302b6 0x183a02ac4c500aa 0xca266c22d1e5e 0x21ec71b84e381ea) (w 0x4ac1a881cf18ea 0x5ee322817a89d7 0x56c0ab8e2509c5 0x13ce43d84e38256)) (q (w 0x13de071831b0659 0x1aba28cce1b1c31 0x2b8428b446588ca 0x12e706804a8a3f) (w 0x2c5c52386b91101 0x161410c85fe8a4f 0x2c5c5238cbf19be 0x27f410845318ce2))) (q (q (w 0xbe40fe82168a7b 0xff4116804502e2 0x10343118eac83fb 0x2bc46b7854e842f) (w 0x1e8c122454f948e 0x5e449386028aa3 0x5e6206841308c6 0x8d2231c54f0fc1)) (q (w 0x67c06942bd857a 0x2c142a8419fa016 0xbf617e82608a9f 0x58c0b28a830065) (w 0x29a2a8c1a50352 0x47401940a786b2 0x19c436b411d824e 0x29e05389ec824f))))))) (q (q (q (q (q (q (w 0x154e11683f10089 0xb3c5d782af1701 0x159e1c08b6c855f 0x126628584990a11) (w 0x192c4bd842508b5 0x11f413a44258a92 0x15b611583428a17 0x1e5a2bbca110661)) (q (w 0x1bcc719831b1e76 0x381c27c86510ab6 0x1f3c58b88551616 0x100c20287c70f9a) (w 0x176c0fa8b030662 0x3d522c1c02309ce 0x162e08a84210e7a 0x17aa2cfc5190065))) (q (q (w 0x194462d865103f6 0x8ac0c541fb8712 0x16a22d6c08100e6 0xbc434845a980e6) (w 0xbc603985a90d56 0x363a2d4c043130d 0x4c01945c383ae 0x3c3a009c01d0032)) (q (w 0x122400940198a5e 0x148c69c840f0bb2 0x1f4044801e803b 0x8ac09c8342803f) (w 0x26cc22d407d852e 0x103e20f85f88273 0x23ca20fc0af0025 0xb9c48b40438086)))) (q (q (q (w 0x159c13a829a85cf 0xd5464884c48913 0x131629b81d1012a 0x136217ec20305f9) (w 0x103a2e3c55b0dee 0x221435b8f810ce6 0x88c37f86fd0c96 0x103e51a855f17b6)) (q (w 0x1122e4c3051d51 0xc1404985c90862 0xbb459d4431869e 0x23921f7c1d707de) (w 0x2142ec45cb814e 0x57408d801e8b9b 0x27417d80cc8237 0x110c77d42fb8376))) (q (q (w 0x21c03d80350262 0x1ee0e68dae806b 0x8d202ac87b00a9 0x4ac153405b80b6) (w 0x4c623d8274810f 0x4c20e6c02b11cd 0x157c2358bdb1a86 0x34ba098c385146a)) (q (w 0x7344c642758702 0xa9e3a38210839b 0x6c00880170065 0xf3410582608023) (w 0x107c0654017811a 0xc2400dc1bb1cf6 0x6c2678012883f 0x292221c3091cf6))))) (q (q (q (q (w 0x81c13045d78802 0x9860b282d2840f 0x4a118c0110461 0x6842d181771cba) (w 0xe9c1df80ad1b92 0x2dbc0dd8137072e 0x168c12741778022 0x4dc26780af01a6)) (q (w 0x34ca127c0110376 0x163c2d982d382fe 0x1ec0e0851a874f 0x5dc009809f09b6) (w 0x1ee0088b6f049e 0x93c03d85810025 0x5941c8407b96de 0x2dbc4a0819b0026))) (q (q (w 0x66e00881bd0742 0x12720e0c3190691 0x414417343498cee 0x12dc09c449d943a) (w 0x43c08b8e77157e 0x8c450141178382 0x1a8434f86430ce2 0x1bac09c87e710f2)) (q (w 0x4dc08b858f0b62 0x1b144dc873b1226 0x16bc1e185550382 0x140c253855d0aae) (w 0xd22118c1b301da 0x24ac38787bb0c86 0x16fc42587eb066e 0x27e219bc9b90366)))) (q (q (q (w 0x2bdc6808f950cca 0x24ac14087e31b92 0x12fc3dd8adb119a 0x26e428184a7096e) (w 0x4e412643498022 0xd2419b858f0dd6 0x1b144dc873b1226 0x155411883ad075e)) (q (w 0x15742ab85af0786 0x6cc0768503094e 0x1b1424388f08463 0x284a118c231049b) (w 0x56a118c2310d8a 0x11b2243c1b9024a 0x1d645ea44b7805a 0x1fa408044cf8fd6))) (q (q (w 0x4063bf878515ee 0x244c0478b6f0885 0x23c40d681b5119a 0x3e5425b408f8366) (w 0x110e57b8aeb0662 0x6e2d5801b1199 0x1f8c1e88db90592 0x34cc56d8f270886)) (q (w 0x26e4505855d0aae 0x352a25bcd4101da 0x212c43288ab1ad6 0x233417d83e489b7) (w 0x280c25c822d0b56 0x163c42584db0b7e 0x33c01943e58022 0x35b43a581190456)))))) (q (q (q (q (q (w 0x5346688f09008e 0x1d1c1f28787099e 0x12dc24888a10cbe 0x244c09b8b6f1a82) (w 0x140c1d583ad075e 0x23c12680ed1416 0x12de11885550d8a 0x2b6c79384430f91)) (q (w 0x7042ae85571a66 0x12e43378e768a37 0xf3c16482e90d5e 0x22841f2865f0fd6) (w 0x1a4c09b8b6f1a82 0x163c2488073011e 0xe0c3b687c11226 0x282c28d858f021e))) (q (q (w 0x3b425b81c11372 0x8c4362808f049a 0xb24168801a85d3 0x197c3a3401b9a82) (w 0x10042268d7515c2 0x46419780cf09f6 0x53403380470736 0x1f9457b8a8f0f02)) (q (w 0x6c7a383990fc6 0x282c2818b6f1a82 0x440768073011e 0x1554699877b1226) (w 0x9344dc8a0b0aba 0x244c5b7801a849b 0x9342c78681157e 0x1b1404784b705d2)))) (q (q (q (w 0x107c466401b8462 0x1a72047cd410b56 0x19e443c83971626 0x146c09c87e7054a) (w 0x7042c785b10dd6 0x15742ab8555022e 0x6c3bc41c18022 0x27d4019401b8d8a)) (q (w 0x147470c87770463 0x157c4e785551226 0xfca126c01b142e 0xb461dd85290e72) (w 0x6c12685af0786 0x16141d5813e85d3 0xd5c09b85150682 0x121a197c9030a52))) (q (q (w 0xcbc4708365012a 0x157c29486c91206 0x2cb4232432f849a 0xef480584d30cc6) (w 0x249c1a08013077e 0xd5c09b85171c5e 0x4429483b7000a 0xba419789150733)) (q (w 0x147a00dc01b049a 0x93648989a913ea 0x444e7851d1c32 0xcbe6c589cc85d3) (w 0xef6452885f1cb1 0x176c146815118da 0x29415343e58dce 0x10340ef865b054f))))) (q (q (q (q (w 0x134c1f289c5083f 0x4fc00983ab075a 0x4dc0d985850b46 0xb8433043e59336) (w 0x131c3a388bd0c86 0x144c0198d751b32 0x18ac1f28d1700b2 0x240c09b8927065e)) (q (w 0x6cc29486c90c6a 0x157c2b0855905d2 0x16600885550036 0xba402c86c90071) (w 0x285a01cc5550abe 0xba601c80598d9e 0xeb41d783491225 0x155439d8117066e))) (q (q (w 0x26e450585af0786 0x155c0d98039142e 0xba44e780ed0aba 0x1c4c11e41179426) (w 0x16bc1e1873b0382 0x284c2ae89b91416 0x3b40d981170b62 0xe450b82e9139e)) (q (w 0x58c01941178036 0x27c06c8747030e 0x2dbc0dd88a10cbe 0x233448981c189c2) (w 0x7d43438833072e 0x3b46f28d5b064a 0x3cfa11ec0110c32 0x1c641c18d91075e)))) (q (q (q (w 0xb8403280711a1a 0xcbe0fa80ed0366 0x273c08b823d1405 0x6c01c8a1705d2) (w 0x93c0e0423d8aaa 0xcbc0e288cd06f6 0x26e448980ed03ea 0xa9c0ef432f9416)) (q (w 0xcbc6f242a7881a 0x8f42ab855d0aaa 0xe450b82e9139e 0x1dba08bc1170036) (w 0x3c24035823b0152 0x24f46368d6115b6 0x16e47d58c3f029a 0x34cc57b87810ed2))) (q (q (w 0x36143f087e30fca 0x6c08b83a70b1e 0x155c0d989b91416 0xba44e780ed0aba) (w 0x1644e740a9847a 0x3eac32b40598072 0x1f8c3f38af710f2 0x494551411785c6)) (q (w 0x2a4478852b1226 0x1eac7c5423d9406 0x222c42c838306fa 0xfa2174c2e316e6) (w 0x244c0dc81250306 0x2a4478852b01c2 0x21e43398e6e865f 0x145a08bc7e7022e))))))))) (q (q (q (q (q (q (q (q (w 0xa240f3885d1a0a 0xcbc48981250e76 0xf0c2aa8a130a56 0xe450b801b0b5e) (w 0xca0f3c0a911e2 0x4942828e230306 0x38457f89130372 0xa2605488f10a06)) (q (w 0x6441d582191a21 0x2a7c0bf432f957e 0x19f46368d331f2a 0xca19bc55d0aae) (w 0xcbc2c286ef0252 0x6d41708719066e 0xa9c4fc807b119a 0x35040098e230cbe))) (q (q (w 0x2dbc0dc81250186 0x140c1448aff1226 0x26e4505801b0aaa 0x2a44788039142e) (w 0x1660f3823d00b2 0x1ee296835909e5 0x1401c86c51409 0x12a400940a980b2)) (q (w 0x30e0088b6f0cca 0xe4092c6c503b9 0x19cc34f412980b2 0xba46e085b7100a) (w 0x21d45f18cd9043e 0x2dcc42c8a2b0f56 0x3bc073855d0aae 0xb8c07680f909ea)))) (q (q (q (w 0x1ee095807a83bb 0x3fcc48481e78372 0x34ca0eec1dd0d8e 0x2a6c0d6817f1af6) (w 0x215c03d87eb162e 0x13d45b98859109e 0x281c07688ef01f2 0x8f436389f6847b)) (q (w 0x2b3c77e41dd83ba 0x21fc4398759148e 0x8f66c28c4b1cde 0x8f41fc83f51605) (w 0x64410e87b50f6e 0x7d42ed871908fe 0x1e4411ec2e30ce2 0x15740ee8503094e))) (q (q (w 0x17b472c42898aae 0xeac58b8a47074e 0x12fc24e8873022e 0x14a406188ad04e6) (w 0x19c447388d1026e 0xa242ab855d047a 0x77428184a706be 0x1ec3639008822f)) (q (w 0x140c253823d022e 0x45e2ab855d03ba 0x2458088191d2d 0x45c1fc8003000e) (w 0x155c28184a7047a 0x2b6a001c1dd0aba 0x8ec10e875909b6 0x7d40fb8d690322))))) (q (q (q (q (w 0x2a1452c400798da 0x35841b683c51b0a 0xdf463680070596 0x7d40d981c50706) (w 0x26386807a800f 0x155c003811791de 0x281c4da81dd0aba 0x14a406141c58006)) (q (w 0x1fa426d82d28187 0x7de0d987850f0e 0x7dc3e980c31195 0x4dc4da8a071222) (w 0x7144fb81171222 0x4a40ee8003142a 0x2a402c80390036 0x93c10b80128007))) (q (q (w 0x1f4c0a688cf00ce 0x124420f80128187 0xe9c2df8adb096a 0x212c2dc8fab1816) (w 0x1e143c38af70fd2 0x4dc49380c30efe 0x155c2aa891505de 0xc7c50789bd0aba)) (q (w 0x1b1447981b313f6 0x387436087368187 0x1c479411783ea 0x1b144de8a0f063e) (w 0x15742ab86930186 0x1b1460d807a8187 0x2a400181290186 0xe00d803900b2)))) (q (q (q (w 0x240a00dc72b095d 0x127c485403989ca 0x16141c284a51222 0x2a604285d080b3) (w 0x6fc061c137124e 0x149428184a31206 0xc2aa86c91386 0x716587807a8253)) (q (w 0x35b20eecbf11b75 0x8d40198efb033e 0x27c6cc80d91b62 0x138412781bb0026) (w 0x77449e419f8022 0x4dc493819e83bb 0x241c0cfc62b000a 0x1ab41c281dd1182))) (q (q (w 0x7de29488e50bca 0x7dc483839913d5 0x1b1c4f141f793d6 0x9ce3568e0d0477) (w 0xd5c09b86bb0475 0x241c00289e50d5a 0x4a436281f704e6 0x79c48341f78006)) (q (w 0x23420f3c00303ee 0xe1425281f500c6 0x135c15985cf09ca 0x122c395801b0026) (w 0x14942aa85030d8e 0x167429280c28037 0x1945d488ca80c7 0xe140fa8e0d11de)))))) (q (q (q (q (q (w 0x18e0df806280cb 0x22ac326821f0c29 0x36ac61a854f075e 0x244447f82e31a3e) (w 0x2d22061c38501da 0x30c313840d010a 0x4c48588d1121a 0x142c2859b0b2e)) (q (w 0x104c67b40c38a4a 0x1f8c1c58af7146a 0x15ac1e88efb1b5a 0x3b45d4862715b2) (w 0x30c292838511a2 0x19448440c380c6 0x1428180c300b2 0x155400d80630a4a))) (q (q (w 0x4a400186c50d5a 0x74403d401b83ce 0xfca00dc1e70036 0x16629283b70e56) (w 0x125419d83c90095 0x23441c288ff1212 0x242c48884a70d8e 0x164002850300c6)) (q (w 0xd9404a8f228097 0x149400d804b03a2 0x4a436286ad03ce 0x3c9200dc0030aaa) (w 0x2dbc054404b80ee 0x166489859d037e 0x6c2aa800313da 0x6c00189ed0a46)))) (q (q (q (w 0x6fc26e8a0c80cb 0x6c00189ed0aaa 0x51203bc01b1226 0x1dc39a8913037e) (w 0x19400189ed0786 0x1bc41ca40038036 0x261a00dc6930006 0xc032c6c90452)) (q (w 0x262c2af899880ef 0x30e1b086e48153 0x6c03b80d70151 0x261a00dc6930006) (w 0x19c421f40778152 0xc36480768253 0x28542af89cc80ef 0x7de237891483cf))) (q (q (w 0x9ce502855f138d 0xcf415f805b0351 0x7dc1dc8137037a 0x8e44e2405b8b0a) (w 0x16c36381410abe 0x16e002827306a6 0x31211ccb0d11c1 0xc1421880450756)) (q (w 0x5ba022c0110126 0x19140ca8cbd0702 0x2efc36389c51a46 0x228c4528a3510be) (w 0x504373855f1b56 0x79c00282730ce2 0x2eda062c503094e 0x6f421a82bf05f2))))) (q (q (q (q (w 0x3142c281f7026e 0x79c02d801106c2 0x3161c4867a80b7 0x19345df82851125) (w 0x1b2402d825482df 0x6e00d86c500ee 0x16e29483bb0dc9 0x1de5308d010aa1)) (q (w 0x7de489834f19dd 0x9ce00d8003132e 0x2e2203bc09d00ed 0x2c5c6a38db508da) (w 0x21d44398787151e 0xa163388ec710fe 0x280c76d84b10d15 0x282c28185df050a))) (q (q (w 0x2a142ca131372 0x1d646688e2109ee 0x101443287870f56 0x7d407681170cda) (w 0x280c2168ac88513 0x6a414289f90512 0x1fdc0de83b9026e 0x16cc2c78d871226)) (q (w 0x282c28185850b62 0x15742ab86f11372 0x265c4e788f101da 0x27b43678a1304e6) (w 0x2282142c01b0006 0xee409b8d0115f2 0x35fa144c1d316de 0x27c672818702c6)))) (q (q (q (w 0xe841dc8289194a 0x27e26a88cd03a6 0x1e9c46689130512 0x15545098273050a) (w 0x23c40768003132e 0x6c4f686cf139e 0x92c1d08310830f 0x61c64389130022)) (q (w 0xc00d89970aaa 0x17602e8ac8830f 0x172125c51d1c31 0x92c4d480330772) (w 0x265c2af89cf037a 0xf202ec5550006 0xf62d085a30a3a 0xf4019851d1a55))) (q (q (w 0x285c2af89cf00ba 0x27d400d89ed030e 0x61c50b855f139e 0x6c489801b13da) (w 0x39544a287268037 0x75c2aa89130a46 0x34dc00d8003132e 0x19e45a7403d8036)) (q (w 0x6241ed834080bb 0xf847d040318062 0x175401880cd05fe 0x3a0204dc09b03ae) (w 0x1cc42aa852309ba 0x6c0018997007a 0x242c6578908807b 0xbe480b41879222))))))) (q (q (q (q (q (q (w 0x16a125c01118f6 0x2c9202dc72f06c2 0x9ce4e68ca91996 0x75c2ec8c8f0109) (w 0x155401e85250e5e 0x18c47e42858036 0x6c01e8003050a 0x115c123401b8aaa)) (q (w 0x120c35582c90c86 0x143c68d403d83ea 0x2bfc27540639c06 0xc4cb801b0a06) (w 0x91c60e807a848f 0x2ba2001c0030036 0x15bc009401b85f2 0x400c01b407b8afa))) (q (q (w 0xe243d840378022 0x109c22542478702 0x1464046841108ce 0x2a6c37585ba850b) (w 0x227444d84bb0fd6 0xe143228703146e 0x1b3c3698a1713f2 0x6cc4dc8a0b0006)) (q (w 0xa9e4f689971426 0x24ac49b8d850b75 0x1e143c387e91096 0x2a3c4208a568597) (w 0x46400080d500ea 0x602387630e96 0x2bdc547839b1539 0x11c000892b0fc6)))) (q (q (q (w 0x6cc165814d19a2 0x2a3c54e400181da 0x273a023c8410e52 0x140c50982a70002) (w 0x265c4dc8a0b0006 0x64f688f103ee 0x4428e82850499 0x36141338bea80eb)) (q (w 0x170467a846108e6 0x2f542dc84ff0b76 0x2bdc54787e91096 0x6cc3bf87850f0e) (w 0x36145f5411981da 0x12f405c87eb099e 0x3542dd85c11042 0x1a4036800b008e))) (q (q (w 0x23c08c8cd1029a 0x282c001850316de 0x3b434981b31372 0x273c4898f3d142e) (w 0x23c4000899700ea 0x3552000c1f713da 0x280c0708cfb1682 0x140c5c381210fa2)) (q (w 0x14744dc8a0b0006 0x285c36989f90c8a 0x1b4c4fc81f50d9e 0x2e509800113da) (w 0x2bdc54787cb1df9 0xc5c52f8742808f 0x1704035858f1b0e 0x351c0a689370b76))))) (q (q (q (q (w 0x3b4256877f1082 0xa242c0809e80eb 0x3b420a8913119a 0x27b45098003139e) (w 0x23c400089970016 0x27e43228438813f 0x269476d82348173 0xbcc05780ab0d1e)) (q (w 0x4dc1dc83ed1cca 0x2e4489801103a6 0x285c39982b906f6 0x3b420a88cd013e) (w 0x27b45098003139e 0x23c400089970016 0x274162830e813f 0x12cc2a581a90196))) (q (q (w 0x34046ba80af0992 0x2ae00881bb1142 0x1c3c4fc86430871 0x2aa05cc5810cca) (w 0x19c05c891316de 0x33440a6837b0222 0x282c39d82cb00ea 0x3cf450b83c31372)) (q (w 0x6cc0768415119a 0x40018a1313da 0x27c478800b139e 0x1ddc6ce859e8017) (w 0x244c03ac51d13ea 0xee409b819a813f 0x11cc2c7828e8157 0x1be46c485c119ea)))) (q (q (q (w 0x2a3c51a884b09fe 0x2e6373877f0f0e 0x69c0668d0b00ed 0x233403384e10616) (w 0x33443e9814d0222 0x1de00881bd01da 0x1dc3bf80470171 0x3b434989b90006)) (q (w 0xed203bc2b90712 0x13fc37c86c10d32 0x2bdc5478a3509f2 0xaa438d40b981da) (w 0x9ac11f866f05d6 0x8d403381ed0422 0x2b40d381df0432 0x6842c28d01134a))) (q (q (w 0x1e9445183b91916 0x282c00189f90172 0x285c373869311e2 0x6f468581810156) (w 0xc2c6bf812f02c6 0x2b646684e1132e 0x86403385fd047d 0x161468089a5034e)) (q (w 0x11c3d288a31916 0x35fc0b180ad03ea 0x6c446684e10616 0xae41c0838900ee) (w 0x282c00180ab142e 0x27b400586930002 0x23c404f89cf01da 0x2e6c05c4077932e)))))) (q (q (q (q (q (w 0x244a055c0ed151e 0x2d9c0e0407780ee 0x23340bb80ad849e 0x7b410240b983ba) (w 0x2a3c27c86c117ce 0x32e076800315ee 0x1dfc3e980ad1199 0x3cf450b80b906f6)) (q (w 0x196406540ad81da 0x2b402389f90c46 0xc79e8a1701da 0x27c4e780771226) (w 0x44f688f10016 0x293c71c88a08003 0x83c335400b8a46 0x82c1e680170be2))) (q (q (w 0x4413f40778826 0x2b60088a60813f 0xb6205cc0111745 0x4461840cb8022) (w 0x3560088c7a819b 0x326a097c0110601 0x4480b41778022 0x66e008900a8303)) (q (w 0x2eda0d0c0110875 0x441d441a78022 0x70600883768377 0xbda0e9c01104d1) (w 0x445d941ed8022 0x816008835a83ef 0x37a05fc011017d 0x4457040df8022)))) (q (q (q (w 0x5e600881788417 0x10c2108c01107dd 0x4459d42198022 0x93e00885c2849b) (w 0x3b8a008c01103f9 0x4dc68b883b149e 0x75c291859d1916 0x7f64cb80011226)) (q (w 0x7f439881d70289 0x2cfa0fec001132e 0x15ec02c42698dce 0x51202cc0010a46) (w 0xc4c46681d50e6a 0x285c1c287510fc6 0xf0c0018a1300b2 0x11044e780ed03fa))) (q (q (w 0x2a02cc8f10002 0x244c2ce8e67026e 0x4291805909ba 0x14c443982e68003) (w 0xf34103400b8ce2 0x5165728b1c80b3 0x85c0ef808b0a79 0x2b41f541d58c46)) (q (w 0x55c07a801e83bf 0x60c4dd401f82b6 0x55203fc07f029e 0x388c271807f085e) (w 0x4095852b0372 0xbe40ef40019226 0x102203fc0b9037a 0x53e07681b305c6))))) (q (q (q (q (w 0x55e0eb824b0421 0x27120adc463079d 0x239a0efc9c90242 0x149c44841fd8242) (w 0x81e37385db170e 0x85e0028cfd1215 0x1b2a0efc99b03bd 0x129c67e890911fe)) (q (w 0x85c0a081df0a06 0x1b1436485030d8e 0x92e36282d0842f 0x85e125821704a9) (w 0x2e1c4488d150a61 0x263c1ab86c7131a 0x16bc36286ad00b6 0x16e2948005042e))) (q (q (w 0xb4410bc6c50001 0xc000805b0786 0x9ae0498b7884ab 0x144e382831819) (w 0x1b1c461427f894e 0x100413588c50506 0x3b419586c109fa 0x1fac25380050626)) (q (w 0x225c554889d0eb2 0x16bc3568385168a 0x239a135c3bb0d8a 0x9fa141c11f0d8e) (w 0x1b142d786ad04d6 0x1ab41c2828304d7 0x9542d784410d8a 0x14a4001850300b6)))) (q (q (q (w 0x35c125405b8002 0x2442125c00100b6 0x402d824b1d22 0x3b436489c680b7) (w 0x27c40fa8645058e 0x1b1450286c70dce 0x27ea125c005089e 0x19a43a042558d8a)) (q (w 0x34540588e590756 0x10e442e88a30c92 0x140c2538987008e 0x502058c5db0ce2) (w 0x95412580b10d8a 0x2c40768c968163 0x2c617a86c90d8e 0x3b40f58cfd1211))) (q (q (w 0x1b9c363848103be 0x1bc417a824b0a06 0x7f2058c0b10d92 0x3e436288f30d8e) (w 0x92c0588503094e 0x1b1435640b185ea 0x3b40f541418162 0x1b1c4e389f103bf)) (q (w 0x7f600289e50882 0x75c647829f0b99 0x7ac4f1872f0d9a 0x75c72441eb8a52) (w 0x3b44e189c50497 0x7ae373835303d6 0x7ac4c381df1319 0xbd40fe86c70d92)))))))) (q (q (q (q (q (q (w 0x50605881410dce 0x10c473814312d9 0x23a446d88e50d8e 0xc17a80b10282) (w 0x10e02d8001000a 0x2c65238eb51ce5 0x1fac54d817f1631 0x1c4472c886510c6)) (q (w 0x19c420e814e8283 0x1adc37681408287 0xb8c0ad83ab0ce2 0x271c07680468283) (w 0x27c40d980490d92 0x140c253800511d2 0x53e36489c48093 0x5041d583bd0e29))) (q (q (w 0x240c6c28137157e 0x8743da86c91336 0x1e2423f81910c8e 0x53c0fa85db0e32) (w 0x19c429481b30286 0x1bb4211414185c6 0x37046c2823d08b2 0x1ec43da88e10ff2)) (q (w 0x87410f86c90eda 0x1e2423f81910c8e 0x3e447381f50e32 0x1b1c02486710282) (w 0x12628184a705c6 0x1a0a0c0751221 0x11c23d884119ea 0x1bc42f48439022e)))) (q (q (q (w 0x27dc0a082ab139a 0x28044da81b30d8e 0x14001804911de 0x140c000805b094e) (w 0x2242003c0430786 0x27c45a289090162 0x1ab470683850dce 0x1400186c7042e)) (q (w 0x1c000805b0a52 0xd422940498086 0x232c2ce817909be 0x1d443f18dbb1222) (w 0x189c36286ad070a 0x27ac22089cd0a52 0x1ab41c28268806b 0xd44fb81f50d8a))) (q (q (w 0x27ac22089cd0bd2 0x10c001804911de 0x1e003800100b6 0x191419183210fa1) (w 0x26341038b87023e 0x262a01ac2f5089e 0x1b144cc80350242 0x14a428186c7131a)) (q (w 0x4f422782f501f2 0x242a01ac2151322 0x141ac81e10372 0x4ac0058ff68087) (w 0x10c294835903c2 0x400381c5006a 0x400380090006 0x2618181ba800f))))) (q (q (q (q (w 0x2ef41db83ff1385 0x271c79e8a048017 0x35c1cc88fc806b 0x10e00080070d26) (w 0x1dfc0cf87d3116d 0x14a42ef80ab0093 0xae41c480d701da 0x12202dc693072a)) (q (w 0x23f402d898d008e 0x10c364898701da 0x1a4c06b85290006 0x72021c001000e) (w 0x9b426e82f12046 0x18ac36386c50e56 0x35c22080050a52 0xd1200ec6cd0d26))) (q (q (w 0xb0416282bb00c6 0x385c038803d0d22 0x741598579116e 0x263413680ed0d9a) (w 0x1374363872b130e 0x14021898b0882 0x35c294862b0d8a 0x7600080070d26)) (q (w 0xf648a8f3d1205 0x10e36286c90732 0x10c35686c90015 0x4643e9400b8d8a) (w 0x274418f819f119e 0x2c2948693137a 0x1b243628503094e 0x36ec0cf88bc8087)))) (q (q (q (w 0xe145a2889d0fd6 0x2c29480431e7a 0x1b14364803d0d92 0x110403a8906807b) (w 0x11e5de89c28087 0x1fac6dd82b3115d 0xe142948b45113a 0x1cac1368e910e56)) (q (w 0x1ab402180470d8e 0xc00e800b007a 0x14a431586c5000a 0x22b2005c001000e) (w 0x23441cc890f033e 0x1bf444e87eb0a52 0x1b1447986e7070a 0x7634980d711b6))) (q (q (w 0x744728e9111a1 0x400380030016 0x3d407f820a8007 0x14b40958c2302b2) (w 0xd0a005c365012a 0x27fc66d8c0f057a 0x2c002812b06b2 0x600080070006)) (q (w 0xe03f80bf0421 0x16342ac85610de9 0x2dfc50c40078dce 0x277c1128a168017) (w 0x7fc3a6401d8002 0x312c3c38a2b07ba 0x22ac45184210b6e 0x31540ca85db1c02)))))) (q (q (q (q (w 0x1b9c50589b91406 0x44ef85590b1a 0x393c2d5403d8c8a 0xd3c2668011107e) (w 0x5cc4e786d30b1a 0xf4021c00113be 0x5cc4e786d313f2 0xf6509800113be)) (q (w 0x28d452388790ce9 0x1b9c3bf877d0f06 0x314411085fa8093 0x1e7c0208891162e) (w 0xab478c405b900a 0xb5426c887710e6 0x1b9c02d826504c6 0x18e2ad85630ce2))) (q (q (w 0x4134268840d0145 0xf9c17c81a7006e 0xc6456d82a5019a 0x190c37b864d1c66) (w 0x3b4373855500c6 0x16141a781d709ce 0x244c1dc8219119a 0x1b4c4e785630ab6)) (q (w 0x26e4505800113be 0x5bc56d4037879a 0x10444e87590ace 0x13ec016820080eb) (w 0x21d43ac8a8f065a 0x98c16a84d910fe 0x20143cc807504ca 0xd02051c5630ab6)))) (q (q (q (w 0x13ec2368021209a 0x1bdc19587cf1616 0x233401b86bf0146 0x1b9c48983b90432) (w 0x139c07683cd0ce2 0x273c2b1855b069e 0x44ef85df0da6 0x171a01bc9b91416)) (q (w 0x53419881b705aa 0x2b6c23683c7005a 0x2efc2b384fb09de 0x1f1c40b887316c2) (w 0x199c45288910efa 0x1b9c01b8dab0c7e 0x1e4c27380ed13da 0x158c2ad834f0f72))) (q (q (w 0x277c2ef86d3139e 0x265c4dc8a0b0002 0x159c1d88f16806f 0x22744488759148e) (w 0x1ee43ec86e70082 0x41340b28f308147 0xf9c17c81a7013e 0x2ae1dc834f019a)) (q (w 0xbb415f80172099 0xd3c2c289130156 0x106c2c9863e802f 0x273c27380370157) (w 0x1b9c00089df0da6 0x6f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,9445746381770670202920),(2,2040039),(3,1393950400484740329234297555384014818691612713),(4,8892330539962730725521),(5,15827770339336567537743),(6,1531277205459083284),(7,123709890871429),(8,69823878667338338674319400),(9,14631420108),(10,4362502177),(11,74961850415790799438209064),(12,1153045214564884640),(13,7121271972100773691432),(14,16644014133),(15,65288783381669163634696232),(17,8322211925),(20,138546787024920),(21,12953264180),(23,16979255381),(24,5213124020093446146087679652077701),(25,9798992004),(26,623991300856338407472222347289),(27,337598159672531305011248829793754960691225),(28,77379554463063518184317012),(29,1540284404982276118),(30,5030631851259754166995449668763673),(31,8892344071105664983173),(32,4237311749177297981555786200275051154778791982),(33,614088082072583533724455731225),(34,4705996928518289462159580687220776),(35,554661215280408353074579939353),(36,46691668932952720281289863992619581493),(37,2854823456165807501546612201758653149136363540),(38,28412155116929533650272276),(40,32039153918680209994088487),(41,8892344074404737065119),(42,65289004850688287699026066),(43,8892344033167883149352),(44,8449437544859045003304),(45,51428144560351732327682662807457202673526596355750091462810075161),(46,2535581008456939921866618655162412),(47,42540184500293999265374862395813830681),(48,382845004546236437),(49,766332336937991977590146027720742804329187166949925396497),(50,136905371582528),(57,16175145000),(58,11419342040930698340446857199526224666447919300628),(59,76171182104313495794262056),(60,1116972981668618280),(61,14832804046),(62,118206560108584),(63,9445602263833815277608),(64,9195020328),(65,983027757818548724374880436228),(66,15101280465),(67,118210251923508),(68,84121834528808),(70,9195003944),(71,9150670547927571955728),(73,9731907624),(74,10268778536),(75,529896369865665727575628357657),(76,18777495625971922452900379875065798681),(77,4564091872697663347868646287483013),(79,12483674284),(81,11419241680770992898774392835223278550844461924372),(82,8892321549808993599661),(83,15033639008),(84,9298167925025503092800),(85,4501514517373711433807),(86,106115691282591),(90,113260906021007),(92,1153027619828400287),(93,519972228317351984283084773371408185507884),(94,1012719580152844817852717539348),(96,8080633274370245255316),(97,9445854489604351598632),(98,11363757328498583478292),(99,87421308928086),(100,63477573692331231921579323170702901324),(101,12685000756),(102,12953559214),(105,8892267487368991350926),(106,1153027619828400288),(107,16711688304),(108,112710613344391),(109,127006546526383),(111,1121528811319918751),(120,15101239429),(121,2535563671855190409825249164050436),(123,8560262142083845914759),(124,548888),(125,10000425012),(126,309515538777373061912037949457),(128,382494994515688989014953727337641728540692),(130,1008889889078911009),(132,10000310324),(133,1153045213960839328),(134,14295408692),(135,28412155116929533650141204),(141,4381456084686117369848141829283880),(142,10268893316),(146,16711123028),(147,51343966918199321262849399550065999925),(148,4501514520123564228670),(151,132504104681649),(152,69288544858817991858380675735959748652),(154,382498151756759435198178190410558245904404),(156,2292174755704676234238833057022001),(157,33854018585804027585839148),(159,37782510954681564624494617),(162,1720476222792384563),(168,7748182557097831983063236356874284),(171,1153045212618489896),(176,8377333391694153308158770339282963),(180,114860939934234693262360653),(181,7748727286984035891006530724184140),(182,60147527905544420282515464),(184,8560118003803140194344),(185,4169401057656674099225),(187,58337681405932864185557137),(189,1032507282617142326724179435561),(190,436896998315573313),(192,12953575596),(193,10671521939),(195,5192891139275331823497130900963453),(197,8892375584755567099944),(198,76171477301772567651794985),(199,4612122919274396745760),(201,12544222867120810532889),(202,4501514517374651056198),(203,8117414157133750100020),(204,436896998315261972),(205,12819202207),(206,1139533865390080096),(208,132506252222648),(211,8191138089630942093462),(213,123709958037649),(221,999893685947777169),(224,596755108650574818371668418696),(229,1008893188150665249),(230,1026875694917255192),(233,140750441873553),(234,596756620619762809667620085801),(237,1085491220154163353),(238,2398346968101550194705),(241,139104395993241),(242,3763572688035064102965),(243,9298239993615932465245),(244,12986944728738264948768),(246,132503634845841),(248,136901613322264),(251,1153054008711512223),(253,4612235513113841410093),(257,95118829191208),(258,623994626140793147029368316089),(260,90718635196456),(262,5030634336813416294236797510230151),(263,8560320682279919001733),(265,12953559092),(266,16711688345),(268,1044941229173907496),(269,8412152194057900466201),(273,1711436583985127484),(274,2072663),(275,11745419304),(276,16712081601),(277,11208286248),(278,15503515688),(279,10268876852),(280,117108659765380),(281,9187491959788853706899),(282,1035923583015108649),(283,9150449853403419287593),(284,9298113859840010592280),(285,136904230862944),(288,136899869221009),(291,14610384314609596538926),(292,262474421489161483201370275844),(293,616562148762744643301225062501),(294,9445746381771073061038),(295,9445746381771072995502),(296,19647332235236435579535368),(297,29319919527918515348176916),(299,37783433354950489970221076),(300,8560118009300832780328),(301,4612194981816908029997),(302,1878068120661958733),(303,8855234388183684874281),(304,57430876266167012385013904),(307,18611342099260499994968268333807779889),(309,338958626372161555489413333752917411561497),(310,42540407629094653273488819960795529420),(311,72845455315073572302602373),(313,4868347821372853841544004621697065),(314,1711436584052023349),(316,12684992564),(317,277332120254960645426268094510),(318,216057927393298),(321,616562147249845910278400024600),(323,101166680678452),(326,37783433323410446352719904),(328,32040113279997874037760032),(329,138552828133500),(330,1135034113918247005),(331,12415565864),(332,32039855012066195602448388),(333,15385147566805177770004),(334,2039860),(335,131956496638158),(336,138554371768461),(337,15101288607),(343,911213334036886345598858813481),(344,37782658519626953905217568),(346,132506654990502),(348,4612122914324513988633),(351,8191183127276483240086),(353,37783433377473435775156301),(365,14610330271413866733609),(367,1139528367697166352),(370,16711622708),(374,106114751782952),(378,16107044928),(380,106114751766568),(381,7674624744819614875688),(382,72846340749789057327202344),(386,106114751537192),(387,132504104607784),(388,132503030603816),(390,129661205300309603727384597),(393,11806425149670160539665),(394,18135842833758628912242693),(398,7600900819470255308944),(402,16175128783),(403,462804790350093481308189430282135533568004),(404,309518258860444672981253660708),(409,846777896022474804),(410,14094753692918695297071),(419,12953526324),(421,12416393268),(422,118209245290548),(423,12953526312),(426,12416393256),(427,16711622696),(430,1876020),(432,136902151184424),(433,2271904725501417417617634327117868),(434,136901614051368),(435,1085476375001964584),(437,1116980129031184516),(439,7517069376),(440,32038858743756181790359570),(442,28413151353713248545480726),(444,529902414494705247877689942041),(454,3925312291963820732886496538083335138504343577),(455,33249039131141550169653268),(456,7637807818416556556438),(457,7084265880767993774144),(462,77379554463063518116839508),(463,1531277205459083332),(465,911231467481404650877782196265),(466,118208171499572),(473,9445854489604351270952),(475,136905372803112),(477,16712015912),(480,123709555400863),(489,18135842811238431282331656),(490,1265632997030903828),(495,1080991469421314214),(497,8322187316),(504,132506789404712),(509,218259904036963),(510,15638257704),(515,1459212463857246212),(517,123709353992340),(519,567650473512517738081088230285010819760132),(522,34155733486817281222803473),(523,1040437629546577960),(530,28135300469020532069232304747031250388287192449030),(533,846823530980706680752644481106),(537,7121289985949594542132),(539,9445746397716004724881),(542,138555176960124),(545,567608602120696844904411353793161001803796),(547,1720443783642538031),(551,136896043286552),(557,15053020595190753755202),(558,9445818439365110792232),(559,1000352270420319868178512683025),(564,115154353777909426801123369),(565,114852565035850290759737397),(566,32040223973969267557703684),(568,4612100396326712680468),(578,136905372737576),(580,567642165837541605569224058171043128639508),(582,1724914394565255200),(583,8707894648065815584913),(586,4612194981816908103740),(587,122406949352292283289100309),(588,1540278906820091926),(589,5050877129616022994351152713220160),(591,4612194981816908365884),(592,633898146455071674634689970350),(597,2535563671855448907461402672087084),(610,15100747816),(613,126035128835760413234176053),(614,15238051037559390920744),(615,15975173130948329078804),(620,61146779985817524549330004855967055916),(621,1945611670383091744),(626,9445746394416664912031),(628,1445708812538994720),(631,1540282755445891091),(635,1387137824704372755),(640,1744948),(645,33853944789828779494457388),(648,118761551667353),(656,37783101291041914310328400),(674,1711436585125814331),(675,32040297760945562395926534),(676,309519165997544756919495245870),(678,11363685274753373151252),(681,8892371076208808493096),(690,262472305979671137239970709570),(691,1387177408666705940),(692,1117016417478811854),(694,101165137190952),(696,12581242467601325924372),(697,4612181466069284307014),(699,18135842811234582790307848),(703,1139532766214004895),(705,17614360282429496646496306924706144276),(709,31133049957863237821300743),(714,262472306053458114634186285122),(723,70126110225840184721842312),(724,1139534415010627648),(725,136348636086288),(726,132504104263720),(732,11363577191111498047513),(734,122113314174702018944639008),(738,279807698323486957053413761044),(740,7121298999747529547816),(741,15033171992),(747,8892321549808993411141),(752,14362550358),(754,8264825944947502260245),(763,89464606292576719482421256),(768,596754201993243226928542113937),(770,136903425425432),(773,13577312601638340780073),(774,15238055567002373464151),(776,1153054011127603376),(779,104464276201524),(786,9445854494552758124704),(793,72845455265533977341075592),(797,309514329740872973494287368224),(799,36876406926329292692013126),(800,7969952812678377578646),(809,13429734148748914294828),(810,10330568516987066195975),(814,623994323171112632275012427829),(816,4612172442924828983328),(819,15237839329344845758551),(836,9445818460806728515759),(838,614084758006532751171349897364),(843,309519165960538665034744758289),(845,1121513967912951894),(851,1139537163924963430),(852,136903559970902),(854,138555176222816),(856,7708216907519667890909367100678188),(857,1860047125753815062),(865,1927607717301207090),(874,68010268698602297355395217),(875,51343966918200530299349478621498015797),(898,136349710696585),(899,1153045213557809305),(900,115464148465429600222527534),(901,8117414157132810461236),(927,4501501001627026997318),(929,1787965337157812228),(930,3579082729299831341076),(932,1823994134176776196),(934,1842008532686258180),(935,208919893876828),(936,15385147558008749203476),(937,27808430166941764950343700),(940,3547445),(949,1751958533056086060),(950,1769972931565568044),(962,3514649),(963,3547417),(964,34156213174254881670037540),(967,3318043),(970,3350817),(973,1117016417612955807),(976,7969858232136789860416),(980,3481897),(981,3547433),(983,14352044320389790793794),(984,1783483730447679532),(985,14499618272979467206722),(987,1842030525603495980),(988,14794766178158820032578),(989,14942340130748496445506),(990,124826092304153396034289690),(991,945823972414286739894553821245),(993,1878068121400131634),(994,2398355975300804952081),(1001,10330613552982870097937),(1013,3547457),(1014,2535581006038903828712371236995137),(1016,3252549),(1024,1153045214363517087),(1026,14610298737421724516418),(1037,1540284404713824326),(1039,4501428928088392564768),(1044,15348082927576656674823),(1050,7969862722541807911060),(1053,1013431976446238880),(1059,3121493),(1065,3449189),(1077,1121515065142616212),(1080,136354543149262),(1084,3481969),(1088,1860053722890649650),(1089,1121528258879455344),(1090,37783101318059662709923844),(1091,107605761626495690282967060),(1094,1085494518890045575),(1095,51177428023221085793878941840464576518),(1098,51177427936563469212387987541813526534),(1104,136354073264332),(1112,136349710737540),(1117,4612194980714644938793),(1124,29319919527907518755242016),(1142,4612194981816908169281),(1159,11806353092076122742801),(1177,6267574085787558647063809985314860),(1188,31133049908314295937155076),(1200,37783101291024319976538160),(1225,1720442134777831503),(1239,97926090784100854744162325),(1245,136349240836228),(1247,210014908588079),(1253,4612194978517433884692),(1268,8302025743848468381855),(1274,14295490707),(1279,1153058409979248793),(1292,12618036870511105556559),(1295,210015110283326),(1296,1540282755446382614),(1297,779213455983067284),(1299,7637744768021773295752),(1301,3416421),(1302,34156213174253781957345348),(1303,28412966809682178847457288),(1305,3383639),(1306,3416445),(1308,4612172460519766794272),(1309,37783433323428041827393568),(1310,1265564827444174880),(1311,1265563178176782358),(1312,3468379716618840866835),(1313,232759023736076107084845989908),(1314,1531274456680013844),(1315,3383679),(1323,12987016787981905371153),(1329,65289115531152180200521864),(1333,14563876948),(1336,14563409944),(1338,136350247157824),(1341,250079908047615781915729231880),(1342,15238595925285077114912),(1343,3209972179399069605907),(1344,4501501003276764282912),(1346,15385071001762416369684),(1347,3121461),(1348,309519165960660268824102510624),(1349,1153027620096696473),(1351,3416405),(1357,3514721),(1362,101709120864280),(1363,210015110414430),(1364,3449173),(1369,29319845709414273399390228),(1371,210015110414398),(1374,3137857),(1376,4612194981816908087334),(1379,77380144830941916288123055),(1381,9445746396616023335057),(1387,2072660),(1389,262470492037476332793191841836),(1390,2072628),(1391,4612122915425703436341),(1393,7140240110045289805723028951760961),(1396,101166613782678),(1397,15384967400829514850324),(1398,4612100396326377136148),(1403,3416373),(1405,25692699239116721896062996),(1407,14563876950),(1412,4612194981816908349520),(1413,3514709),(1423,14020088513050473963612),(1429,2150190453584585897409895756611588),(1434,4612122915425703395350),(1436,1153027619224281241),(1442,208915598639164),(1448,4612122919274463871008),(1452,1013431976244936864),(1456,3449175),(1460,37783433305411993446514748),(1470,3121495),(1471,3514711),(1474,29319919505397767626555414),(1475,1711436585461653596),(1478,29319919527907518889558048),(1479,13134568224770857803817),(1487,14020088513050473668653),(1488,88521356894224),(1491,3910998008641085620268),(1492,1013431976714764433),(1496,3579082729299831734292),(1498,136903559774294),(1502,4612100396326712680473),(1503,14020088513050473570349),(1506,1950085029682266120),(1507,7748358370276404903083675552161841),(1512,37783433354950489835978772),(1514,96725429056282854917668884),(1517,15385147560759206117436),(1522,15089828501747556081668),(1524,16980574295),(1529,1265558230038773780),(1532,8191210140627843072147),(1534,999920077381402771),(1540,15347907264650865221649),(1542,136903425556564),(1548,7084410007500874743955),(1551,1121524414547886164),(1554,11806479192865823432752),(1562,4612194984565821653040),(1563,4501514520122959978537),(1565,15053034108739421585474),(1569,75264524615085071063580817),(1570,6936846558568276579038940627583052),(1574,1020100375804530819952653279273),(1577,1720437186975457367),(1578,1720442135448969310),(1579,15089733919008555704326),(1586,107598382906348208862437427),(1590,33551491928950896100589612),(1591,279807698323495988993156718633),(1595,12618036868861837647879),(1596,10920981420936351916049),(1598,1657386792527913008),(1608,972878685320454277),(1609,14020088513050473963580),(1611,136903425753172),(1612,1153027619828392096),(1614,12348547095),(1618,104466222637215),(1623,633883637574033570398586331237),(1632,25569353822),(1634,4612167959117216260137),(1638,11806425149670160670752),(1642,136905372737720),(1652,4612235513113841639501),(1654,136902150971542),(1669,936845490254913669),(1670,2398355975300804935697),(1673,1116972981131706408),(1676,13134644792563942072388),(1680,1711436585461653564),(1694,2535563672459985595237813312790574),(1696,136355616866513),(1699,10330559509787811454981),(1703,8892109854234201129096),(1716,14508622630536774728974344),(1720,14610325754071686414352),(1721,72845418376549429549342860),(1727,9150521906050125414545),(1729,4612122918174616682528),(1732,12987070831177568526368),(1733,616558217244753923615154937897),(1748,936845490187804805),(1749,1720443784716410974),(1753,7895918115861831000198),(1760,14647097636781151133702),(1763,9445746394416597434527),(1765,1035950524204638342),(1771,29319919527919614859411478),(1775,14942245541958624911366),(1788,12544200348022960726041),(1795,1603340847884836900),(1798,4612194980714980483113),(1799,75263934305763913476087968),(1801,1116971878934913049),(1805,121510330744965),(1817,36875853429412795251048468),(1824,1724939137335443526),(1831,12987016787982039588881),(1837,28412966877236173258014740),(1858,972878685320454279),(1861,4612181467719021535264),(1868,15571148935),(1874,139104865665236),(1875,15385147559110341468186),(1880,210015110283311),(1884,14093875484396838723671),(1885,1720443784515035223),(1888,103366625956788304536084501),(1889,8191210155471317229710),(1894,262472003526792244406432153644),(1898,1013431976714698905),(1899,136349710721158),(1900,8276094660117651752209828521984032),(1921,119687567288493311217205314),(1924,1819512527936544812),(1931,1720443784716410942),(1944,990895282853200005),(1950,4612122914324849532953),(1962,10330568516986596392967),(1966,8296352310013454361379438493581316),(1968,14094852772111974023247),(1975,123314344738325600836091970),(1977,14020088513049668362285),(1979,1013431426019229760),(1983,247614304797877565876598923268),(1986,12953329760),(1991,1711473419906539573),(1994,11363649248705133256724),(2005,11363487112520941248532),(2014,119688268305299409180672066),(2022,855785095411523719),(2023,13577312604387119996969),(2046,10330320810210796642311),(2050,15100813376),(2065,123707944345664),(2068,1013411081966788743),(2069,1008893737839919200),(2086,136350113390724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c623c84751459 0x13042e483ab0251 0x334031834f119a 0x203c0768075054a) (w 0x282c4dc87b30aca 0x2c4373800113be 0x1d633886450bb6 0x1b9c20d85930329)) (q (w 0x28ac63287c2817f 0x150c629849f1146 0x176c05f80750b22 0x277c01b89f90c8a) (w 0xde37389970002 0xd3c11680db07bd 0x96203aca0307fa 0xf5c6d980dd1446))) (q (q (w 0xcfc1a183b90302 0x440468d130102 0x41a7822d02ae 0x1d2008c1d707fa) (w 0x744cb803d006e 0x2f1201bc8f11426 0x13640db887f00e2 0x98c167821d017a)) (q (w 0x116c051804904ca 0x31e201ec7b90f26 0x13ec0db846d03e6 0x1ea43c28b0b017a) (w 0x139c07687cd0f9e 0x1263dc879308b6 0xcc418d81f30e85 0xf437b80490656)))) (q (q (q (w 0x139c076858b02e6 0x1262b1855b100a 0x1b4c4e784e70156 0x277c50589b90bbe) (w 0x10203ac6e70002 0x11a40588789059e 0x176c05f81f50a82 0x1d44fc818d0c8a)) (q (w 0x282c4dc8a030ce2 0x284c378800113be 0x31476640758dce 0x10444e87590ace) (w 0x10a422640418dce 0x175404d8031016a 0x26ec04284130142 0x69c0d2816302ce))) (q (q (w 0x184c74c81d70352 0x59404f40318772 0xf9c2098f31041e 0xf7c0188339209a) (w 0xee40eb8613019a 0x152418c8e328063 0xc415280410dee 0x155450985851226)) (q (w 0x44ef84e70dce 0x20141fd829513da 0x158c4dc8a0b0ab6 0x17cc37886d3139e) (w 0x3ac425540318bbe 0x1d644548567018a 0xc4622882d16fe 0x3b42f98a0b1372))))) (q (q (q (q (w 0x158c00089df09ce 0xc636989cf0ab6 0x2a9c4528b610855 0xc424886770b26) (w 0x1b4c30989cf09ce 0xc6509800113be 0x6ac3eb85850e11 0x31e415788cd0eda)) (q (w 0x5ec3d288751146 0x1c4f681f50a5e 0x191445d83810712 0x26e4505800113be) (w 0x12ac16785c4800f 0x1c4e780ed00ba 0xe043228a0b1372 0x2e3a003c8bb0712))) (q (q (w 0x28ac5428c4d135e 0x1dac4518a470fde 0x19dc2c98c37154e 0xe041c4800708aa) (w 0xc44fc86451176 0x74373803700ea 0x284c4788a0b132e 0x2c2003c00113be)) (q (w 0x176c629805b08fa 0x282c4dc8a030ce2 0x1914373800113be 0xc66908891148e) (w 0x8b43068acb13d9 0xcd4466803107fa 0x22443f58a470626 0x27e47068d21113a)))) (q (q (q (w 0xe1448985550da6 0x3d72018c00113be 0x3c2422181f9104a 0xcc409c831b12c2) (w 0xe1409385b90656 0x116c3dd84e701da 0x10dc2c28c44806f 0x1a5c14d88cd104a)) (q (w 0x277c27380ed1416 0x273c79e89ed0002 0x2af4612404191e2 0x38cc18c81390176) (w 0x191432683fb1e12 0x3ef43dd80370082 0x3b427385630ab6 0x282c4dc8031139e))) (q (q (w 0x1bc439a86e70aaa 0x277c1c289130786 0x1c00e88f10002 0xb47bf40319426) (w 0x288457583310a0e 0x1b4c4e780ed09ce 0x28d45b08c9313f2 0x1b5c55388a3114a)) (q (w 0xc422a86770b26 0x1c00e83850dce 0x284c4788a0b1372 0x212003c00113be) (w 0x244c0df8b590afe 0xc62c2858d13da 0x10606c879b0da9 0x16e4e780ed1489)))))) (q (q (q (q (q (w 0x23c4008804313d9 0x27e445d86d30023 0x1fc412340438da6 0x2e3c15780e9080e) (w 0x21e40218011110e 0x22643d5875910a6 0x191458f889d112e 0x282c27886d313f2)) (q (w 0x1d32021c6e711e2 0x8b47aa823f00de 0x220418d832107be 0xa944df83fb055a) (w 0x2b6c402845b0176 0x184c7b082750dfa 0x1eac5198a471136 0x205c58589f90f0e))) (q (q (w 0x13e4322864d1042 0x273c07684e717a2 0x23c450589b90086 0x284c003800113be) (w 0x10e501801d0dce 0x4636980111425 0x1b4c4fc8a131176 0x20a43a14075803a)) (q (w 0x13dc16d80e90d7a 0x7d41d188870bd6 0x27e403a83810022 0x23c450589b90da6) (w 0x28d4501800113be 0x225c429889d0eb2 0x192c37c889910f2 0x1b9c50989970086)))) (q (q (q (w 0x95a008c007003a 0x192c00889cf01da 0x23c400089df0086 0x743738a13000e) (w 0x9f43eb4011932e 0x287c75883730762 0x28cc52387bd09de 0x13b42c886e71122)) (q (w 0x2e9a021c00113be 0x16445238a1f1d62 0x26e6fc89ce80eb 0x1b9c47880430df9) (w 0x27e40218b1e8143 0x205a021c6e70da6 0x273c07684f900ea 0x2841c083890086))) (q (q (w 0x23c4505801109da 0x74003800113be 0xb414c40119426 0x2c2468c8e0719d2) (w 0x1b4c4fc86450bb6 0x16c3738a0b09e2 0x2aa44298dab0b26 0x277c4488897148e)) (q (w 0x1dc826402d8002 0xf9c2bc82f9034e 0x5e2c2834f002e 0x2f412280b7036d) (w 0x1e4c00b860b0087 0xeac15289bf055a 0x36ac2a487b908b6 0x291c43c8f611e2e))))) (q (q (q (q (w 0x20743c387ab1466 0x244c53a8821102e 0x5cc27384f913da 0x192c36989cf01da) (w 0x1bf437c89f906f6 0x26e40168b8704ea 0x1b9c37888f11416 0x1c00e8011132e)) (q (w 0x5e509800113be 0x2e1c4fc86d30135 0x314c4518a8f146a 0x23c4008801709da) (w 0x74003800113be 0x1e6c00c40119426 0x18344f681c90216 0x27e470683fd045a))) (q (q (w 0x5e00089df0da6 0x5c5018c530059 0xc4c4668bbd139e 0x224448987eb148e) (w 0xe145a28735113a 0x7437880110786 0x23c400089df000e 0x4d40a340079426)) (q (w 0x9c24c846c8023 0x13ec3bf88250292 0x139c07685710536 0x8c5de855b0ac6) (w 0x6f406683e6802f 0x5941c8831c8033 0x6f41dc830b025e 0x16e2708d7e805b)))) (q (q (q (w 0x62a03bc1b11ff9 0x640198227011a 0xc1c03983b913ea 0x265c00385ad069e) (w 0x6f43a783e68137 0x157c0c98b0b1136 0xd3c04d89cf0046 0x23c400089df060e)) (q (w 0x26e4cb83b9000e 0xca45f2867d08b5 0x28ec0c78249145e 0x1b9c0fa81b100e2) (w 0x16c46640a18b1a 0xb3403a8ada80b7 0x35a43be8a3d0702 0x1c40d887d307a6))) (q (q (w 0x1d426d87be8147 0x90c3d187ab148e 0x3a405083811656 0x1c453f8a3b0146) (w 0x7ec2c681f50362 0x35fa050c5db0dce 0x28446684e10616 0x27e436789f5142e)) (q (w 0x23c450589b90da6 0x277c5018997000e 0x31b2050c09b0002 0x1b9c75d853f02d2) (w 0xe440d285850b4a 0x342c6bf904d02c6 0x2334270830b038e 0x226c3e980c50ace))))))) (q (q (q (q (q (q (w 0x1e1c3ac8a471082 0x208440b8a8f1616 0x273c07680230326 0x26e4501809b0142) (w 0x16bc4cb83b9000e 0x26e00089df11e2 0x105c2a9808d2099 0x2861dc8307069e)) (q (w 0x41341928e1b1e61 0xfb4097802d02ca 0x18641dc81f7040a 0x322051c6d3037a) (w 0x1b045198a4700ea 0x29ec3be83810712 0x1c40fa87d307a6 0x163437381b11476))) (q (q (w 0x1a1c346809e8163 0x59415086af0d0a 0x3040c281891a82 0x33204fc6d30c32) (w 0x4ea05ac3db01b6 0x2a0424883810712 0x155403d8d8316a2 0x6c405880e1013e)) (q (w 0x6f42f986931416 0x2d436989f90142 0x285c373858d0146 0x44ef88f1044a) (w 0x16c00389970136 0x5b202dc00713ea 0x181c08881b100e2 0xc2c352802d119a)))) (q (q (q (w 0x18642c680a300b6 0x44ef88f1044a 0x1c4cb809b0142 0x11dc03a854680b7) (w 0x13c1c083890926 0xae41298bd1102e 0x139c0c981e506ea 0x16c4e7829501da)) (q (w 0x89450b86e70b1a 0x277c505809b0be6 0x15a2027c8f10002 0x1cc4029852f1b8e) (w 0x184434488a080a7 0xdec2c189f90c46 0x282c4dc83ed049e 0x16e398800113be))) (q (q (w 0x41340a483d51e61 0x594038802d0222 0xc2c09783d9119a 0x13740d0880100b6) (w 0x3b41dc873108ba 0x1c02989cf09ce 0x14e478800113be 0x16e3988ac7049d)) (q (w 0xce479882b5001d 0xb41ec8165209a 0x18640d0805b025e 0x29d426e80531406) (w 0x1c1dc804f13da 0x111c13d400f932e 0x1df451e8a470d66 0x3e0078912805b))))) (q (q (q (q (w 0x1eda008c1b30021 0x159c61d828b066a 0x1d4414d8a470fd2 0x1dfc3be878515ee) (w 0x13e1c281490aee 0x1fa45ea888f0a15 0x1e1457b87510536 0x14e1c2814d0efe)) (q (w 0x4b4826807900ad 0x3ac40fa848880b7 0x291c062833108fa 0x1df457b87510536) (w 0x6ea038c3850efe 0xc475240798b32 0x3c22018c9df142e 0x534128877f0886))) (q (q (w 0xe14080407b81da 0x940138afa8137 0x1ec04d814717ca 0x1eec27380ed070a) (w 0x965de856308b6 0x35fc22280a517f9 0x2741818d4f1ae6 0x174408881bb004f)) (q (w 0x6bc4668bbd0aaa 0x6fc5ac89cf004a 0x27b426e85851226 0xc42c885930b1a) (w 0x282c00089df000e 0x1ee00788f11372 0x59c0cd904d0349 0x233404782fb00ae)))) (q (q (q (w 0x19c2c88025035e 0x3b42c9807b009e 0x244c0df8b59139e 0x16344f684dd0b0a) (w 0x4003803113be 0x26e450588f1001e 0x1f1c1b4816080af 0xc6c6bf832b03da)) (q (w 0x1ac0378743019e 0x233403d804f00ae 0x1ee43c68025035e 0x139c5de85631f7a) (w 0x6fc5ac89cf01da 0x164c4f6891309ba 0x282c4dc858d0b22 0xe142c288f113be))) (q (q (w 0x3c00080070062 0x116c2b080fc8063 0x35fa027c06918ae 0xd8a02bc4e10612) (w 0x22745538a7d1ee6 0x1f3c3ac8a471536 0xeb451d888f0f8e 0x26e409f86e7075e)) (q (w 0x4540c786931416 0xe1401881b31486 0x1b4c4fc800113be 0x740078f3d139e) (w 0x1532034c00711e2 0xb743f1866115ee 0x1d0c3a487b108be 0x1e2036c38500da)))))) (q (q (q (q (q (w 0x233426e808f05f6 0x1ec41408ae880f3 0x1e411b806f0e86 0x454029806700da) (w 0x26e45218a410222 0x1c1e186931416 0x27b4489800113be 0x43c1d683af00d2)) (q (w 0xc400e838511e2 0x16c03c4053801e 0x8c202dc8cd0b56 0x9c2e8406781e2) (w 0x2ef42aa84dd0376 0x6fc1068067139e 0x23341e1805b046e 0x244c0038053035e))) (q (q (w 0x3c478806913da 0x196c2474027803a 0x2bec2eb8ae880db 0x1e6c03689f903ea) (w 0x139c5de8555004e 0xe141068067139e 0x8dc46681bf09ba 0x6bc00089df00b6)) (q (w 0x7448988f100a6 0xf0c003806913da 0x31444a4027801e 0x28841d7882d0eb2) (w 0x19c16489cf009a 0x44409681331afe 0x16c0388f55004e 0xe143498a0b1372)))) (q (q (q (w 0x1c03489ed09ba 0xc4489800113be 0x14c0d788cd003a 0x3b62013c00f11e2) (w 0x28cc4258c570076 0x1df43c38a3d0842 0x2b5a01dc14b145e 0x136478802701da)) (q (w 0x18343a487e108bd 0x280c016822d00ee 0xb60d98a0b1372 0x13e5c284b9009d) (w 0x26e401682490076 0x38c07486931416 0x1b9c51d8385031e 0x3c0d9800113be))) (q (q (w 0x273c36989f90062 0x285c478802701da 0xb60038073009a 0x1d2422d84e908bd) (w 0x2334016811517ca 0x3a450589b900ae 0x1b9c51d818f01c6 0x1b4c4fc80310366)) (q (w 0xe1448989f5000e 0x277c007804d142e 0x9c07689cf0002 0x28f432a402d91e2) (w 0xa347848adb0e92 0x28ec1d783ad005a 0xe14373813f031e 0x26e40d9804d142e))))) (q (q (q (q (w 0x3a4018800f1416 0x273c36989f901c6 0x277c478802701da 0x1e6c5ac400f8002) (w 0x13742058913037e 0x384003800f13da 0x23c401380ed139e 0x63c0278a2e800f)) (q (w 0x574083836a801f 0x332013c1c314c6 0xb605c807f05da 0x9e4e78a6b004d) (w 0xc65458b390199 0x273c01dca6b0c81 0x44ef8b35009b 0xd44003404f800e))) (q (q (w 0x22c1b5804e80a7 0x44ef8b35004e 0x744898053000e 0x14c4cb4027932e) (w 0x8c01d8ea4809f 0x277c0888007142e 0x157c026403b8002 0x4442998640809b)) (q (w 0x18440d4053800e 0x2aa402989cf001a 0x1bf444888971466 0x277c01d86e7009a) (w 0x4444cb80070002 0x4ba006c04f004e 0xcf41f3830b04c2 0x244c0e783b90246)))) (q (q (q (w 0x16bc3998030804f 0x743788007132e 0xd44013401d9226 0x265c006801d06f6) (w 0x1c140aa400d800e 0x273c53589f50206 0x8a00ec1b90246 0x44ef801d15be)) (q (w 0x36489800d000e 0xaa416b81f50261 0x2e34464863b1082 0x8c1c2855f03d2) (w 0x27b42628006804f 0x2cc0d14031801a 0x15201dced702ea 0xd4441a83b901ea))) (q (q (w 0xdac01d404d8246 0x13443cd403b81fe 0x1c1c14f85d30bb2 0x74026802f0e6a) (w 0x277c48981d10a6e 0x344f680070002 0x1c141d58bf8803b 0x48c3f581550796)) (q (w 0xe145a2803b113a 0x265c2aa887105c2 0x14dc01881db1daa 0x78c50b81d109ba) (w 0xee003800d13da 0x280c0ea858313f1 0x26e40708ed7111a 0xc400089df1416)))))))) (q (q (q (q (q (q (q (w 0x265c1c28511139e 0xec3cd84e50e62 0x285c26e8537119a 0x7400689ed03c6) (w 0x60c3824031800e 0xdac0188155009b 0x401d879b007e 0x27b40e888cd0a6e)) (q (w 0x244c003801d001a 0x21c40208ed68063 0x14dc09181c102aa 0xc40ec809109be) (w 0x74003800d13da 0x7cc18a40079226 0x23ac10a8990801b 0x239c10a898c803b))) (q (q (w 0x238410a89868063 0x14ec1dd83b28077 0xeec061403f8e72 0x13e2f088e28083) (w 0x102029c5930a91 0x492020c5350e5e 0x400386a90046 0xd84016890280ab)) (q (w 0x16e364800680af 0x74c41f8e4f05bd 0x1c8c2c683530cce 0x7a030c0050d4e) (w 0x62033c1b90236 0xee40de82bf0036 0x23404080328033 0x4c26480f68037)))) (q (q (q (w 0x106c760406981b2 0x16dc3058425112a 0x13bc63b838d0ab2 0x2a6c5df86fb0dfa) (w 0x1d6451a8b6110f2 0x229445388a90f0e 0x1b9c6d588ab1146 0xcfc099823480db)) (q (w 0xebc1d6805080e3 0x96c47684951582 0x23f410a88d080a3 0x1e60b989c680ef) (w 0x279203dc37913a5 0x844424035806a 0x28d400c86f9018e 0x21042c2858f0b12))) (q (q (w 0x12fc52b838f1566 0xee410c88bf0362 0x157c3738671120a 0x144eb80550776) (w 0x1a6c02d89c101da 0x2ba200cc0070002 0x5dc138827700e2 0xdec48280718772)) (q (w 0x6420a82b9117e 0x2624076855f0d36 0x1400089d31382 0x6602d8055000e) (w 0x271203cc00500f1 0x864022818100b2 0x393c45e83050126 0x163462a88a91536))))) (q (q (q (q (w 0xeec4c383610dce 0x16c003817300f2 0x22f2022c01900aa 0x20fc727890300e2) (w 0x1634036866706f6 0xd4c4e3899b1392 0x1140b98005130e 0x6402d8055000e)) (q (w 0x3b3420d863e808b 0x1b9c27385630956 0x19142ed806280b3 0x268c2c986c713c6) (w 0xee410c88c113ce 0xeec00289e5120e 0x14240888cec80db 0x1b46d588a516c2))) (q (q (w 0x144f2890709ce 0x2f44322823a80db 0x4f42f286e700da 0x1914024406d89ce) (w 0xf62ad8563007a 0x116c021c7950085 0x3b3403a869f043a 0x291c3338879178e)) (q (w 0xdec1c087870f56 0x205c40e864d0c96 0x13e45e88aed1042 0x19c47c280ab007a) (w 0x1b41a984e70dce 0x279c4e1898b0bca 0x6402289e51346 0x1540038005027a)))) (q (q (q (w 0x2e1c193401980b6 0x12ec2108a8f146a 0x3bc290863f1146 0x16340558ebb01ce) (w 0x139c37386711396 0x7422780458abe 0x4027805b0076 0x172c003805501f2)) (q (w 0x163403d40198032 0x15400c805b0002 0xec24f8c0c8077 0x143788035070a) (w 0x15400c8f3d00b6 0x2ac01b403b800e 0x156c2b184e70dce 0x279c4e18037977a))) (q (q (w 0x1ec01a803b1346 0x1bc400380050002 0xee02a801900b6 0x12602d8605000d) (w 0xfe1e186f1007d 0x3834036c6c713e1 0xfe00288e9007e 0x640248007008a)) (q (w 0x3e400085cb009e 0x19a022c0550076 0x2f4429d836501c2 0x18dc31e88eb121a) (w 0x157c2738007008a 0x42e5804f0092 0x141a022c0550076 0x9d2038c5091292)))))) (q (q (q (q (q (w 0x22142a4839f108e 0x161c2da8fcf0c16 0x21d46668a1900e2 0x139c1c287e3104a) (w 0x11c407780e701f2 0x2c44240798abe 0x2f6c235822310c6 0x139c1c28a35081e)) (q (w 0x11c407380ef00f2 0x157c01f80451c1a 0xec2e5804f0092 0x15400380010032) (w 0x220a00cc2f50017 0x6432e847101c2 0x2c4f589cd03ce 0x16c02a86f1000e))) (q (q (w 0x1cbc02d80568017 0x9ca00cc00b000e 0x17642c284b509be 0x14d439780051c1e) (w 0xec1ce829e8077 0x75c39780190a6a 0x16c02a8007130e 0x1cbc00140198016)) (q (w 0x19c07f83928007 0xc46d8539003e 0xe552900500ee 0x2ea422880691b95) (w 0x18c2aa88b70126 0x26444c180ab17a2 0x176c32280ed09ce 0x21437386c7131a)))) (q (q (q (w 0x641dd88fd0546 0x2624002898f00aa 0x1c29a80410002 0x2c00380030016) (w 0x1b1c65789d48007 0x26240eb869b0e5e 0x1c002800113ae 0x302200fc00b00aa)) (q (w 0x231432281f5150a 0x3540e989f10592 0x75c39783530d8e 0x61a01dc005131e) (w 0x1b1c64c824d0772 0x140eb872f06a6 0xb3c021860a807f 0x1e1c3d58879043a))) (q (q (w 0x207403a854908b6 0xe243258821102e 0x2bb45e884f90702 0x139c37380ab007a) (w 0xfc4c1899101da 0x16bc02a80ed0076 0x2c00380030032 0x92c2274003803e)) (q (w 0x40a424d401983e2 0xc400c88db03a2 0x14d400181f10d8e 0xe0058055000e) (w 0x156c47685950fd9 0x1b1c13589d50ac6 0x275c47189c10a6a 0x42f0899f13b2))))) (q (q (q (q (w 0x16bc02d8007000a 0x6602a80030016 0xe1436380511389 0x7e4e48005138e) (w 0x20ec41288a302d5 0xa8c32280130536 0x1b1c0df89f113d2 0xee29a80051216)) (q (w 0xf648688ff006d 0x127c1fb89f3006d 0x2142e885850c7e 0xf40df86c70546) (w 0x14d41c286e70076 0x158c2aa80ed09ce 0x7e00f8bbd0ab6 0x7c1c284c50505))) (q (q (w 0x2c02d80070032 0x2ed200cc0550006 0x15400c8e0d0002 0x112200fc0070006) (w 0x4c20680d91b96 0x231426f8ba90b32 0x6fc2aa81dd13d2 0x242c5de80ed0c4e)) (q (w 0x1400089c713e2 0x14d4706838500b6 0xc00c800b000e 0x190c247403b80aa) (w 0x16142cc8c350026 0x137c0df89e91752 0x1064d388b9007f 0xdc4f9803f118d)))) (q (q (q (w 0xf42aa81dd0082 0xec6c58bbd01da 0xb8c1c2805b003e 0xc02a80191c1a) (w 0x7e00580070a6a 0x383401bc00500d9 0x7cc1248e408077 0x1afc18d8ecd02a2)) (q (w 0x49c1958fab0662 0xeb41d786710dce 0xf61c282e312c2 0x217401e8ecd1d4d) (w 0x31bc2fc815f0c96 0x225478484210f1e 0xcac7d586bf0636 0x25841d683af0ce2))) (q (q (w 0xf61c2812705c6 0x7bc5cf8a351051 0x3e4055805901e6 0xeb41d784e70dce) (w 0x39c1c282e312c2 0x14c63e403f81de 0x291c43c8dab18a6 0xf2020c8911132)) (q (w 0x1045a28f8f007e 0xec4b083af075a 0xb8c1c283c30c0a 0x6400f804f01f2) (w 0x15400380010006 0x179c198400380b6 0x228c499829b15d6 0x156c2b1815118da))))))) (q (q (q (q (q (q (w 0x176c719831915da 0x6627386e7070a 0x647ca8a871ee5 0xa8c04285d10b0a) (w 0x26d429a86c713ee 0x1b9c0028a01140e 0x6fc0768aed0aaa 0x273417a83851222)) (q (w 0x15400089dd00b6 0x7e0058003000e 0x3244019811d0465 0x74429c83591d0a) (w 0x1c001801f11de 0x37c48240038016 0xc00089890d36 0x16c4e0400b800e))) (q (q (w 0x121403d401f8002 0x1c35480030016 0xee00f84f10002 0x14d4363804b13a9) (w 0xe1403d872b0c56 0x13c4076803b0016 0x1c00086a9003e 0x194001400b8006)) (q (w 0x8a4001401f800e 0x17c4c5403b800e 0x2c0118003076e 0xf6003801f0076) (w 0x13746e38f770bb1 0xc47e90230a6a 0xee01e803b000e 0x291c44083570289)))) (q (q (q (w 0x25c40b81110bea 0x13e43a28bb10b1a 0x2a44c5898f0dce 0x3b401d872b0e5a) (w 0x7c017802309ce 0xc00380050002 0xc246d4401f8016 0x2e1400784b5117a)) (q (w 0xcc07480e30492 0x44409681331486 0x63c51d83ab0682 0x16343738903027e) (w 0x6cc1c2899b1392 0x27444e385351386 0x1b1436386c9138a 0x2c00283570dca))) (q (q (w 0x7c0038003076e 0x141c267882c801f 0x942c9841b0032 0xd44d189e713c6) (w 0x139c01784f1000a 0x1c3638f3d01da 0x8c00f8bbd0ab6 0xd5c66a800b001e)) (q (w 0x1282007c0070006 0x24c1848633144e 0x140e5810509c2 0x4f466a81ad076e) (w 0x3c003800306ae 0x421e400f803e 0x1c001800f0e3e 0x1436480348033))))) (q (q (q (q (w 0xf444c982668077 0x20b45bf87eb1152 0x38c1248b850a1a 0x63c373801101d2) (w 0xeb41c28d830ac2 0x3274008c58d027e 0x4fc02d89c91336 0xd5c3498f3d0b1a)) (q (w 0x1cac01d80190016 0x7c001800f0e3e 0x106c2b9403d800e 0x156c01285930cfa) (w 0x1b244e1804709ce 0xec01e89a313ce 0x3c395871f003e 0x640058003000e))) (q (q (w 0xbec8158ae88033 0xc2427080931a16 0x6b40d981cb020a 0x1cac00f813d0032) (w 0x1c1ab8003001e 0x1d2427485bc801f 0x4542b08be508b6 0x360c0c7800d0226)) (q (w 0x16340d983850022 0xe243b5880c801b 0xae423b84c30702 0x94c0d8867f0cfa) (w 0x157c04b86e717a2 0x8c27380ed0522 0xdbc4c78983130e 0x163402d80050002)))) (q (q (q (w 0xc34980d70016 0x3464b4011800e 0x9c4e389c91336 0x142c680110366) (w 0x3c0018693000e 0x672006c05b0016 0x9b2008c02f0b52 0x14d436388fd09ca)) (q (w 0x262c31584dd0e56 0xc349800501ae 0x2c0068011000e 0x9b2008c05b0002) (w 0x14d436386c50072 0x307c4e184dd0e56 0x1c0018693000a 0x310a00cc00d00b6))) (q (q (w 0x231400fc535037e 0x1c00280351216 0x774017805b0006 0x441c28aed0aaa) (w 0x2c00c802301da 0x106c39f4027801e 0x1ac201ac5930cfa 0x6ec3ac8281113a)) (q (w 0x840f9902b0662 0x7bc3294021870a 0x11b45f28afb002e 0x1ebc433845b09ce) (w 0xe14576855b0ac6 0x2a9a00bc02301da 0x291c3d485070bee 0x16143e387cd1466)))))) (q (q (q (q (q (w 0x1bc0f980210662 0x1a4c48388c1002e 0x1ebc433858303ba 0x139c37380350ac6) (w 0x3b41c28aed0ab6 0x1cac31240178046 0x1c01281ad002e 0x156c2aa800d0006)) (q (w 0x3c076838515da 0x1b9c0088027006a 0x2c00c84e70046 0x243400f88c6802f) (w 0x14d4621401f93ce 0x268c47f88b91742 0x2bb42aa801f002e 0x3c001800703ba))) (q (q (w 0x8c1c280ed001a 0x2e008800b0032 0x3602d80070c0a 0xd9c5548401073d) (w 0x2d1420c8105112e 0x172c2af817d0522 0x236c1c288eb01f2 0x1c001869301ae)) (q (w 0x2c027800d0046 0x1c00184850002 0x239c3638006801f 0x3c0c57140118016) (w 0x211c23540179022 0x8c201864f073e 0x28646e080168033 0x132c41288411052)))) (q (q (q (w 0x7d4273855f0032 0xe1400788eb0b06 0xc34980d711b6 0x4027800d0046) (w 0x1c00288e90022 0x2342007c00b01f2 0x1cac26e826d09ca 0x177c00785cb14e2)) (q (w 0x13c4002862b0022 0x2c027800d005e 0x3e00380030002 0x2c00386c70061) (w 0x7e01b80068023 0x16345a28b7d00e1 0x3bc073838509ce 0x13c011855f08e2))) (q (q (w 0x7c00680010016 0x4600780a70022 0x6b429d81f10f41 0x35c00680f90522) (w 0x13c00180a70d26 0x2c00e800f0002 0x169c435401d800e 0x2540f284191216)) (q (w 0x29c27880050a76 0x3400885df001e 0xedc000800b009e 0x35c200fc0070006) (w 0x2da423881b51b82 0x163401a82910842 0x3e434986e702fa 0x8c1c2855f09ce))))) (q (q (q (q (w 0xc053801d0032 0x13c0068011001e 0x2d1466080010016 0xe142af801f0b1a) (w 0x8c00780a7003a 0x4005804f001a 0x242c12088c4803f 0x160078007000a)) (q (w 0x20a46e08cc5002d 0x210448780051432 0x132c23887e3104a 0x3e4349801f03ea) (w 0x8c1c2855f09ce 0xc053801d0032 0x13c0068011001e 0x27fa000c0010016))) (q (q (w 0x3c000872b06b2 0x7da000c003000e 0xa8c00940038e62 0x15d4297840b13d2) (w 0x148c1e04005837e 0x2e0008adc800f 0x1b0a006c00106b9 0xe1c2fa83af06e2)) (q (w 0x2d4474580e5061a 0x16340cc8d8302fa 0x427381b30dce 0x460008212801f) (w 0xa1a00bc00104f1 0x41a340198002 0x7e0008332803b 0xa72010c0010219)))) (q (q (q (w 0x428040258002 0xbe00080ca804f 0xf8a018c0010749 0x41b840358002) (w 0xe60008432806f 0x185a01dc0010435 0x4014403d8002 0xfe00080fa8053)) (q (w 0xb92020c0010695 0x411740438002 0x11e0008108808b 0xaa024c0010e15) (w 0x4104402b8002 0x13e00081968097 0xa5a00ac0010029 0x410140518002))) (q (q (w 0x156000834c80a7 0x1f202bc00105f9 0x40e640598002 0x6000808680b7) (w 0x4a023c0470065 0x4e0df88011b8e 0x4a02fc6ad142d 0x640cd401389ca)) (q (w 0x4dc01883410066 0x562019c05900a2 0x11460c8aff0e0a 0x154000812b0082) (w 0xcc489400191e2 0x344f680010076 0x2b41f3400193be 0x1cc02b8011037a))))))))) (q (q (q (q (q (w 0xb400d8733060e 0x11a00dc34f0062 0x6c489402d807e 0x23c44ef89ed0076) (w 0x2c00680010056 0x2c0144001804a 0x194401b87c28017 0x375c06888410cfe)) (q (w 0x7a47458a3916a2 0x273c273855f0332 0x1b9c2c685db004e 0x265c00a89f91416) (w 0x2240b8401b801a 0xfc41a188b10096 0xd5400d8a03045a 0x40058a1311e2))) (q (q (w 0x1441158fcc8017 0x285c5f480008037 0x20fc2668a028053 0x273c2af8d89001e) (w 0x265c0d98051004e 0x163400580291416 0xd2005c0250002 0x3ac2007c0010046)) (q (w 0x1340a94031891a 0x244c02081b90246 0x3c22019c8f1008a 0x6646eb8b51092e) (w 0x6cc273855f0562 0x26e450589f9139e 0x3c01389970066 0x3400580010b1a)))) (q (q (q (w 0x3294097400b804a 0xee400881bd0072 0x35c0058a131226 0x344fc400b8016) (w 0x273c00a8a38801f 0x9c0078645132e 0x2c000858d0052 0x1844e74029804a)) (q (w 0x140c011829311c2 0xa4015800b0002 0x3ae42274035804e 0x2e1c4488a4711e2) (w 0xac1e1805b0472 0x384a015c00d0de2 0x273c51c801d03a6 0x1634399800f0c8a))) (q (q (w 0xd401586f10d26 0x40058029004e 0x944f64001804a 0x8400240018002) (w 0x40218cd4800b 0x2e00689f713f2 0x2007c0251225 0x2414007c00f000e)) (q (w 0x14d426e80128043 0x3c4ef80210e56 0x8648880138002 0x4009800713b9) (w 0x1400040078042 0x12c82640059226 0x6c016801f0682 0xbc113833e8027))))) (q (q (q (q (w 0x15b401640138026 0x5c00c801f209a 0x244c009819b00a6 0x74001401380a2) (w 0x287c7b08f6e8007 0x1d345198a4704ba 0x39408a87e10fc6 0x34343e283cf01d6)) (q (w 0x8c37384e705c2 0x351c32a8082802f 0xdfc3c38b610f62 0x287c40f88ab114a) (w 0x6e01186e70062 0x13c82680091afd 0xefc30040098092 0x9bc826401f805e))) (q (q (w 0x34c0cd81bb1d86 0x7c0048871015e 0x5c466801b0b0a 0x6fc00a89b91416) (w 0x426e8003132e 0x5e51f814a8013 0x1d242028bf31a8d 0x139c08a81131bbe)) (q (w 0x396c0358dde8037 0x19546ef4017802e 0x12ac12e87530efe 0x6c00b85931d9a) (w 0x139c1d783ad1e12 0x1c01186e7051a 0x1b9c14680090016 0x5400289cf0046)))) (q (q (q (w 0xcc4898003132e 0x40098a0b1372 0x284c01280070016 0x151402e4003804a) (w 0x28d455b8b9f170e 0x1b9c3f087e3148e 0x277a003c0030c8a 0x17a004c00f004a)) (q (w 0x8c4e785af0d9e 0xf3a005c0010012 0x27e44dc8a0b000e 0x5400289cf0016) (w 0x34001801305c6 0xb0c69e8a88800f 0x23c404c801b002e 0xeac1d78f09007a))) (q (q (w 0x282c00a828d000e 0x2c32286e71372 0x139c00989f90006 0x244c0048005139e) (w 0x6412f4005801a 0xd040bb82b7209a 0x441f38ca5067e 0x265c53a801d0772)) (w 0x16bc0098913000a 0x9400186930002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,Z4150,Z906,Z906⟩,Z1712,(R Z2620 u59 59)⟩,⟨⟨(R u100 Z177 100),Z3833,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1076,(R u101 Z1933 101),(R u63 Z2826 63)⟩,⟨⟨(R u78 Z497 78),(R Z3968 u15 15),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1223,(R Z2165 u105 105),(R Z3183 u58 58)⟩,⟨⟨(R u78 Z718 78),Z4048,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1507,(R u78 Z2375 78),Z3434⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,(R Z957 u27 27),Z1785,(R u100 Z2683 100)⟩,⟨⟨(R u78 Z290 78),Z3881,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z543,Z3988,Z543,Z543⟩,Z1293,Z2253,Z3302⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,(R u78 Z1542 78),Z2421,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1011 u28 28) u52 52),(R u100 Z1852 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z392,Z3909,Z392,Z392⟩,(R u85 Z1168 85),(R Z2033 u36 36),(R u57 Z2928 57)⟩,⟨⟨Z570,Z4009,Z570,Z570⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u37 Z2278 37),Z3319⟩,⟨⟨Z808,Z4114,Z808,Z808⟩,(R Z1603 u127 127),(R (R Z2461 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u101 Z1891 101),Z2794⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,Z1199,(R u100 Z2056 100),(R u122 Z3094 122)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4029,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1438,Z2343,Z3352⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4131,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1650,Z2547,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z923,Z4155,Z923,Z923⟩,(R Z1735 u36 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2842⟩,⟨⟨(R u78 Z502 78),(R Z3973 u15 15),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1227,(R (R Z2193 u44 44) u59 59),(R u122 Z3197 122)⟩,⟨⟨(R u78 Z723 78),Z4069,(R u78 Z723 78),(R u78 Z723 78)⟩,Z1518,(R u63 Z2385 63),Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u100 Z1797 100),(R u100 Z2689 100)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3885,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1131 21),(R u101 Z1996 101),Z2905⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,(R (R Z1310 u28 28) u58 58),(R u100 Z2257 100),Z3306⟩,⟨⟨Z775,Z4088,Z775,Z775⟩,Z1548,(R Z2432 u127 127),Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u100 Z1865 100),Z2766⟩,⟨⟨Z403,Z3913,Z403,Z403⟩,Z1182,(R u100 Z2044 100),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4013,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1422 91),(R u37 Z2287 37),Z3325⟩,⟨⟨Z812,Z4118,Z812,Z812⟩,Z1614,Z2471,Z3564⟩⟩,⟨⟨⟨Z146,Z3816,Z146,Z146⟩,(R u21 Z1057 21),(R u101 Z1896 101),Z2802⟩,⟨⟨Z473,Z3933,Z473,Z473⟩,Z1205,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z650 78),Z4035,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1447,Z2356,Z3390⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4136,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1654,(R (R Z2562 u52 52) u58 58),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z4159,Z930,Z930⟩,(R u100 Z1753 100),Z2675⟩,⟨⟨(R u100 Z185 100),Z3873,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1103 85),Z1958,(R Z2858 u127 127)⟩,⟨⟨Z512,(R Z3977 u15 15),Z512,Z512⟩,Z1231,(R (R Z2217 u105 105) u123 123),(R u63 Z3227 63)⟩,⟨⟨Z760,Z4073,Z760,Z760⟩,(R u78 Z1529 78),(R u63 Z2394 63),Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z980 91),(R u100 Z1801 100),(R u100 Z2693 100)⟩,⟨⟨Z343,Z3899,Z343,Z343⟩,(R u21 Z1143 21),(R u101 Z2000 101),Z2909⟩,⟨⟨(R u91 Z554 91),Z4000,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1314 u28 28) u58 58),(R u100 Z2263 100),Z3310⟩,⟨⟨Z795,Z4093,Z795,Z795⟩,(R (R Z1574 u15 15) u27 27),Z2437,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1026,(R u100 Z1869 100),Z2771⟩,⟨⟨(R u1 Z408 1),(R Z3919 u15 15),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u100 Z2048 100),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z607,Z4020,Z607,Z607⟩,(R u91 Z1426 91),(R u101 Z2317 101),Z3331⟩,⟨⟨(R u78 Z816 78),Z4122,(R u78 Z816 78),(R u78 Z816 78)⟩,(R (R Z1632 u28 28) u64 64),Z2483,Z3570⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,(R u85 Z1062 85),Z1905,(R u63 Z2811 63)⟩,⟨⟨(R Z480 u14 14),(R Z3937 u60 60),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1215,Z2117,Z3158⟩,⟨⟨(R u78 Z700 78),Z4040,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u21 Z1458 21),(R u78 Z2365 78),Z3412⟩,⟨⟨Z896,Z4141,Z896,Z896⟩,Z1658,(R Z2590 u113 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1765,(R u100 Z2679 100)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3877,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z3982,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u57 Z1242 57),(R (R Z2222 u105 105) u123 123),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z765,Z4077,Z765,Z765⟩,Z1537,Z2412,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u100 Z1846 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,Z3904,Z372,Z372⟩,(R u85 Z1157 85),Z2020,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z558 91),Z4004,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1375 91),Z2268,(R Z3314 u127 127)⟩,⟨⟨(R u78 Z804 78),(R Z4097 u60 60),(R u78 Z804 78),(R u78 Z804 78)⟩,(R u91 Z1585 91),(R (R Z2456 u44 44) u64 64),Z3534⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3783,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u37 Z1879 37),Z2790⟩,⟨⟨(R u65 Z434 65),Z3923,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1194,Z2052,(R u122 Z3089 122)⟩,⟨⟨Z615,Z4025,Z615,Z615⟩,(R u91 Z1430 91),Z2332,Z3339⟩,⟨⟨Z821,Z4127,Z821,Z821⟩,Z1643,Z2487,Z3610⟩⟩,⟨⟨⟨Z173,Z3829,Z173,Z173⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u63 Z2815 63)⟩,⟨⟨Z489,(R Z3963 u15 15),Z489,Z489⟩,Z1219,(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z706 78),Z4044,(R u78 Z706 78),(R u78 Z706 78)⟩,(R (R Z1496 u89 89) u125 125),(R u78 Z2370 78),Z3428⟩,⟨⟨Z900,(R Z4145 u60 60),Z900,Z900⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z920,(R Z4151 u60 60),Z920,Z920⟩,Z1729,Z2630⟩,⟨⟨Z178,Z3835,Z178,Z178⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2829⟩,⟨⟨(R u78 Z498 78),(R Z3970 u15 15),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1224,Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z719 78),Z4065,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1511,Z2376,Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z960 u27 27),(R Z1787 u36 36),(R u100 Z2685 100)⟩,⟨⟨(R u78 Z291 78),Z3882,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1128,(R u101 Z1986 101),Z2893⟩,⟨⟨(R u91 Z544 91),Z3991,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1294,(R u100 Z2254 100),Z3303⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,(R u78 Z1543 78),Z2426,Z3508⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,(R (R Z1013 u28 28) u52 52),(R u100 Z1853 100),Z2753⟩,⟨⟨Z396,Z3910,Z396,Z396⟩,(R u85 Z1169 85),(R Z2034 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u37 Z2281 37),Z3321⟩,⟨⟨Z809,Z4115,Z809,Z809⟩,Z1606,Z2464,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3791,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z2795⟩,⟨⟨Z462,Z3930,Z462,Z462⟩,Z1200,Z2057,Z3097⟩,⟨⟨(R u78 Z645 78),Z4030,(R u78 Z645 78),(R u78 Z645 78)⟩,Z1439,Z2346,Z3357⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4133,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1651,Z2548,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,(R Z4156 u60 60),Z925,Z925⟩,(R u100 Z1749 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u100 Z182 100),Z3861,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R Z2853 u127 127)⟩,⟨⟨(R u78 Z503 78),(R Z3974 u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1228,(R (R Z2194 u44 44) u59 59),(R u122 Z3201 122)⟩,⟨⟨Z753,Z4070,Z753,Z753⟩,(R Z1521 u14 14),Z2387,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z970 91),(R u100 Z1798 100),(R u100 Z2690 100)⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,(R u21 Z1133 21),(R u101 Z1997 101),Z2906⟩,⟨⟨(R u91 Z548 91),Z3997,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2258 100),Z3307⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,Z1553,(R Z2433 u127 127),Z3515⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1020,(R u100 Z1866 100),Z2767⟩,⟨⟨Z404,Z3914,Z404,Z404⟩,Z1187,Z2045,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4014,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1423 91),Z2299,Z3326⟩,⟨⟨Z813,Z4119,Z813,Z813⟩,(R (R Z1628 u28 28) u64 64),Z2473,Z3566⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2803⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,Z1206,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z651 78),Z4036,(R u78 Z651 78),(R u78 Z651 78)⟩,(R u21 Z1449 21),Z2358,Z3401⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4137,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1655,(R (R Z2563 u52 52) u58 58),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z4162 u60 60),Z932,Z932⟩,(R u100 Z1754 100),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z3874,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2859⟩,⟨⟨Z516,(R (R Z3978 u15 15) u60 60),Z516,Z516⟩,Z1232,(R Z2218 u105 105),(R u63 Z3231 63)⟩,⟨⟨Z761,Z4074,Z761,Z761⟩,Z1530,(R u63 Z2399 63),Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z982 91),Z1809,Z2695⟩,⟨⟨Z344,Z3900,Z344,Z344⟩,(R u21 Z1144 21),Z2009,Z2910⟩,⟨⟨(R u91 Z555 91),Z4001,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1335 u89 89),(R u100 Z2264 100),(R Z3311 u127 127)⟩,⟨⟨Z796,Z4094,Z796,Z796⟩,(R u91 Z1580 91),Z2439,Z3522⟩⟩,⟨⟨⟨Z113,Z3778,Z113,Z113⟩,Z1029,(R u100 Z1870 100),Z2776⟩,⟨⟨(R u1 Z411 1),Z3920,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,(R u100 Z2049 100),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z612,Z4021,Z612,Z612⟩,(R u91 Z1427 91),(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨⟨(R u78 Z817 78),Z4124,(R u78 Z817 78),(R u78 Z817 78)⟩,Z1637,Z2484,Z3598⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1064 85),(R u37 Z1906 37),Z2812⟩,⟨⟨(R Z481 u14 14),Z3938,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1216,Z2122,Z3166⟩,⟨⟨(R u78 Z702 78),Z4041,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u21 Z1461 21),Z2366,Z3424⟩,⟨⟨Z897,Z4142,Z897,Z897⟩,Z1659,Z2594,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,Z1782,Z2680⟩,⟨⟨(R u78 Z284 78),Z3878,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z539,Z3983,Z539,Z539⟩,(R u57 Z1245 57),Z2250,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z766,Z4081,Z766,Z766⟩,(R u78 Z1538 78),Z2413,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,(R u100 Z1848 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z382,Z3905,Z382,Z382⟩,(R u85 Z1159 85),Z2025,(R u57 Z2925 57)⟩,⟨⟨Z560,Z4006,Z560,Z560⟩,(R u91 Z1384 91),(R u100 Z2269 100),(R Z3315 u127 127)⟩,⟨⟨(R u78 Z805 78),(R Z4098 u60 60),(R u78 Z805 78),(R u78 Z805 78)⟩,Z1587,(R (R Z2458 u44 44) u64 64),Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z2791⟩,⟨⟨(R u65 Z437 65),Z3925,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1195,Z2053,(R u122 Z3090 122)⟩,⟨⟨Z616,Z4026,Z616,Z616⟩,Z1431,Z2335,Z3340⟩,⟨⟨Z822,Z4128,Z822,Z822⟩,Z1645,(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3830,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1069 85),(R u37 Z1911 37),Z2816⟩,⟨⟨(R u78 Z491 78),(R Z3964 u15 15),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1220,(R (R Z2141 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u78 Z714 78),Z4045,(R u78 Z714 78),(R u78 Z714 78)⟩,Z1500,(R u78 Z2371 78),Z3430⟩,⟨⟨Z901,Z4146,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z4152,Z921,Z921⟩,Z1732,Z2639⟩,⟨⟨Z179,Z3837,Z179,Z179⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2838⟩,⟨⟨Z499,(R Z3971 u15 15),Z499,Z499⟩,Z1225,Z2188,(R u122 Z3195 122)⟩,⟨⟨(R u78 Z720 78),Z4066,(R u78 Z720 78),(R u78 Z720 78)⟩,Z1513,Z2382,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z962 u27 27),(R Z1788 u36 36),Z2686⟩,⟨⟨(R u78 Z293 78),Z3883,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1129,(R u101 Z1987 101),Z2894⟩,⟨⟨Z545,Z3992,Z545,Z545⟩,Z1296,Z2255,Z3304⟩,⟨⟨Z773,Z4086,Z773,Z773⟩,(R u78 Z1545 78),(R Z2429 u127 127),Z3509⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,(R (R Z1014 u28 28) u52 52),(R u100 Z1859 100),Z2764⟩,⟨⟨Z400,Z3911,Z400,Z400⟩,(R u85 Z1170 85),(R u100 Z2042 100),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z586 u28 28),(R Z4011 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2284 37),Z3322⟩,⟨⟨Z810,Z4116,Z810,Z810⟩,Z1608,Z2467,Z3560⟩⟩,⟨⟨⟨Z139,Z3792,Z139,Z139⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2796⟩,⟨⟨Z463,Z3931,Z463,Z463⟩,Z1201,Z2061,(R Z3103 u123 123)⟩,⟨⟨(R u78 Z647 78),(R Z4031 u60 60),(R u78 Z647 78),(R u78 Z647 78)⟩,Z1440,(R Z2351 u14 14),Z3359⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4134,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1652,Z2551,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z4157 u60 60),Z926,Z926⟩,(R u100 Z1750 100),(R Z2645 u123 123)⟩,⟨⟨(R u100 Z183 100),Z3866,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R Z2854 u127 127)⟩,⟨⟨(R u78 Z504 78),(R Z3975 u15 15),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1229,(R (R Z2195 u44 44) u59 59),(R u122 Z3202 122)⟩,⟨⟨Z756,Z4071,Z756,Z756⟩,(R Z1524 u14 14),(R u63 Z2388 63),Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z971 91),(R u100 Z1799 100),Z2691⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,(R u21 Z1140 21),(R u101 Z1998 101),Z2907⟩,⟨⟨(R u91 Z550 91),Z3998,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1312 u28 28) u58 58),Z2259,Z3308⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,(R u63 Z1557 63),(R Z2434 u127 127),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u100 Z1867 100),Z2768⟩,⟨⟨Z405,(R Z3915 u60 60),Z405,Z405⟩,Z1188,Z2046,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4017,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1424 91),(R u101 Z2304 101),Z3327⟩,⟨⟨(R u78 Z814 78),Z4120,(R u78 Z814 78),(R u78 Z814 78)⟩,(R (R Z1629 u28 28) u64 64),Z2475,Z3568⟩⟩,⟨⟨⟨Z152,Z3820,Z152,Z152⟩,(R u85 Z1060 85),(R u101 Z1901 101),Z2804⟩,⟨⟨Z475,Z3935,Z475,Z475⟩,Z1213,(R u57 Z2076 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u78 Z654 78),Z4037,(R u78 Z654 78),(R u78 Z654 78)⟩,(R u21 Z1455 21),(R u78 Z2359 78),Z3403⟩,⟨⟨Z883,(R Z4138 u60 60),Z883,Z883⟩,Z1656,(R (R Z2565 u52 52) u58 58),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4163,Z933,Z933⟩,Z1756,Z2677⟩,⟨⟨(R u100 Z187 100),Z3875,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2862⟩,⟨⟨Z521,(R Z3979 u15 15),Z521,Z521⟩,Z1233,(R (R Z2219 u105 105) u123 123),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z762,Z4075,Z762,Z762⟩,(R u78 Z1532 78),(R Z2404 u15 15),Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,Z985,Z1817,Z2700⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,Z2011,Z2911⟩,⟨⟨Z556,Z4002,Z556,Z556⟩,(R u91 Z1372 91),(R u100 Z2266 100),(R Z3312 u127 127)⟩,⟨⟨Z797,Z4095,Z797,Z797⟩,Z1582,Z2444,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3780,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R u37 Z1873 37),Z2777⟩,⟨⟨(R u1 Z421 1),Z3921,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1192,(R u100 Z2050 100),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,(R u91 Z1428 91),Z2329,Z3335⟩,⟨⟨(R u78 Z818 78),Z4125,(R u78 Z818 78),(R u78 Z818 78)⟩,Z1639,Z2485,Z3604⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1065 85),(R u37 Z1907 37),Z2813⟩,⟨⟨(R u78 Z486 78),(R Z3961 u15 15),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1217,Z2135,Z3167⟩,⟨⟨(R u78 Z704 78),Z4042,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u85 Z1475 85),(R u78 Z2368 78),Z3425⟩,⟨⟨Z898,Z4143,Z898,Z898⟩,(R u37 (R u1 Z1666 1) 37),Z2606,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1783,(R u100 Z2681 100)⟩,⟨⟨(R u78 Z287 78),Z3879,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R Z2883 u64 64)⟩,⟨⟨(R u91 Z541 91),Z3984,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1256 u27 27),(R u100 Z2251 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z768,Z4082,Z768,Z768⟩,(R u78 Z1540 78),Z2415,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u100 Z1849 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z388,Z3907,Z388,Z388⟩,(R u85 Z1166 85),Z2026,(R u57 Z2926 57)⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,(R u91 (R Z1388 u89 89) 91),Z2272,Z3317⟩,⟨⟨(R u78 Z806 78),Z4099,(R u78 Z806 78),(R u78 Z806 78)⟩,(R u91 Z1591 91),(R Z2459 u64 64),Z3543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3786,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u101 Z1889 101),Z2792⟩,⟨⟨(R u65 Z443 65),Z3926,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R u100 Z2054 100),(R u122 Z3091 122)⟩,⟨⟨Z617,Z4027,Z617,Z617⟩,Z1432,Z2340,Z3341⟩,⟨⟨Z823,Z4129,Z823,Z823⟩,Z1647,Z2511,Z3612⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,(R u85 Z1073 85),(R u37 Z1913 37),(R u63 Z2823 63)⟩,⟨⟨(R u78 Z492 78),(R Z3966 u15 15),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1221,(R Z2142 u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u78 Z716 78),Z4046,(R u78 Z716 78),(R u78 Z716 78)⟩,Z1501,(R u78 Z2373 78),Z3432⟩,⟨⟨Z902,Z4148,Z902,Z902⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z4154,Z922,Z922⟩,(R Z1734 u36 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u100 Z180 100),Z3840,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2839⟩,⟨⟨Z500,(R Z3972 u15 15),Z500,Z500⟩,Z1226,(R (R Z2191 u44 44) u59 59),(R u122 Z3196 122)⟩,⟨⟨(R u78 Z721 78),Z4068,(R u78 Z721 78),(R u78 Z721 78)⟩,Z1515,Z2383,Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z967 91),(R u100 Z1796 100),(R u100 Z2687 100)⟩,⟨⟨(R Z296 u69 69),Z3884,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1995 101),Z2900⟩,⟨⟨(R u91 Z546 91),Z3995,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1305,Z2256,Z3305⟩,⟨⟨Z774,Z4087,Z774,Z774⟩,(R u78 Z1546 78),(R Z2431 u127 127),Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u52 52),(R u100 Z1862 100),Z2765⟩,⟨⟨Z401,Z3912,Z401,Z401⟩,Z1180,(R u100 Z2043 100),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4012 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1421 91),(R u37 Z2285 37),Z3323⟩,⟨⟨Z811,Z4117,Z811,Z811⟩,Z1609,Z2469,Z3563⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,(R u21 Z1052 21),(R u101 Z1895 101),Z2797⟩,⟨⟨Z469,Z3932,Z469,Z469⟩,Z1202,(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u78 Z648 78),Z4032,(R u78 Z648 78),(R u78 Z648 78)⟩,Z1446,(R Z2353 u14 14),Z3372⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4135,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1653,Z2560,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4158,Z928,Z928⟩,(R u100 Z1751 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,Z1102,Z1957,(R Z2856 u127 127)⟩,⟨⟨Z509,(R Z3976 u15 15),Z509,Z509⟩,Z1230,Z2214,(R Z3208 u125 125)⟩,⟨⟨Z757,Z4072,Z757,Z757⟩,(R Z1525 u14 14),(R u63 Z2390 63),Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R u100 Z1800 100),(R u100 Z2692 100)⟩,⟨⟨Z335,(R Z3897 u15 15),Z335,Z335⟩,(R u21 Z1142 21),(R u101 Z1999 101),Z2908⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R Z1313 u58 58),(R u100 Z2260 100),Z3309⟩,⟨⟨Z794,Z4092,Z794,Z794⟩,(R u63 Z1562 63),Z2435,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3775,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1022,(R u100 Z1868 100),Z2770⟩,⟨⟨Z406,Z3916,Z406,Z406⟩,Z1189,Z2047,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z605,Z4019,Z605,Z605⟩,(R u91 Z1425 91),(R u101 Z2311 101),Z3328⟩,⟨⟨(R u78 Z815 78),(R Z4121 u60 60),(R u78 Z815 78),(R u78 Z815 78)⟩,(R (R Z1631 u28 28) u64 64),Z2482,Z3569⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z479,Z3936,Z479,Z479⟩,Z1214,(R u57 Z2080 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u78 Z698 78),Z4039,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u21 Z1456 21),(R u78 Z2362 78),Z3410⟩,⟨⟨Z894,Z4139,Z894,Z894⟩,Z1657,(R (R Z2567 u52 52) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z4165 u60 60),Z934,Z934⟩,Z1763,Z2678⟩,⟨⟨Z188,Z3876,Z188,Z188⟩,(R u85 Z1107 85),(R u37 Z1961 37),Z2863⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z3981,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1234,(R (R Z2220 u105 105) u123 123),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z764,(R Z4076 u60 60),Z764,Z764⟩,(R u78 Z1536 78),Z2409,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,(R u100 Z1845 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z371,Z3903,Z371,Z371⟩,(R u85 Z1156 85),Z2019,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z557 91),Z4003,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1373 91),(R u100 Z2267 100),(R Z3313 u127 127)⟩,⟨⟨(R (R Z801 u14 14) u15 15),Z4096,(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,(R u91 Z1584 91),Z2450,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u37 Z1875 37),Z2778⟩,⟨⟨Z429,Z3922,Z429,Z429⟩,Z1193,Z2051,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z614,Z4024,Z614,Z614⟩,(R u91 Z1429 91),Z2330,Z3337⟩,⟨⟨(R u78 Z819 78),Z4126,(R u78 Z819 78),(R u78 Z819 78)⟩,Z1641,Z2486,Z3608⟩⟩,⟨⟨⟨Z172,Z3828,Z172,Z172⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨Z488,(R Z3962 u15 15),Z488,Z488⟩,Z1218,(R (R Z2138 u44 44) u58 58),Z3178⟩,⟨⟨(R u78 Z705 78),Z4043,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u85 Z1487 85),Z2369,Z3427⟩,⟨⟨Z899,Z4144,Z899,Z899⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,Z1784,Z2682⟩,⟨⟨(R u78 Z288 78),Z3880,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z542,Z3987,Z542,Z542⟩,Z1288,Z2252,Z3301⟩,⟨⟨Z770,Z4083,Z770,Z770⟩,Z1541,Z2417,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1010 u28 28),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,(R u85 Z1167 85),Z2031,(R u57 Z2927 57)⟩,⟨⟨Z566,Z4008,Z566,Z566⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2276,Z3318⟩,⟨⟨(R u78 Z807 78),Z4100,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u91 Z1596 91),(R (R Z2460 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3787,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u101 Z1890 101),Z2793⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3927,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1197,(R u100 Z2055 100),(R u122 Z3093 122)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4028,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,Z1437,Z2341,Z3351⟩,⟨⟨Z830,(R Z4130 u60 60),Z830,Z830⟩,Z1649,Z2541,Z3613⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3832,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨(R u78 Z496 78),(R Z3967 u15 15),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1222,(R (R Z2143 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨(R u78 Z717 78),(R Z4047 u60 60),(R u78 Z717 78),(R u78 Z717 78)⟩,Z1504,(R u78 Z2374 78),Z3433⟩,⟨⟨Z903,Z4149,Z903,Z903⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u52 52) u59 59),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
