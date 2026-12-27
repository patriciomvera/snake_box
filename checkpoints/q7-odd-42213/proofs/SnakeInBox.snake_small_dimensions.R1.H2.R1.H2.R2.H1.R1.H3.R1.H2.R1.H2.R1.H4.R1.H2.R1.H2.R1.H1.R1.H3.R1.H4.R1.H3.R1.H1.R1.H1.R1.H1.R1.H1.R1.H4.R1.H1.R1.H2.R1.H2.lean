import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2752133 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118009301034107016) (lf 123709085556881) (lf 140203773386943)) (node (lf 9731956871) (lf 3959840787) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 118209782145159) (lf 12550824091) (lf 1044961022799544484) (lf 92369177608216)) (node (lf 1351717) (lf 1630279) (lf 2023635) (lf 136354475212896))) (node (node (lf 11074117765) (lf 3984766962290204639244) (lf 6174711890) (lf 3187075)) (node (lf 3422740499) (lf 101716973625493) (lf 139103053652125) (lf 3195211)) (node (lf 1286173) (lf 68723570810925) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 99517413499013) (lf 745549) (lf 16577781943) (lf 139654889193596))) (node (node (lf 11208351879) (lf 7449600047) (lf 1761433) (lf 3227927)) (node (lf 117108525703317) (lf 105015777091735) (lf 14967070935) (lf 3318163)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 16712016041) (lf 123157382692916)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 16846119099) (lf 10847144907794660253702))) (node (node (lf 84122371432581) (lf 3288703017) (lf 9224371956933029675162) (lf 3260711)) (node (lf 47832446984199) (lf 136901614280873) (lf 194620404039779) (lf 3219847)) (node (lf 53328528777241) (lf 34088887386144) (lf 1648378493358686254) (lf 123159530176596)) (node (lf 22542605918217) (lf 16040730831) (lf 1153060609606910172) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 1433773) (lf 6107603027) (lf 9445881521099197104318)) (node (lf 13892968591) (lf 12148170899) (lf 123709890977949) (lf 3350935)) (node (lf 1677901832) (lf 4094124085) (lf 61029808365639) (lf 117657945423896)) (node (lf 55528894308389) (lf 1468229558850871302) (lf 2056371) (lf 1867876))) (node (node (lf 13221798021) (lf 12684992677) (lf 1761367) (lf 3252619)) (node (lf 10403094675) (lf 846776247694688404) (lf 53332690001999) (lf 3342667)) (node (lf 88521223397525) (lf 139100906021021) (lf 57731273498665) (lf 136349911810076)) (node (lf 810742502202318980) (lf 1794255) (lf 2056315) (lf 810742502202318980))) (node (node (lf 22541666164743) (lf 11879702671) (lf 1745049) (lf 3162395)) (node (lf 117108525670533) (lf 7010591510958326464662) (lf 17114587343) (lf 3342691)) (node (lf 14966546575) (lf 140200551866551) (lf 1639378441399468108) (lf 138550545711156)) (node (lf 96218610196615) (lf 1695823) (lf 68727731888189) (lf 96218610196615))) (node (node (lf 10268778629) (lf 11215841098488869093392) (lf 53332555816989) (lf 3195179)) (node (lf 10268893331) (lf 1116994424628740248) (lf 59930162520133) (lf 83572547584016)) (node (lf 53328528744465) (lf 55531042086981) (lf 140203773255855) (lf 136353669906516)) (node (lf 468400752277372964) (lf 16040845519) (lf 1153060608667254972) (lf 468400752277372964)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 14698586323) (lf 141304359002337)) (node (lf 6493974569610265067656) (lf 1482805) (lf 139103322218709) (lf 3260741)) (node (lf 1270064574820999186) (lf 68723570860085) (lf 468430992672604198) (lf 1245208)) (node (lf 10773348923201055662084) (lf 14430036103) (lf 1126035161941164210) (lf 136354877866086))) (node (node (lf 2617319431) (lf 15906218125) (lf 51682885648406) (lf 3326211)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 69825364418639) (lf 3293521)) (node (lf 86322065875085) (lf 139100905906333) (lf 15638257893) (lf 100066832859176)) (node (lf 30239724216359) (lf 6241787981) (lf 8523833435) (lf 30239724216359))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 1794139) (lf 3293473)) (node (lf 7822230218758660702340) (lf 9076653869361651826838) (lf 53332622934096) (lf 3309933)) (node (lf 999887088542466190) (lf 17114325175) (lf 139104127590573) (lf 123157516910646)) (node (lf 127004935774343) (lf 6375989319) (lf 68727664771132) (lf 127004935774343))) (node (node (lf 11342585993) (lf 97318457376912) (lf 68725987057749) (lf 3326251)) (node (lf 100615582834823) (lf 4094124083) (lf 486445941139456068) (lf 100065222246416)) (node (lf 10805813401) (lf 14295867589) (lf 1007699) (lf 125358687682646)) (node (lf 101716168335525) (lf 53331750412305) (lf 69827243532351) (lf 101716168335525)))) (node (node (node (lf 9463472261) (lf 4094009381) (lf 981902380739747986) (lf 141304291885280)) (node (lf 7674638256168252850312) (lf 4026966052) (lf 139103322218653) (lf 3227975)) (node (lf 12550643867) (lf 4094009373) (lf 9076870068535266394310) (lf 92369446043676)) (node (lf 125905692598437) (lf 1630345) (lf 17114783975) (lf 2064508))) (node (node (lf 4765048839) (lf 4228259887) (lf 1761493) (lf 3293449)) (node (lf 117108525670547) (lf 30239925518358) (lf 15101321435) (lf 3277149)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 15638257833) (lf 138549740404776)) (node (lf 56627600613383) (lf 7315497029) (lf 16980599003) (lf 56627600613383))) (node (node (lf 9731907719) (lf 1450033) (lf 8255168603) (lf 3326245)) (node (lf 30238247673863) (lf 136901614297269) (lf 53332488618016) (lf 3309935)) (node (lf 999903581216882830) (lf 4228259873) (lf 1957999) (lf 136351656640566)) (node (lf 1035923583082487942) (lf 6375989263) (lf 141304224768189) (lf 1035923583082487942))) (node (node (lf 112709673787525) (lf 3959857203) (lf 68725987057693) (lf 3162419)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 130307497681061) (lf 125353990062096)) (node (lf 15100813465) (lf 14295801989) (lf 679987) (lf 139652339056726)) (node (lf 8560118009301034123428) (lf 14027448465) (lf 69826371108926) (lf 8560118009301034123428))))) (node (node (node (node (lf 155653) (lf 385069) (lf 15101206673) (lf 9445881521099734106334)) (node (lf 113809185431687) (lf 11289668611578937106450) (lf 105181121531399715726917660) (lf 3309885)) (node (lf 1253401) (lf 16845856923) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 29140078370853) (lf 56630687948871) (lf 2023603) (lf 138553498501216))) (node (node (lf 13221601413) (lf 11879686309) (lf 5704925252) (lf 3195139)) (node (lf 5570224147) (lf 846777897163571364) (lf 1826911) (lf 3244363)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 125906229502117) (lf 745551) (lf 16577650871) (lf 125906229502117))) (node (node (lf 11208417415) (lf 4058562945784431820814) (lf 1843413) (lf 3277079)) (node (lf 99516071190661) (lf 101717107859607) (lf 17114587355) (lf 3162467)) (node (lf 14966595735) (lf 69823216672815) (lf 1941613) (lf 126455917625396)) (node (lf 10847144912192706764806) (lf 15906611405) (lf 1144052860663316666) (lf 10847144912192706764806))) (node (node (lf 92918464454789) (lf 26941055115281) (lf 1810525) (lf 3309863)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 15504023779) (lf 3277179)) (node (lf 2214830097) (lf 4161142816) (lf 1648386740299874350) (lf 125358553464916)) (node (lf 26940786663433) (lf 14966972615) (lf 1153060609606910140) (lf 26940786663433)))) (node (node (node (lf 1204359) (lf 1532077) (lf 5704933395) (lf 9445881518900173848766)) (node (lf 927837190414786694) (lf 12550856883) (lf 139103053766869) (lf 3178821)) (node (lf 17593863946248) (lf 4094124061) (lf 61029808136231) (lf 123155503644696)) (node (lf 55528088969221) (lf 14430101703) (lf 1859795) (lf 138553766936676))) (node (node (lf 7231862348606289805445) (lf 11611185293) (lf 52232641470487) (lf 3260675)) (node (lf 14161191059) (lf 846777897163456660) (lf 69825498701911) (lf 3178833)) (node (lf 88521223397517) (lf 103915996946589) (lf 66527500754985) (lf 138548935098396)) (node (lf 1026915284316102788) (lf 14631420108) (lf 8523849851) (lf 1026915284316102788))) (node (node (lf 13745036271621) (lf 16040468655) (lf 2040033) (lf 3244315)) (node (lf 117110136348821) (lf 9076653869361651925158) (lf 9371954918371161194702) (lf 3178861)) (node (lf 14966841499) (lf 17114325179) (lf 1639370194458083372) (lf 139650057355316)) (node (lf 127005338443943) (lf 5436465223) (lf 68726792364093) (lf 127005338443943))) (node (node (lf 11342520453) (lf 97318524493969) (lf 68725718605909) (lf 3244331)) (node (lf 100615582834835) (lf 1116994424628641944) (lf 55531981545509) (lf 85771570872336)) (node (lf 6509830169) (lf 55531042021381) (lf 131407076245678) (lf 138552693194836)) (node (lf 468396903785332744) (lf 16040714383) (lf 2089087) (lf 468396903785332744)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 14295916691) (lf 141304358969569)) (node (lf 7674566190327676371080) (lf 32988906012708) (lf 123709890928797) (lf 3293509)) (node (lf 1270064576834273307) (lf 4094074925) (lf 495453140528185382) (lf 136349643374616)) (node (lf 10773348927599370608644) (lf 15503777927) (lf 17114800375) (lf 138553901154406))) (node (node (lf 4764803079) (lf 8707709976289488437388) (lf 47834259308566) (lf 3350935)) (node (lf 86321931657363) (lf 34638307581975) (lf 12913288357932669026382) (lf 3178845)) (node (lf 103914386186381) (lf 1135011022429847708) (lf 128108608659625) (lf 116559507521576)) (node (lf 56628003282983) (lf 7315529805) (lf 8523833403) (lf 56628003282983))) (node (node (lf 9740061023700435124228) (lf 16040583343) (lf 6376104027) (lf 3178789)) (node (lf 1237015) (lf 9076653868811560468630) (lf 53332622934048) (lf 3342701)) (node (lf 999903581619568790) (lf 17114325167) (lf 139104127393965) (lf 125356540198966)) (node (lf 100617059360903) (lf 7449731143) (lf 68726725247036) (lf 100617059360903))) (node (node (lf 11342651529) (lf 97318323159184) (lf 53332555767837) (lf 3178801)) (node (lf 118209782161559) (lf 8254890043) (lf 486445941139456036) (lf 116557896908816)) (node (lf 10805813393) (lf 15369609413) (lf 1007667) (lf 126458199326806)) (node (lf 101716168335497) (lf 53331750395921) (lf 69827176546398) (lf 101716168335497)))) (node (node (node (lf 10000343173) (lf 3020201997) (lf 1744981) (lf 141304291852512)) (node (lf 7674638256168252833928) (lf 99517816152213) (lf 139103053717709) (lf 3293511)) (node (lf 14698127515) (lf 8389107757) (lf 9076870068535266394278) (lf 98966515908636)) (node (lf 99517145063557) (lf 1908933) (lf 17114783959) (lf 2080894))) (node (node (lf 10134560903) (lf 7449485359) (lf 1843415) (lf 3326217)) (node (lf 117110136283283) (lf 34088551759894) (lf 140202833862871) (lf 3293533)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 16712016101) (lf 139649252048936)) (node (lf 56628540203047) (lf 7315628109) (lf 16980598971) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 3288719401) (lf 14967070875) (lf 3162407)) (node (lf 47830433718279) (lf 101717107875993) (lf 9445746397716005126304) (lf 3342703)) (node (lf 1318945) (lf 4094042145) (lf 69826438291535) (lf 138550679928886)) (node (lf 1035927981531652230) (lf 7449731087) (lf 141304224653533) (lf 1035927981531652230))) (node (node (lf 95118293082253) (lf 3557187603) (lf 68725718556749) (lf 3227955)) (node (lf 12282159239) (lf 12819341499) (lf 130307497435301) (lf 1179664)) (node (lf 15100813457) (lf 15369543813) (lf 67076786634802) (lf 125359358771296)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 141304358985967) (lf 8560081976655523119240))))) (node (node (node (node (lf 155655) (lf 483373) (lf 1728595) (lf 9445881521099734106302)) (node (lf 11745239183) (lf 12282405043) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 18143619768329) (lf 9224227824150620029082) (lf 1892455) (lf 100065759117336)) (node (lf 55528357437477) (lf 56630687883271) (lf 2056419) (lf 139653010145376))) (node (node (lf 11074183301) (lf 12685025453) (lf 6174711876) (lf 3219847)) (node (lf 369322658980085779) (lf 846777897163571348) (lf 53332690034775) (lf 3260747)) (node (lf 270233571774644236) (lf 103916399665309) (lf 1908841) (lf 125354795368476)) (node (lf 125905692565637) (lf 181425459019852) (lf 2039929) (lf 125905692565637))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 15101239449) (lf 3293463)) (node (lf 117110136316053) (lf 100617327796375) (lf 14967038159) (lf 3228003)) (node (lf 10403111055) (lf 11732696719070832541742) (lf 68726792429645) (lf 1474612)) (node (lf 10847144912193109417990) (lf 15906480269) (lf 2072701) (lf 10847144912193109417990))) (node (node (lf 9731907717) (lf 3288702993) (lf 53332555817045) (lf 3326247)) (node (lf 10256777027746147745798) (lf 833265998702641304) (lf 15436906723) (lf 3309947)) (node (lf 6509830173) (lf 4026925088) (lf 140203773452495) (lf 126458065109076)) (node (lf 26940786647049) (lf 16040714439) (lf 1153060609606779068) (lf 26940786647049)))) (node (node (node (lf 9798992004) (lf 1532079) (lf 6107619411) (lf 9408965512754617893054)) (node (lf 26940249612297) (lf 12282388627) (lf 121510733455517) (lf 3195205)) (node (lf 2147688456) (lf 8389107771) (lf 495453140528414790) (lf 125354526933016)) (node (lf 55528894341157) (lf 15503843527) (lf 1859763) (lf 139653278580836))) (node (node (lf 1105927) (lf 15906218149) (lf 52232641372183) (lf 3293443)) (node (lf 14161207443) (lf 1499191) (lf 69825498701903) (lf 3211601)) (node (lf 103914654638235) (lf 139100905971885) (lf 66527500738601) (lf 139648446742556)) (node (lf 1026919682631049348) (lf 1679437) (lf 8389615707) (lf 1026919682631049348))) (node (node (lf 22541666164741) (lf 12819226791) (lf 1843353) (lf 3293467)) (node (lf 117110136283269) (lf 9076653869361651925142) (lf 1843297) (lf 3195245)) (node (lf 14966513807) (lf 12819292335) (lf 1639378441399271468) (lf 116560447045686)) (node (lf 100616656707719) (lf 6376005711) (lf 68727664902236) (lf 100616656707719))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 51133398294557) (lf 3260715)) (node (lf 10268893319) (lf 1116994424494424216) (lf 57731139018789) (lf 92368640737296)) (node (lf 6509830161) (lf 1459212463857246212) (lf 139654017433774) (lf 139652204838996)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 69827243663455) (lf 468400752277372936)))) (node (node (node (lf 4630618117) (lf 4094042157) (lf 14698602707) (lf 141304224751841)) (node (lf 7674638247921714299016) (lf 4026966066) (lf 139103322218701) (lf 3342661)) (node (lf 1270064576834265106) (lf 4094074909) (lf 128108608413863) (lf 138548666662936)) (node (lf 99517413531813) (lf 1630405) (lf 16712130791) (lf 139653412798566))) (node (node (lf 2617434119) (lf 1433647) (lf 51682885550102) (lf 3178761)) (node (lf 99516071190675) (lf 34088551858214) (lf 12913288357382577635406) (lf 3195229)) (node (lf 121506572230797) (lf 1564735) (lf 16712016103) (lf 123156577386536)) (node (lf 30239321546759) (lf 5436448781) (lf 13946306041455445753914) (lf 30239321546759))) (node (node (lf 84122371432583) (lf 16040452239) (lf 8255152219) (lf 3227941)) (node (lf 30238247673875) (lf 101717107974313) (lf 436900847076114464) (lf 3211631)) (node (lf 999903581619568782) (lf 4228358193) (lf 130307430383788) (lf 126456051843126)) (node (lf 127005875364007) (lf 5302181903) (lf 141304224768237) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 68725987057741) (lf 3244337)) (node (lf 12282159251) (lf 4228341811) (lf 468429893160960036) (lf 117657408552976)) (node (lf 15100813469) (lf 13758931077) (lf 811091) (lf 1753174)) (node (lf 128105521160359) (lf 1513254010252525584) (lf 69827176546366) (lf 128105521160359)))) (node (node (node (lf 11074084997) (lf 7315234853) (lf 51132995625029) (lf 141304157634784)) (node (lf 1204243) (lf 103916265447589) (lf 121510330736797) (lf 3342663)) (node (lf 14698373275) (lf 8389107741) (lf 8781695141208057757862) (lf 100066027552796)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 17114783927) (lf 138555109113976))) (node (node (lf 11208302727) (lf 4228243495) (lf 15101255833) (lf 3244301)) (node (lf 86321931657349) (lf 101717107957927) (lf 15101321423) (lf 3342685)) (node (lf 8117414157133615939724) (lf 8523341879) (lf 136904835899561) (lf 100067638165556)) (node (lf 56628540137479) (lf 15906513101) (lf 17114816731) (lf 56628540137479))) (node (node (lf 10268778631) (lf 26941189333009) (lf 14698569883) (lf 3211559)) (node (lf 47832447000599) (lf 136901614297257) (lf 1859683) (lf 3252619)) (node (lf 18143888220177) (lf 4161241136) (lf 69826438291503) (lf 139650191573046)) (node (lf 1384489) (lf 4058707078566841466894) (lf 141304224653501) (lf 1384489))) (node (node (lf 112710479126669) (lf 3959873587) (lf 51132995575837) (lf 3309875)) (node (lf 14429642887) (lf 16845873339) (lf 1062977070778040516) (lf 139647641436176)) (node (lf 88521223381137) (lf 125908377247941) (lf 2056439) (lf 126458870415456)) (node (lf 8560118005452542083208) (lf 15101206733) (lf 141304358887615) (lf 8560118005452542083208))))) (node (node (node (node (lf 141838207991812) (lf 163831125229612) (lf 5839167571) (lf 9445881521099733975230)) (node (lf 13892722831) (lf 12550840499) (lf 139103322218715) (lf 3277119)) (node (lf 2147688470) (lf 1548349) (lf 61029942616135) (lf 116558433779736)) (node (lf 29139809902597) (lf 1468220762757849094) (lf 2056403) (lf 126459138850916))) (node (node (lf 13221666949) (lf 15906250925) (lf 990909030104334484) (lf 3227907)) (node (lf 10134659219) (lf 828761849185206420) (lf 69825498701915) (lf 3293515)) (node (lf 414348759850500108) (lf 139100906021045) (lf 66527500755045) (lf 1277980)) (node (lf 125906229436549) (lf 1794253) (lf 1153058410315186360) (lf 125906229436549))) (node (node (lf 1122313) (lf 12819243183) (lf 2040021) (lf 3326231)) (node (lf 99516339626117) (lf 105015642742935) (lf 17114587351) (lf 3309923)) (node (lf 14966546583) (lf 12819325111) (lf 68726792429613) (lf 136351522422836)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 68727732019293) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 3288670225) (lf 68725987057755) (lf 3162411)) (node (lf 10256777044238822162438) (lf 1116994424628740264) (lf 1876069) (lf 3342715)) (node (lf 2214797329) (lf 1613893) (lf 140203773452463) (lf 1736788)) (node (lf 57727649128457) (lf 13893165199) (lf 1139548160517701820) (lf 57727649128457)))) (node (node (node (lf 1089541) (lf 12483674284) (lf 5839151123) (lf 141304359002361)) (node (lf 44533509398537) (lf 12550824083) (lf 139103053766813) (lf 3227973)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 495453140528414758) (lf 126454038577176)) (node (lf 55528894275589) (lf 15503909063) (lf 1728691) (lf 1884262))) (node (node (lf 1543577607) (lf 15906349229) (lf 51682885648454) (lf 3318163)) (node (lf 14161240211) (lf 34638307680295) (lf 69825364451415) (lf 3244369)) (node (lf 121506840682651) (lf 139100905971869) (lf 136904835916005) (lf 98967321215016)) (node (lf 1368103) (lf 5436448837) (lf 8389615675) (lf 1368103))) (node (node (lf 22541666230281) (lf 11745419407) (lf 2039961) (lf 3326235)) (node (lf 7822122132367603810436) (lf 9076626847213796245654) (lf 53332690051105) (lf 3244397)) (node (lf 855771900466610318) (lf 140200551833775) (lf 139104127590605) (lf 117659958689846)) (node (lf 127005875314855) (lf 7449747535) (lf 68727664902204) (lf 127005875314855))) (node (node (lf 10268844169) (lf 97318457409704) (lf 53332555767885) (lf 3309867)) (node (lf 12282175639) (lf 4228358203) (lf 59930162274341) (lf 98965710602256)) (node (lf 10625756950164750401552) (lf 1459221259950268420) (lf 1007715) (lf 123159664394326)) (node (lf 468400752277356552) (lf 1712209) (lf 69827243663423) (lf 468400752277356552)))) (node (node (node (lf 4630814725) (lf 7315267629) (lf 14430134419) (lf 141304291885304)) (node (lf 7674638256168252850316) (lf 3557179428) (lf 123709890863261) (lf 3211591)) (node (lf 10537361555) (lf 8389107765) (lf 131407143297191) (lf 139648178307096)) (node (lf 95119098552453) (lf 1712327) (lf 16712130743) (lf 2031736))) (node (node (lf 4764917767) (lf 3288719399) (lf 9076798001593970114710) (lf 3211529)) (node (lf 99516339626131) (lf 34088551858198) (lf 140202833862875) (lf 3244381)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 136904835915945) (lf 1376296)) (node (lf 56628540153895) (lf 6241755205) (lf 17114833147) (lf 56628540153895))) (node (node (lf 92918464454791) (lf 8781505959783715618958) (lf 6376087635) (lf 3309861)) (node (lf 47830433718291) (lf 101717107974297) (lf 53332622835744) (lf 3285391)) (node (lf 999903581619536014) (lf 4228358177) (lf 138554371571884) (lf 1490998)) (node (lf 127005875298439) (lf 7449862223) (lf 141304224768221) (lf 127005875298439))) (node (node (lf 86321394720901) (lf 3691421747) (lf 53332555702301) (lf 3309873)) (node (lf 14429642899) (lf 4228341787) (lf 486445941139210276) (lf 123154966773776)) (node (lf 10805780625) (lf 15369674949) (lf 811059) (lf 136353804124246)) (node (lf 6789194545579406164104) (lf 15101206735) (lf 69827176415294) (lf 6789194545579406164104)))) (node (node (node (lf 13221568645) (lf 7315365933) (lf 50583239802948) (lf 3162371)) (node (lf 1812127763) (lf 103916265447573) (lf 139103053717661) (lf 3162443)) (node (lf 981886983818403986) (lf 33538661785629) (lf 9076843046387410583718) (lf 116558702215196)) (node (lf 125905424130181) (lf 647245) (lf 16577781975) (lf 139654620758136))) (node (node (lf 13355786375) (lf 7449468967) (lf 2040023) (lf 3211543)) (node (lf 99516339658901) (lf 105015777091751) (lf 17114603743) (lf 3211615)) (node (lf 8117414155484147122316) (lf 8523341871) (lf 15638241449) (lf 116560312827956)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 17114816699) (lf 10846928735012546469894))) (node (node (lf 11342520455) (lf 3288719377) (lf 16846119067) (lf 3227943)) (node (lf 47832446984211) (lf 101716973658265) (lf 6913040483) (lf 3187075)) (node (lf 2214830105) (lf 4161241120) (lf 61029808201775) (lf 117661971955796)) (node (lf 26940786663461) (lf 14966989007) (lf 139104127525053) (lf 26940786663461))) (node (node (lf 112710479093893) (lf 3691405331) (lf 68725718556701) (lf 3178813)) (node (lf 14429905047) (lf 16845889723) (lf 1062977070778040484) (lf 85772107743256)) (node (lf 1008894837687255184) (lf 125908377182341) (lf 2023651) (lf 1835104)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 140204578824383) (lf 8560118009301034123400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e1c184a9085d 0xb26164858305a1 0x31c0d0832b0555 0x1e9614282cc85a3) (w 0x1e9e063819b0555 0x10c23d4c5ab0bed 0x15c420f47ab880e 0x15c42fb47ad8b9a)) (q (w 0x1ec629c839c8f5f 0x17602e80690019 0xad2034c2770529 0x64410383430362) (w 0x188431486530cd6 0x1ece003861f0c4e 0x146a3dac2550115 0x41a3dbc5830b1a))) (q (q (w 0x15cc15b47b981ba 0x1ef62bc84308f77 0x17823dfc277056d 0x101c21047c18b6e) (w 0x45c05b81368f87 0x3a4076800c8f8b 0x1f2618a82948f8f 0xa2c08f47cb8af2)) (q (w 0x1b5c33047cd851a 0x1f3e26f850c8cc3 0x1e023e8c4490ed1 0x1c2a3e9c44f089a) (w 0x1f4e3e987130896 0x17923eac6e10d41 0xcb42f247d78b6e 0x1dba3ecc6110b6e)))) (q (q (q (w 0x1123edc44d0882 0xd4416447dd8722 0x16741a882cc8fbf 0x1f8e1c7851e8fc3) (w 0x10bc3f2c5710be5 0x1fa62db85e28fcf 0x83a3f5c2850fc1 0x11243a647ed832a)) (q (w 0x1fc619e85f68fdf 0x38a3f9c6110fad 0x31438f47f58c7e 0x160c15247f78e36) (w 0x1fee22687228ff3 0x13523fec277052d 0x18bc32244d58946 0x178e2c485e28c5f))) (q (q (w 0xe9433786c10d4d 0x7341674645840e 0x200614482a48fff 0x2ec00648038176) (w 0xf541ed87e6900b 0xf6e1c8800c87ab 0x1f9e23183070bc9 0x19c2093c127024a)) (q (w 0xb32338c2070c66 0x73416448078b3a 0x202e19785e49013 0x1cfa320c6dd0c81) (w 0x1fde3fb80bf0182 0x2036246849d0755 0x83a323c6330c8d 0x16dc405480f8446))))) (q (q (q (q (w 0xcbc1524811893e 0x20560e382c89027 0x109a1a4c349041d 0x6741bb82a90b1e) (w 0x164c30785a6902f 0x206e17085a69033 0x108a40ec5430bd1 0x16c42fb481f880e)) (q (w 0x208e24783aa9043 0x81a412c5790845 0x1264405466f8cde 0x20a63d78430904f) (w 0x204a415c5a3059d 0x3ac0064813850a 0x33440240eb81e2 0x20b62d585d0900b))) (q (q (w 0x32417c33d0569 0x155a418c0bd0166 0x116c26545578782 0xf8e0ab814f07c6) (w 0xeaa22dc3770a01 0x1f5436a48338822 0x20de2b08835874a 0x180a41cc18103d1)) (q (w 0x1b7431346038b6e 0x20f6003866b1077 0x20fe193832d041d 0xe94003883b0d45) (w 0x5640b987cc9077 0x7aa420c2cd02ae 0x18943fa4843802e 0xa9a312c0070c46)))) (q (q (q (w 0x9dc14947f58fda 0x211e36e86a2908b 0x10ba424c285054d 0x123c230484b8956) (w 0x153c27e484d8236 0x214619e8362909f 0xa3e14785bb0b21 0x83a429c2770569)) (q (w 0x208a194c3290662 0x9c1e348238942 0x215e0c484f490ab 0x2c2318c6330c61) (w 0x15d427846338512 0x8a41074859883e 0x1e9415382a5068e 0x2dc006485b850a))) (q (q (w 0xa2c2c8485d818e 0x200605b880090bf 0x7a2430c0b71025 0xa2c10748638312) (w 0x219e063881290cb 0x214a434c5ab0b99 0x11cc210486b867a 0x21be2a9820e90db)) (q (w 0x1a2438c16b09a5 0xc5c14a4873862e 0x21de18b85d090eb 0x83a43cc4470ecd) (w 0xb843a2487b8b7e 0x21fe2d5887690fb 0x189e3148627000d 0x54a314c16b0219)))))) (q (q (q (q (q (w 0x101c42548818232 0x2216027810a9107 0x41a443c6710db5 0xee42e6488981a6) (w 0x75443282cc9117 0x223e14282a2911b 0x223414582ff0b21 0x83a448c1d5041e)) (q (w 0x20f410348938396 0x22560d1888e907b 0x140244bc2d91091 0xa5244cc18106ce) (w 0x21dc18b889b8ae6 0x81a44ec47110ef 0x15bc278466b8cd6 0x1a8e35183a4913f))) (q (q (w 0xc961958325041d 0x1fd62c482fd0fe9 0x107c450c5710ba1 0x1e6c30787989147) (w 0x229e08d8460914b 0x1092454c5bd0986 0x9415248ab88e6 0x22be11482a4915b)) (q (w 0x223a458c07b0465 0x46418248b385b2 0x22de16c87a4916b 0x17da45cc55109fd) (w 0x22f641788bb8ae6 0x187e310861f000d 0x10ca310c47309a5 0xd4430648bf81ba)))) (q (q (q (w 0x230e20388be9183 0x1082462c4710f85 0x23143ba48c788e2 0x42a464c38f0f32) (w 0x171445248cb81b2 0xe04203884b119b 0x234608d83aa919f 0xe3c46488cf0ee9)) (q (w 0x234e2db8604919f 0x1c443ba80dd0ead 0x220c3cd48d5871e 0xafc46983810eea) (w 0x233c2d3851711aa 0xe3c28a85951192 0x220e0b581068a2b 0x41a464c4070865))) (q (q (w 0x1456388816b0a2a 0x221a467c86d0e59 0x17dc12085610672 0x145443c48d58be6) (w 0x235e13b82b88a2b 0x173a1bfc37f0a01 0x15cc2e848d9862e 0x9d414a48db852a)) (q (w 0x192636f864891bb 0x164246fc8730ead 0x2c2470c413051a 0x239605c88e3822e) (w 0x24a473c413051a 0x113c28a48e980c2 0x23ae44385608a2b 0xc0618183010b21))))) (q (q (q (q (w 0x12d41d287d50d7d 0x12d603b88e88607 0x10ca045c24f0115 0x8a419947d581a6) (w 0x12ac2d587f091d3 0x23be225877e91db 0xd92478c2d90b4d 0x11fc2e848f3862e)) (q (w 0x23de2bb84f291eb 0x11fc3e148f9852e 0x23f6044815491f7 0x108247fc0850131) (w 0x22b4459490188fe 0x3e400648ad850a 0x1a36370868c9207 0x1912482c3e50ad9))) (q (q (w 0x1442483c55b0aba 0x138c28d49098aea 0x15641c085229217 0xa9417d88e8921b) (w 0x2fc15548e9854e 0x24460ea82ca921f 0xaaa484c9090865 0x26a489c01b003a)) (q (w 0x203a48ac20f0456 0xfc28f480f848e 0x245e2c682a2807f 0xa9a48cc5990a3d) (w 0x18c4003491b8b1a 0x247629687888c63 0x26248fc08502ad 0xd3c1a449218102)))) (q (q (q (w 0x248e10683328693 0xb2a492c1a7054d 0xd3c302892784a2 0xb3a494c59d0b6e) (w 0x93614287a5049a 0x24ae2be85bb041e 0x1e92496c4df0a1d 0x22bc153492f8b42)) (q (w 0x24c613386fa915f 0xd34164824f02ad 0x24d601081409267 0x9ba49bc4df0a21) (w 0x93442d49398446 0xfb604383ec90b7 0x24a61428929107d 0x24ee01e80410121))) (q (q (w 0xb2a49ec0ab0b21 0x16ac2fa493f8086 0xe94423868e9283 0x3bc3f0484786de) (w 0xd2c3034943850a 0x182a4a2c87b041e 0x1e62304c6090afa 0x6aa305c7271202)) (q (w 0x1ed24a3c0210456 0x10404547b587d6 0x22de2cb88b68117 0x250a478c59711e1) (w 0xb64456494385ae 0x5f60be84b4915b 0xf5225ac5a11119 0x168444843d58962))))))) (q (q (q (q (q (q (w 0x18b63168006911b 0x1a311c623000d 0x199c10340078c56 0x199e33482068c57) (w 0xa0a103c66d040d 0x19f414146698cf6 0xa0e33c82828cdb 0xe9233cc69f0749)) (q (w 0x1a941d2467b8d42 0x1a7e35383a48cfb 0x13821d2c6a90749 0x1b2427046a18d8a) (w 0x1a9e36384e08d4b 0x16d2270c6c309c1 0x1b9c2da46a98dc6 0x16d637285b48d87))) (q (q (w 0x18aa32dc6df0cb5 0x1b7c141462b8dbe 0x19e636f86788507 0x1ad2270c6df09c1) (w 0x1b8436646b58dc2 0x188e37086228d8b 0x19ea333c6e10ccd 0x1b7432a467b8dc2)) (q (w 0x197e36e865e8cab 0x1a62347c6dd0d1d 0x1b7433446998dba 0x1a8636e86a08cd3) (w 0x1a348c6d70d21 0x1b5c10340078dae 0x19f636b867c840f 0x193231cc6c10c71)))) (q (q (q (w 0x1b04328464d8d82 0x1a4e36086928ca3 0x1ac234dc6c10d35 0x1b0435d46b18d82) (w 0x18b6360862c8d77 0x196234fc6c10d3d 0x1a2432746598d12 0x199634486648c9f)) (q (w 0xb2231dc6890c75 0x15dc14b44b5896a 0x1b060c488f88d13 0x1b1e13d82791079) (w 0x1b2614c8295030e 0xa9c457801d0355 0x1b5e2d0851e8d9b 0x23a416546dd839e))) (q (q (w 0x1b8611785e48dbf 0xccc15246e38aaa 0xcce2c485bf115e 0xd922dfc349100d) (w 0xee432246e5862a 0x1b9e27984f5042e 0xa14448c19b054d 0x2526293878e91f3)) (q (w 0x1fc2371c6e30bc1 0x94151494b8b66 0x102c204883a929b 0xa524a8c049129f) (w 0x6e441e4825904a 0x16dc303483d8366 0x25560d781e892a7 0x20824abc0d50c4d))))) (q (q (q (q (w 0x27c0884821894e 0x15542c485e6813f 0x251c03d807d0552 0x6dc49641118282) (w 0x1c32180e692b3 0x256e14388b48c87 0x16e426084151099 0x105c07b80b08983)) (q (w 0x2c605b81170512 0x434210804d12a1 0x35408340f788e6 0x254613f82b6909b) (w 0x119420f495d81aa 0x258625384d292bf 0xada4b1c4631039 0x13a42bd49658af2))) (q (q (w 0x25a62dd85e492cf 0x25ae19182070d01 0x6aa4b0c46912c1 0x6dc288496d8446) (w 0x25c62b982b492df 0x26a4b9c1b50571 0x24824bac07700ca 0xfe404d492180b2)) (q (w 0x25de03b80650756 0x25e6040807b0121 0xeac1ff80790135 0x105c20a800d00ca) (w 0x93c0ec8517086e 0x55c3068081010e 0x3fc263835105a6 0x3644ab40798b36)))) (q (q (q (w 0x25ee0f1810a92af 0x17424bec47109b1 0x166c306497f8b5e 0x25d4490800c9303) (w 0x240e08089029243 0x260e11c823b0be9 0x261611c823b0bf1 0x19e44c3c4090841)) (q (w 0xecc1e6854d0d96 0x85c0b584d909a6 0x1ab633d86ac9313 0x262e356826707e9) (w 0xaac154828505d5 0x42c01a81ea931b 0x261c4c5498f8092 0xf344c4885906d2))) (q (q (w 0x261e0b584d909a6 0x1532356c6ad07e9 0x85c4c4c6790d96 0x8dc4b889829317) (w 0x85c2a649718472 0xe2e1c583aa9323 0x4324c9c4390ecd 0xd444a9499583ca)) (q (w 0x2666026810c932f 0x19aa4c3c9871325 0x17d24cdc2f50cd2 0x15dc288499d8ac2) (w 0x268626f857a933f 0x151c4d1c2150ba5 0x15141b48858934b 0x26a635883f4934f)))))) (q (q (q (q (q (w 0xc344bf49ab8cde 0xebc44f85cc92ff 0xf344d5489f8a8a 0x96c4bf84d9113e) (w 0x261c133816b134a 0xdc288489f90e2 0x8ec11b892c930f 0x26ae26f84f2934b)) (q (w 0x10842128369129d 0x26be1eb850c935b 0x10e43b649b187a2 0x261e01a89869367) (w 0xdb233ac6270ce9 0x137c278436d875e 0x26de41f82a8936b 0xe861d183a107e9))) (q (q (w 0x26e61db83bb09ed 0x26ee15485890bc9 0x26524dec3bb1315 0x1b544ce49bf82d6) (w 0x15bc322867b0672 0x26fc4dc84f31356 0x227c22984ad137a 0x1b4a36ac26104b6)) (q (w 0x20824cec9910ce2 0x27064ce89bd0672 0x13cc4d5856f11a9 0x267427948d59382) (w 0x17e42f983390ade 0x26fc1d888d5079e 0x5ac44f86d509ae 0x17da36ac26104b6)))) (q (q (q (w 0x267619c88d58b66 0x261a4dfc3bb09e1 0x26ac0e249c189be 0x1e40b987269387) (w 0x16dc37d899308e6 0x1e6414282590f36 0x227c13381dd0eae 0x78c08640798daa)) (q (w 0x15dc3378337056a 0x18b4369899109e6 0x26e4130825b0c62 0x263c08380d51332) (w 0x5ac44f8079132a 0x135c1e785f280f3 0xce41af41e3895a 0x1e423889928dab))) (q (q (w 0x7541694079913e 0x232e02488ca913f 0x108203cc0790f11 0x85c4d149958146) (w 0x27160f183449347 0x87c0f4898f1385 0x1a1c3338661030a 0x1340f746618d0a)) (q (w 0x78415c49c38316 0x7a41598106938f 0x271433d49c9830a 0x15bc4c781c50cba) (w 0x87c0f489ab09e6 0xbbc330896b030a 0x1194239846f08e2 0x31c00646618522))))) (q (q (q (q (w 0x26343c7872703ae 0x27408380d305a6 0x1d5c30f85a3050a 0x24b433f80490302) (w 0x8f4191810d03d2 0x40c33082030482 0xcd418381dd0522 0x270c1b2836305de)) (q (w 0x1e44c9847308e2 0x1a044e483228cc3 0x198442688cb000e 0x270c4c9847108e6) (w 0xa441b2836305de 0x17da003c16b00f2 0x3fc1694661866a 0x1a0602489ac8cff))) (q (q (w 0x21661d783b310b1 0x107c22c84ef0b99 0xd4313894f0d46 0x42c0f781ed132a) (w 0x11661e689990d02 0xbbc11e818512d5 0xd941b181ef03da 0xf3422c868101ee)) (q (w 0x266426c84d310b2 0x116625685f681ef 0x3da2d9c5b30be9 0x264c00380790522) (w 0x1eb2003c78902d6 0x152a03cc3af0766 0x191207bc69f0da2 0x247400346818766)))) (q (q (q (w 0x1b5618686d4800f 0x263e12d82610cdd 0x2656065832f1319 0x1dd24e1c33f06c5) (w 0x5cc4904007800e 0x27161a2835e9243 0x19124e4c6870689 0x102420f49cb933a)) (q (w 0x273e2dd85e6939b 0x1582003c0070f2d 0xf4c28849d18db2 0x6dc26f852912b2) (w 0x27562ac85f293a7 0x6aa4ebc3cd09a5 0x6ae16c888f115a 0x276625684a70d3d))) (q (q (w 0x276e25684a70d45 0x1f824afc40912bd 0x277e14289dd81fe 0x13624f0c47109a5) (w 0x11e426949e387e6 0x34c1c0843693cb 0x10dc2c5851e93cf 0xaa44a3813693d3)) (q (w 0x27b61fc83aa93d7 0x179a4a6c94d0549 0x10fc00349ef845a 0x27c62d585f2800f) (w 0xa92488c34d1221 0x1dd24f9c0cb064a 0xf842b64007800e 0x27d64d2836287c3)))))))) (q (q (q (q (q (q (q (w 0x1b424d8c9b109ad 0x27de2a5836f0d26 0x15162a283690f59 0x7ea4ebc9d709b1) (w 0x6ec15a49f9808e 0x6f415c41bb8676 0x19ac316895713f7 0xf2c28649578cde)) (q (w 0x26c64d889fd879e 0x27fe04c8019012d 0xb2a500c26506c9 0x150c2e94a03838e) (w 0x281e1b58424940b 0x152a504c0ad0831 0x28363158a0b8d96 0xa92507c1650c41))) (q (q (w 0x128c2174a11817e 0xfe01e803e9427 0x140250ac46309a5 0x1a2c1b7491b9236) (w 0x1ed43064a178c3e 0x28662a885e68f6b 0x169a3dac5890f69 0x145428d4a1b8b2a)) (q (w 0x91404845158a32 0x94c4934a1d810a 0x287e07d800c924f 0x24fc45b4a2181ea) (w 0x76249fc2850b2e 0x138c28a40438086 0xf72297c5950a5e 0x249c43d43d587aa)))) (q (q (q (w 0xf761a486090c0e 0x762511c0210121 0x12442f44a25848a 0x22561958894944f) (w 0xb3a514c0c71249 0x51c09c4a2b81f6 0x268c1b241438286 0x115c21041478636)) (q (w 0x584083445788a6 0x28b62558a0e9347 0x1462517c25502ad 0x28c62cc8565071a) (w 0x28ce16f819d0555 0x182227dc4fb084d 0x127c2f34a35897e 0x209e2db8826946f))) (q (q (w 0x43a51cc54f0bcd 0xd7a036c17700da 0x99c1b14a3b862e 0x28fe1e08554947b) (w 0x10da1f4c3e90ad9 0xcf415b4a4181fa 0x9dc3e44a4384ee 0x16ec22f811e948b)) (q (w 0x291e2a18a3688bf 0x41a524c4e30a01 0xcf41ae4a4b82be 0x293e06e8a42949b) (w 0xd7a528c3170ba5 0x73c0fe4a53862a 0x295e1a882d294ab 0x158a52cc16d06c9))))) (q (q (q (q (w 0x16744604a5b847e 0x29760d785109183 0x71252fc1cf059d 0x167452b4a618cbe) (w 0x298e16a82a494af 0x299616a819d1091 0x256a533c7bd0571 0x2f4006495b8696)) (q (w 0x29ae125856c94d3 0x29b60ce82870545 0x1462537c5a10595 0x114c1d24a718b32) (w 0x168442f4a738776 0xa601481a890bf 0x1434288823f037d 0x29de27186dc94eb))) (q (q (w 0x135a1f6c3f907d9 0xca44e74a79820a 0x11c445149cf841e 0x20fc50c820e94f7) (w 0xeaa50cc34d068e 0x83a1fbc3f707fa 0x17942f0822f05f6 0x149422d891c94fb)) (q (w 0x8400c81f694ff 0x9400d81f68033 0x1b1e36382948037 0x1892540c06f021d) (w 0xa6413b827b002e 0x9b40fd4a83852a 0x29da542c063032e 0xfac2b54a778a66)))) (q (q (q (w 0xe42194a8784aa 0xe22544c0e10572 0x12ac4144a8b8796 0x1a7c2da4829867a) (w 0x2a3e17f893c951b 0x224200dc2250035 0x16844884891819a 0x2a4612381f89223)) (q (w 0x2a4e0e3834d0591 0x10c2485c1d51215 0x1ac436c47e58fca 0x17cc0f1856107ea) (w 0x5ac26b84d30762 0x13c0864a958956 0x2a660d188b8952f 0x14254dc1dd05d5))) (q (q (w 0x161c21b4a9d8c76 0x169a550c60d153f 0x17ca309c5930c26 0x173a551c5ab0956) (w 0x16c0874aa58a96 0xddc2134aa781e2 0x1f561c087d49553 0x155240ec3071039)) (q (w 0x43a555c3c50462 0x15042d34aad80e6 0x109a557c59705ba 0x9ac47f4ab18b0e) (w 0x2ace1d8848491ff 0x212a55ac4ab10e1 0x2ade0f183cb0ae2 0x22d2485c5a11215)))))) (q (q (q (q (q (w 0x100c4ba4ab98516 0x24fe16c893e9577 0x24da55ec2d511f1 0x149c49649378a4e) (w 0x270629389c0957f 0x2a9a28ac5950a29 0x16dc1994aa785b6 0x2b0629389aa8667)) (q (w 0x28f22a2c47b0a89 0x16741ee4ac382ce 0x9c4104827287bb 0x14742bf852084e3) (w 0x1476294895884e7 0x2162290c47b134d 0x11ec03c48598762 0x25660c487fc80f3))) (q (q (w 0x269e232846f0749 0x13ea42bc4df10ad 0x17942f489bb0b0e 0x13ee065832f093e) (w 0x161c1168a3f084d 0xcbc40589bb0bd2 0x5024ddc49f0196 0x2aae2f48a3f9556)) (q (w 0xa5a562c9a503d1 0x1240f54ac7831e 0x18443014ac98372 0x165c16e85a69597) (w 0x2b3e2318420959b 0x13942c84ad18bc2 0x2b5635886d095a7 0x9a24cbc59d132d)))) (q (q (q (w 0xbc415a46758cea 0x3740844ad785de 0x1d6c4a187a095b3 0x284256dc7490e2a) (w 0x35c2184a1185be 0x2b7e1c1883a95bb 0x2b863d5842f01ae 0x12ce33d86bf0965)) (q (w 0x55c0ac8171023d 0xe94235841e823f 0xae235fc631142e 0x107a571c0df04fe) (w 0x2ab2445c47b1116 0x84c0c94ae585be 0x2ba62b3827295cf 0x1532575c5670c19))) (q (q (w 0x2bb627a84f1043a 0xa145314aef8aea 0x28060b38a0094c7 0x39247ec35311f9) (w 0x39615b82b5006a 0x2bc62d884af0be5 0xe223ddc7bb0be9 0x12c43224af38d3a)) (q (w 0x9e414a4af5895e 0x10041fd83aa95ef 0x2be630889968803 0x134a2c5c58b084d) (w 0x1d6a1d8c4d70762 0x1ae257dc71505b6 0x2bfe5598afd8cfa 0xec435682650c89))))) (q (q (q (q (w 0x14cc28d426589ae 0x1532580c4e3039e 0x137c42b84f30772 0x71c16743b98312) (w 0x179c4e7857d0b12 0xb3c0e3820e90af 0x2c0e2be85890b76 0x195a31ac61f0c69)) (q (w 0x1d72582c1910c5a 0x169e56685a70b26 0x134a566c4b10bf1 0x11545464b078956) (w 0x134a546c57b135a 0x17e2584c4a508ca 0x1aa62bd86a90956 0xd7c1b28337131d))) (q (q (w 0x27960b289e49617 0x2c3615c85770a1d 0x32587c189052d 0x14e428d4b1180d6) (w 0x502589c58d0b06 0x93258ac231045e 0x81c4e44b1785ae 0x2c6616a888e9393)) (q (w 0x2c6e25484a50d45 0x21922b0c23b0ac1 0xb241668865838e 0x16fa58ec2dd0b2e) (w 0x2492432c2c910ca 0x183258fc0c305ae 0x168452f4b218692 0x224616a889094bf)))) (q (q (q (w 0x2c8e13b80dd056d 0xe22592c5a11601 0xb3a593c6a30d32 0x6dc42940f381e6) (w 0x2cae070883a9653 0x10e16580430599 0x2bca596c38104e5 0x15e445f4af38c62)) (q (w 0xa427e4b2f8572 0x37c218402989fe 0x2cce31284329663 0x22fa59ac3cd1075) (w 0xb224b2c0dd12ca 0x2ce616d8b3781de 0xaea59dc2850595 0x87c2794b3d885a))) (q (q (w 0xc4c3384b3f8432 0x9ec41e4b418612 0x267c4174b4384f2 0xc6c322499f836e) (w 0x61c0f74b45861a 0xcd406982d2968f 0x18d631a80509693 0x24261c280e11211)) (q (w 0x19aa5a5c16b06c5 0x11ac2e64b4d8caa 0x9641b14b4f8b5a 0x2d4e2c182a296a3) (w 0xcf44cf8b3d1179 0x16ac2e7499f836e 0x2d562338906967b 0xa4a5abc1810531))))))) (q (q (q (q (q (q (w 0x9f415a4b598312 0x273623589cc96b7 0x2d760c2826103dd 0x104c14680f511c9) (w 0x2d7e06b810891cb 0x2d860c5836b09e9 0x2d8e0dc8385126d 0x19c25b2c3390b65)) (q (w 0x1343164b67847e 0x36c3184b69821a 0xb543d24b6b81ae 0x2dbe1b3881e96db) (w 0x28ea302c61d0c09 0x3743d54a3b82d6 0x36c009863096e3 0x2cba5b9c10d01ae))) (q (q (w 0x2cbe06e80330062 0x44a5bac40309b5 0x199c32e42f785ee 0x2de619a835e96ef) (w 0x7025bdca0100a5 0x18743044b7796ee 0xcfc19c866e96fb 0x222e203888a96ff)) (q (w 0xaea5c0c3d30749 0x2fc5724b83835e 0x2e1e2b7850e970b 0x214a4f1c47513c5) (w 0x24225c4c35d03be 0x90428741bd837a 0x77c1494b8b847a 0x2e3e14688e2971b)))) (q (q (q (w 0x21b251ec16d1479 0x4225c8c7c90af2 0x7b25c9c04901b6 0x2e561c480330072) (w 0xe9434b8b6b0866 0x20437d4b978cf6 0xb4c02283351586 0x2dc006839303ae)) (q (w 0x2e6614285a1018e 0xd945cdc31916fd 0xf4c4c785f9173b 0x18b4258842f133a) (w 0x2dac06b80db074a 0x11b40af879b020e 0x2e6430587270fe6 0x1cdc3c4871106d6))) (q (q (w 0xa7c2d282eb0efe 0x108421183b708c6 0xd1c182429f880e 0x83c1d581170b82) (w 0x214043800d064a 0x2be22e0c2850102 0x2c9c2194af9897e 0x2e8600b81ee973f)) (q (w 0x170247ac31d11e9 0x322e0c07b00fa 0x75c08b808b1576 0xd4452b815302ae) (w 0x27c43cd84bf1577 0xf241d183d30906 0x1a7435e8175172a 0x14143d5842f16d6))))) (q (q (q (q (w 0x108421183b70efe 0x2aea5d1c121080e 0xf24258879b02ea 0x2e8c2518457172e) (w 0x108c1db877f0a0a 0x1e6a55dc4070842 0x18b45d1c7f316fe 0x35c06d83070632)) (q (w 0x57c083836306ca 0xa1455d860b0e4e 0x101c21084630efe 0x17064ba85c09577) (w 0x2142e089b70c15 0x5ec04d8099128e 0xdac55d89310806 0x1cdc3c487110846))) (q (q (w 0x170614284070efe 0xa7e2d282eb053e 0x5ec1a38915111d 0x182c37d883f0806) (w 0x93419a8b991586 0x1d5c2d087a50b82 0x101c3bf87370e22 0xc94155417b853e)) (q (w 0x18c41c28432853f 0x93c0ec45c196d6 0x295c1a881570082 0x2dfc566460b82ea) (w 0x1e961b788470d26 0x19b417a82f106b9 0xda44df841e85e3 0x1c7452b872c922b)))) (q (q (q (w 0x24dc1e98562928f 0x264456081df125a 0x26964d286d30db6 0x19bc1d284af1339) (w 0x2b040ef892d0ab6 0x18b436989a51322 0x2d8c12d82610b82 0x120c22a857a9323)) (q (w 0x170431686bd05e2 0x26de57e8482934b 0x1eac219845707a2 0xedc14889a501ae) (w 0x101c211836b0842 0x26ba4d2cb6309be 0x26be1d28ae10706 0x2b022e0c4070b82))) (q (q (w 0x6cc0f086450a8e 0x7a40c2890683c3 0xa040f089bf925a 0x12cc26f85ab0af6) (w 0x2d7c3d5843307a2 0x101c23585c101ae 0x26ba0f0cb6309be 0x57c236810716d6)) (q (w 0x137c5b181e1134a 0x108c1b58421076e 0x12fc30549a5880e 0x26be0b380528c17) (w 0x115c1e8898b1581 0x2d7c3d5843303ca 0x10841db899101ae 0x262e203842306d6)))))) (q (q (q (q (q (w 0x1b9c2e382810af5 0x10cc0f283d11582 0x170406b8b5f0f56 0x137c5b1898b08d6) (w 0x108c1b58421076e 0x1e3a373c25b080e 0x1b9c3c7498b934a 0x1af4241498b9316)) (q (w 0x10cc2178b6b08ae 0x101c2108423076e 0x26961d184829323 0x17241ae4abb972a) (w 0xbc40e2857b047a 0x13ac311862d0cba 0x4240f681ef01b6 0x2b0e1b5840716be))) (q (q (w 0x2aee34e86bd1575 0x1eac22b83d1172d 0xedc4c88abb16d6 0x2aee20384210846) (w 0x1e6418383191745 0x36c316836306ca 0x2aec0af810701ae 0x1dfc203842108c6)) (q (w 0x15ec27581e89577 0x295c17885c9035e 0xbc63cd862d06ca 0x1eac4f880d7020a) (w 0xdac21083d107a6 0x1243ab84070846 0x41425882f09733 0x2e64219842f01ae)))) (q (q (q (w 0x2b0c2358049172e 0xa443ab82851576 0x108c1b58421076e 0xe22082c505080e) (w 0x173a178c4830746 0x7142d781eb09de 0x188c316865d0cde 0x42408680db06b6)) (q (w 0x96c130836b16be 0x1af417889909577 0x36c5b5815f0d3a 0x108c1db8109021a) (w 0x2aec178c4070842 0x41412c817b008e 0x139c081898b0a0a 0x416203842306d6))) (q (q (w 0xd142b784df1529 0xbbc1918203167e 0x5ee0b58b4b06ca 0x2c6c26b8a8b085d) (w 0x11c41db817b0dce 0x434027842108e6 0x1a145b5869d0c4e 0x35c31686830c46)) (q (w 0xdac0b5810701b6 0x19e20bdc4070846 0x7845cb432387a2 0xedc19186b30906) (w 0x101c211836b0842 0x7860bd83d108ae 0x57c0f086e7164d 0x41c22b83d10092))))) (q (q (q (q (w 0x34c3d584330212 0xedc148817b020a 0x41620384230842 0x41c06b80db0b81) (w 0x108c1db815f08da 0x1cda0f0c4070842 0x15842d94105820a 0x1742236cb7f0962)) (q (w 0x1a8a2e0c46b0b5a 0xec426983cb08ca 0x1a0e20384d7085e 0x2c6c4d3885909b1) (w 0x2dac31386830952 0x20ea373c16b01b6 0x2c9c41dc1b715c6 0x115c1db836b165e))) (q (q (w 0xf44210842315b2 0x3743d58407117e 0x416082873710b3 0x71217ac2f50cd9) (w 0x262e0f581ef046e 0x120c4c883230d65 0x108421183b708ae 0x2dac4d34323880e)) (q (w 0x133c25481071323 0x422545c4070842 0x2a565b586310092 0x1a5c21980050711) (w 0xe9433d8b6b152a 0x2aee01c81ea8d2f 0x9fc0ae82f70149 0x18ec318805312ba)))) (q (q (q (w 0xdac59783a50c9e 0x1ee456c8457076e 0x22fc1e884210846 0x57606e87ab080e) (w 0x285a561c6b30905 0xedc06d8b5f81ae 0xa1452b879a972f 0xd642fc8b998eae)) (q (w 0x7ac0f781af0a16 0x285c00980171332 0xe8c0af84829747 0x198c35a869b0712) (w 0x26644c5816b0cba 0x2e8c5cb8013002e 0x34c203842f0b8a 0xedc06d80d701ba))) (q (q (w 0x2a962d78aa49747 0x11ac33c86450d96 0x2e9e1428a56974b 0x2e945d4c75b0f42) (w 0x142c13083590bf2 0x7bc1ad81af0366 0x4c00b899903d6 0x2eae1db8383142e)) (q (w 0xe8c24185af0b9d 0x1a6c2a583890cce 0x198c13086b50d8a 0x57c1ad82370cba) (w 0x7ac4c581ef02d6 0x2e5c00980171332 0x108c1db8ba31756 0x34c203842f0842))))))))) (q (q (q (q (q (q (q (q (w 0x1eac06d80d701ba 0x7b410181c48d6b 0x2e8e4c58ae70326 0x19e235ac1050d69) (w 0x120c3598b990962 0x2b0a5d5c4cf0b8a 0xbe2561c679174a 0x1b2c324862b013e)) (q (w 0x15dc2b785cf0a96 0xf5c258850d1752 0xd6c13083591586 0x133c21680d31756) (w 0x3740af8237035e 0x4c00b81ef03d6 0x2e4c1db8b5f1332 0x1084082842308ae))) (q (q (w 0x2e625d2c6b5080e 0x262c32e867b0962 0x6bc06e80d3174a 0x2d7c009801703d6) (w 0x115c5c98421076e 0x101c21181050d6a 0xf4402688469733 0xedc5cc84330212)) (q (w 0x101c210842308ae 0x2a92082c6b5020a 0x6d457946b5861a 0xf4419e899f0576) (w 0x7b2552c4070866 0x285a573c1eb15ce 0x4c50b4b99876e 0xf440098846974b)))) (q (q (q (w 0x4325d4c4330212 0x2a2c2678bab8026 0x2a2e20384230842 0xedc3d584571751) (w 0x2eb620384210846 0x136a082c1050e6d 0x218a5d7c4030c2e 0x263c3368af10a16)) (q (w 0xc4c1dc4bb1933a 0x1d2a1dcc1890532 0xee439e8bb38fc2 0x137c2bd82751762) (w 0x120c1d1845515e6 0x172c14c43b98c5a 0x1d142e5c6c10312 0x37406983b91763))) (q (q (w 0x108421183b701b6 0x10bc54a86d30d7a 0x4843d580d7080e 0x16842ce8794976b) (w 0x2ed45cb4bb7859e 0x101c21084230f56 0x2e765ce8362976b 0x2eee4ce8bb9931e)) (q (w 0x1d243a08af90e95 0xc5414c47498e7a 0x2eec3a48bbd8312 0x37406983b902be) (w 0x36c3168421076e 0x10bc54a86d30d7a 0x101c21187ab01ae 0x23ec2e5871a8773))))) (q (q (q (q (w 0x2ed420384210772 0x108421187ab172e 0xa643a243b9880e 0x5c4cc81ef06b6) (w 0x101c21183b90026 0x1694081810505da 0x27c41e986448773 0x1a5c26f81e08b97)) (q (w 0x115c3a483230962 0x101c2118421076e 0xc5419141e190b2 0x7860f081890532) (w 0x1a5e5c98b5f1751 0x108c1db845703c2 0x10820f0c4070842 0xee40f084071762))) (q (q (w 0x115c34b41e1820a 0x101c2108423076e 0x19b20f0c3b903c2 0x222c1d2466d8c5a) (w 0x1a5e25784b10b56 0x2b0a42cc37b0019 0x9841ad874b0962 0x40c17687df02be)) (q (w 0x266456c84570e7a 0xdac21083b70772 0x8dc0d7810901a6 0x108c00b81eb03de) (w 0x1342d28105080e 0xd6c14c43b983c2 0x108c00b81ef0772 0x101c0f0804d1332)))) (q (q (q (w 0x3740bd8b9683c3 0x101c21084230f56 0x5ec0b5899882f7 0xf2c53c898a82f7) (w 0x188c4d3865d15c2 0x3741b5818916d6 0x10bc3d580db01ae 0x108423784650846)) (q (w 0x2e9431443b9880e 0x108c23783b914f3 0x35c06d817b0842 0x78454584070f56) (w 0xc4c0c6829882f7 0x17e422a8b80831b 0x21d20f0cb7f0bee 0x2be43f0873904ea))) (q (q (w 0x21d631681e08773 0xedc1b5818d16d6 0x22ea54ac0db01ae 0x5c14b829906ae) (w 0x2a545d2810d172e 0xedc17683b90e76 0x10bc39784210846 0x36c06b80d3080e)) (q (w 0x4143d580dd0e62 0x2d7e0bd85a50206 0x27c43d482410b95 0x5ec5af87348483) (w 0x41c01989ae8b97 0x18ec5b584330212 0x1cec06983b8935f 0xe941e884b10866)))))) (q (q (q (q (q (w 0xdac0ae8731135e 0x101c2108423076e 0xbb42e584570e6a 0x41439785a50206) (w 0xc5c2414b5f82f6 0x5c086829902be 0x19e45b586b30026 0xee439d84b1074a)) (q (w 0x2eb406980dd0e62 0x108c1db82ed16be 0x115c39a84070842 0x4140bd872f0b96) (w 0x1a0a082c5a50206 0x108c1b5862702d6 0x1eac06d80d7080e 0x36c53c81051516))) (q (q (w 0x41454587ab01ae 0x101c2108423076e 0xe2434d89d0820b 0x172e0c281e88773) (w 0x198c0f0898f038a 0x26841c441c5933a 0x1a8c31886990142 0x27c42d583d3074a)) (q (w 0x184441341e1806e 0x1c2c38b86ff0e2a 0x2be4382472f8e06 0x159c1a988d2904f) (w 0x41438848d38b32 0x27463bf844d1343 0x29e60ab8a870c19 0x11343bf4b5f86a2)))) (q (q (q (w 0xe24284857a9703 0x2e5e1d1845515e2 0x2ec605f82d71025 0x15ea5dac9430ea1) (w 0x18bc0714bbb8562 0x19141868ac2977f 0x1ad43334ac388d6 0x262c32e86678d8a)) (q (w 0x8dc1308ac30706 0x4c00b81ef03d6 0x210c50b465d876e 0x2e8a35acba5036e) (w 0x1a2c34a865b0cb2 0x138c48c465986de 0x18c443a46c58a62 0x118c30d880a9087))) (q (q (w 0x1c5423986ff099a 0xd64566487588e2 0x19141e583d309ae 0x191248cc99d04b6) (w 0x19aa561c3830366 0x2b3419f8a6194c2 0x7b45618b2707a6 0x2e8e4ce8b5d1232)) (q (w 0xacc337818503d5 0xf4c56683430682 0x37c318862d134e 0x101c21780371746) (w 0x24625d1c4650f56 0x2964028491984c2 0x269c561863b167e 0x119426f8383137e))))) (q (q (q (q (w 0x18ec31c81c4937f 0x2b340b6833f00a2 0x2c9c1e583d309ae 0xdc4ce8919137e) (w 0x11943d58407085e 0x172c33540519746 0x2341a183410566 0xf2c1e984d7159a)) (q (w 0x18d43188627134e 0xdc5d1805101be 0xedc3d58407085e 0x2ec43ae405186d6) (w 0x250c3ab408d8e5a 0xd0e56d808d038b 0xad42b781df09e5 0xd641ad827d05f2))) (q (q (w 0xbcc2bd42f9931e 0x13ac337835d0b97 0x7bc0d882b30562 0x2d742a682f903da) (w 0x27c341816d0c6a 0x189c31686d30c96 0xedc1a180df0c62 0x1eac203842f006e)) (q (w 0xdac239847108ca 0x4144d0874500a2 0x191c00180e280a3 0xf4c04fc9a7108e) (w 0x21d42d485f30fe2 0x17ac2328037076e 0x7ac1598acc85f3 0x285c593801707a6)))) (q (q (q (w 0xdc06f86b5174a 0x11941db809e8c77 0x196454e8694813f 0x4c5d0464786de) (w 0xf2c26b816d0c8e 0xdc48c809f0f46 0x10bc1db84650c76 0xd0a31dc7ab080e)) (q (w 0x1e3a1a1c47308e2 0x6bc3cd87890d8a 0x2e9450b801703d6 0xedc1a180df0d6a) (w 0x18ec3a280370702 0x10bc08280510e22 0x108c4e887ab080e 0x147a028c4070842))) (q (q (w 0x1984166434383ae 0x263a31dc57d0b52 0x1fcc3bf4647977e 0x198604687168cb3) (w 0x10bc362c0370c49 0x97612e866a9233 0x26fe0c183130531 0xa640f783551175)) (q (w 0x210c0098017052e 0x274621189bf076e 0x17dc1e985b10749 0xf4c4db4a598bf2) (w 0x2a762fb85f90b62 0x2dfc566c69306dd 0x285a5aec7c9153a 0xdc06f87fd0312))))))) (q (q (q (q (q (q (w 0x108c1db87ab085e 0x15325d0c4070842 0x6243608299043e 0x1ff40c38ba09747) (w 0x1eac20389189743 0x9dc0c187b29233 0xa5c13d89188f67 0x101c211818906d6)) (q (w 0x1ece0c487b2977f 0x108c1db8b5d085d 0x9025aec4070842 0xa545ae846b0622) (w 0x6240c1891904f6 0x108c1db842f030e 0x2742120c4070842 0x90448cc29704f6))) (q (q (w 0x10843d5842f006e 0x4140288ba1080e 0x11604080448483 0x17cc17a83d30d3d) (w 0x211a17ac5731176 0x119459349d18f46 0xf4c3d24b5d88de 0x61c0c189d116ba)) (q (w 0x108c3d5842f006e 0x10845df846f08ca 0xdc2108919080e 0x2e843d58407085e) (w 0x906120810500a2 0x1e323d2c3cb09ad 0x24663a9877b15f2 0x274601b81870c49)))) (q (q (q (w 0x1b14009864703dd 0xdc4e8829704f2 0x101c21784230c8f 0x19643cd46c58f56) (w 0xc5c183879908c6 0x1ae4348836e8cb3 0xdba4e8c3b70906 0xa525d0c66b0d1e)) (q (w 0x1084362827b0cb2 0x9040828051080e 0x19662ce82d28483 0x1b1623d846b0d45) (w 0x7aa12ec26304b9 0x19ac12e82370c6a 0xe7c4d2425d8c4e 0x20f412e81e884c7))) (q (q (w 0x7a40d8866a873f 0x10845cc84228c6b 0x115417986c2934b 0x2efe0c387fc9733) (w 0x2efc20389591349 0x2f0e0708bc181be 0x1425e2c5730b99 0x90612087ab1786)) (q (w 0xc241ab84e10d51 0xa5426b868b0d22 0x1e8c1e583d306de 0x191c04f800304f6) (w 0x1eac203842f006e 0x2f02270c46f08ca 0x10bc3d584e1006e 0x2e945a344e1880e))))) (q (q (q (q (w 0x13842114647942e 0x9042038421080e 0x90420388c7020a 0x1b4c5d144e180a2) (w 0x11c41b5827b0c62 0x1084211829708de 0x10bc3d580370312 0x14427084070482)) (q (w 0x16741a4895280a3 0x16dc2f087570aa2 0x1386308877e8483 0x118c25189190482) (w 0x9e44c746918f32 0x101c34884208d53 0xeac1948a388d23 0x46c1f58a870ace))) (q (q (w 0x5c40a981570c1a 0x1d5c393859d06a2 0x24662db87890e22 0x1d5a51cc04103b1) (w 0x246648c871101de 0x61c32386a9052d 0x1a7c42380030002 0xedc22b86910952)) (q (w 0x1e6c20384230842 0x1aec131464780a2 0x262418a86d10952 0x26fc14c89b90a9a) (w 0x101c21086c108ae 0x265c3a8454d8312 0x26260198aba8d23 0x14255dc02f03d5)))) (q (q (q (w 0xd455d454d8a9a 0x191a4c4c9890866 0x1aa41ae454d8a9a 0x1ae424183150f92) (w 0xedc34f867d16fe 0x12c42108423137e 0x153402884ab095e 0x9043cd454d880e)) (q (w 0x1c5a323c7990f12 0x1a443c2467d904e 0x29cc13d86308d23 0x108c360829706d6) (w 0x2cca354c1890842 0x1aa41b5827b07a2 0x6242038423052e 0x1ae606f80a48d53))) (q (q (w 0x2a245df8123134a 0x101c2108277052a 0x27442548846904f 0x108c22b83b7104e) (w 0x1442038bbf0842 0x15362a689590a9a 0x61c4df861f1415 0x209e14a827b0532)) (q (w 0x7b4365825b0c55 0x10cc01780350a96 0x173c413884707a2 0xa540c3857304f2) (w 0x11ec18b89bf0532 0x101c210842308ae 0x1a1c0b789c4904f 0x81e33782070ca2)))))) (q (q (q (q (q (w 0x173c2a586a10d9d 0x209c02846878af6 0x2624354454d8a9a 0x414203854d0312) (w 0x6dc28946a980a2 0x1aa44ac854c8d9f 0x191c270879a8a9b 0x191e23184a315b6)) (q (w 0x1aa613381631739 0x263c2858b7f0b65 0x7bc0f5843304c2 0x5c00980e31316) (w 0x18fc42386630006 0x191c258869f0cf6 0x14422b854d020a 0x101c2108423076e))) (q (q (w 0xdbc34986568c8f 0xbc01a8ae70caf 0x211c00083d10866 0xedc323867b8002) (w 0x101c210842308ae 0x1982323c54d00a2 0x118c23987451232 0x2b6c25184070842)) (q (w 0x14408286470956 0x2ed438541058a9a 0x198622687828c8f 0x17c42bd48278e2a) (w 0x16642b38aca9233 0x16dc2f2878f107e 0x1b3c3cd84e10efe 0x12cc25183d107ae)))) (q (q (q (w 0x254606f89509317 0x7bc130846d131d 0x1b6431880170026 0x12c433d869f074a) (w 0x262c19e899f12a2 0x9fc48c895088db 0xe2415884329233 0x18c400b801303d6)) (q (w 0x101c35389190af6 0x4c0f549198962 0x262e5718631002e 0x118c22b846d0e89) (w 0x101c2108423076e 0xf241d5446d8f32 0x6a62a881a8933f 0x1442a6846d0209))) (q (q (w 0xcf44a88aa488db 0x274613e857a938b 0x11b60ee85c508d9 0x15ea2e5c27d0b95) (w 0x263c2da8363055e 0x1a9c585898b0b96 0x11bc4d3869f0cf6 0x101c2108423099e)) (q (w 0x12a42e281050a9a 0x77402884a50956 0xebc50b42af88da 0x11bc35a45b589b2) (w 0x2b8c48484210846 0x41423682af036e 0x4160ee84070b8a 0x2c9a157c3890865))))) (q (q (q (q (w 0x16bc4e8446d87a2 0x1a640db89188d6b 0x191c3c249099316 0x3ec16446478e82) (w 0x1a7c33d89089233 0x153420386970d8a 0x77402884b1095e 0x1cb2484c47b0b56)) (q (w 0x12ca4e8c71d1286 0x18fa505c43307a2 0x15ea333c0e30cce 0xc342e4866b0d42) (w 0x5bc328898e8d43 0x1a84343835f0b5e 0x1a9a0b7c2b10566 0xac62e4857b159a))) (q (q (w 0xac428981b31741 0xf5c21986250142 0xc3433d84b307a2 0x99c10341b38636) (w 0x195c0c9420784b6 0x8f453042b183d2 0x16bc103835d0562 0x27dc2e742078d0e)) (q (w 0x81e103850d0ade 0xd14342868d06dd 0x814101826106ba 0x10cc31280a1040e) (w 0x19ec25983d107ae 0x108c0bd854d0366 0x23ec462805108ae 0x774203842108f6)))) (q (q (q (w 0x96c13086668367 0x4c32e81ef0866 0x23ec4628003002e 0x108423d84230cf6) (w 0x5ec028854d08ae 0x211a101c40703ba 0x108c10181b30962 0x108423d805108ae)) (q (w 0x19ba0d9c1dd080e 0x19ec4d242038676 0xf4421980df0a9a 0x115c21189090966) (w 0x144210847b118a 0x8160d9840703ba 0x96c130826702dd 0x5c00981ef03d6))) (q (q (w 0xf5c21986cf040a 0x108c48484b307a2 0x11ec47d88c508ae 0x1440d984070842) (w 0x1e620b7c1dd02f6 0x2b12082c16f020a 0x8f44a0416f9586 0x16ac4c181e9047e)) (q (w 0xa040b7866e8367 0x13cc2e385470af6 0x171c4b3416f89be 0x816226871083d7) (w 0x81e2a6817b0c8e 0x2c9a158c8c503ba 0x5be002869f02de 0x2840f58b450b9d)))))))) (q (q (q (q (q (q (q (w 0x16ac0d9816f0866 0x2844838b9e82df 0x2dfc2bd85f50502 0x101c0b7818509d6) (w 0x1484258869f0b56 0x7740288453020a 0x1f0c2038423000a 0xc34334416f8562)) (q (w 0x13ac277857b0b9e 0x108c1b586271312 0x12c42d586a302de 0x101c3e184530562) (w 0x414290854d00a2 0x6dc236416f83ba 0x1406f8ae30866 0x4140b78521080e))) (q (q (w 0x6ce0ee805108a6 0x1ad40f5c25d0c69 0x97631384e90a8e 0x9720f5c62703d5) (w 0x7aa12ec4ef1312 0x15bc2e7830d0636 0x90a0f5c98909e6 0xf641eb81b10676)) (q (w 0x18b4362866b131e 0x271450541b18c4e 0x13ac35a81b101c2 0xdac12e81eb030a) (w 0x5bc290817b080e 0x1442298471020a 0x108c3e181b303ba 0x20ec157416f880e)))) (q (q (q (w 0x19ba002c00501be 0xaec0c28b950472 0x26245b1843304fa 0x189c0708a89036a) (w 0x2c6c34f8699000a 0x20ea002c4a9094a 0x274c5b1891516c2 0x616082840709be)) (q (w 0x179c1e28b150aa9 0x6c62db832f0282 0x2fc0b8808d13a2 0x11cc3a2871113a2) (w 0x5ec56d87c308c6 0x5bc08284e70a9a 0x2360ee80510956 0x107c1b583690009))) (q (q (w 0x7740828051080e 0xdac00241b3811a 0x4140ee8051080e 0x108c0d9846f011a) (w 0x5ec3884005880e 0x5dc37b408d83ba 0x1c8c36686a9021e 0xa145d882d701de)) (q (w 0x181a0d9c1dd0ea2 0x16dc3ec859d0692 0x1c5c38a87050c22 0xf720dac7030e16) (w 0xb5c14286110fb2 0x774002820683d7 0x5bc0bd8826840f 0x17920b7c1dd000a))))) (q (q (q (q (w 0x117c41f825d8c36 0x2040ab8151069a 0x30c37b800d02ee 0x1a7c0d986a9016a) (w 0x2ec4077872308fa 0x17ac23185a50ea2 0x139c251808d089a 0x1f0c2298005020a)) (q (w 0x81c0ee80510962 0x7742a6874502de 0x156428e870e811b 0x5de4a986090b32) (w 0x6ce24384950755 0x16640bb83531289 0x1c5c38786110fb2 0xef437141778e06))) (q (q (w 0x18442f0817909b6 0x1dfc0bb879b0b6e 0x6140bd854d000a 0x5bc3e1846308a6) (w 0x128c08284e7011a 0x2712002c1dd00a2 0x4141b583691656 0x254402884b1095e)) (q (w 0x2340ee8005067a 0x2a22002c4070846 0xd44432405184ee 0x55a082c0ef011b) (w 0xd443f0806d0f6a 0x1b62ce8aa701de 0x29d20b7c353041d 0x1dc0154177930e)))) (q (q (q (w 0x616277819082f7 0x81e0ce853f1235 0x268213ec5730525 0x1c42140c2d705aa) (w 0xf443ab82af917e 0xf4415742b18966 0x14cc52442af880e 0xc24189866e8567)) (q (w 0x13bc13e85d0868b 0x3419287a6877b 0xb2c07d80f5038e 0xa142ce83510fc2) (w 0x24da20fc72b07bb 0x1baa22bc7cf14b6 0x1439b445f82ce 0x12560e481fc88db))) (q (q (w 0x136a274ca8702ad 0xd4c57544f382ea 0x21c1d545218b32 0x16be2ac86088a9b) (w 0x171e0b881790e45 0x19122e4c8a90755 0x28cc39b46358626 0x2a2c38846478362)) (q (w 0x92404580188ca3 0x1dc1a988fd02aa 0x1e9c01583250266 0x3b400680670336) (w 0x2fc0b88ae501d2 0x6639c872b05be 0xcbc05f81710c8d 0xd9c32880190e4e)))))) (q (q (q (q (q (w 0x128c00284070846 0x1f0c239847108c6 0x340e682ca8033 0x219c58c81950692) (w 0x1674142832f10c2 0x3a629f850280cf 0x11ec22984070561 0x108a076c7990f86)) (q (w 0xf444db82b1876e 0x114c203872f1186 0x12ca323c5c50f86 0x1d5c323847d055e) (w 0x6407687c308a6 0xabe15884b281db 0x3b607680191701 0x6bc0e785130ef9))) (q (q (w 0xd441e883d70596 0x11ec158c59d0966 0xa0414287c308a6 0x64002873501da) (w 0x1c8c23e82b08c8f 0x114c323878300ce 0x3b414082850f86 0x19e00c80050e6a)) (q (w 0x34c25983d11191 0x1f0c23d84530fc2 0x2322158c2850502 0xd24501464781a6) (w 0x3b400c82b08cbb 0x1ce40f589a08563 0x24a43f94667800a 0x1f8233dc72b0c22)))) (q (q (q (w 0x19ec0af810701a6 0xa1415681b507ba 0x2b6a0dac6670502 0xac40da810303d6) (w 0x1f0c231801900ce 0x1d1407682ad0946 0xca413580908033 0x1dc09c8141028a)) (q (w 0x184419487d680cf 0x6d60e78a8681db 0x1dfa0f5c0f11011 0x1ae2158c7c308e2) (w 0x5c313895105ee 0x14413b82970846 0x2eb217bc64f080e 0x5760ae83dd81ba))) (q (q (w 0x1e0c25184e10d21 0x14328870b02ba 0x1b439c44e18562 0x1b6081873915f6) (w 0x9ec14a83091519 0x108c1b584df0c4e 0x1ec08c820e8c9f 0x194619481410276)) (q (w 0x11bc35182f70ead 0x114c23984a9134e 0x29a2333c0190f86 0x1f8403681eb051a) (w 0x2bec077817106a2 0x1832036c1030e72 0xd443ef8157036a 0x16dc2ce80ef02e2))))) (q (q (q (q (w 0x199c036873705b6 0x11bc35182f7000a 0x11cc22984a9134e 0x128c15884e10f86) (w 0x1f0c23987270032 0x15ac1d4811e80db 0x82c0e7828d150e 0x1f7c3f0860d0412)) (q (w 0x16dc0778351020a 0x128c3a882db0b3a 0x1e0c002873509c2 0xaba082c2b100da) (w 0xbdc35b411f88a6 0x114c08f82630d7a 0x9dc3e4811f880e 0x1f0c158806d020a))) (q (q (w 0x194c0c8406d8032 0x173c30f84ef043a 0xa5414c8573002e 0x1406d80d7104a) (w 0xf4418b88c90e22 0x133400c84530966 0x4163e1847b00da 0x90a0dac67d0e29)) (q (w 0xc4c32d862b0386 0x9e4286835b06ae 0xf441ec83d70d66 0x43414b86890532) (w 0x5c00089b70906 0x108c19183b70026 0x142038105036a 0x133400c87c308a6)))) (q (q (q (w 0x97c372410580da 0x86c36380750387 0x18f43258115024a 0x2bdc14c80170c4e) (w 0x36c06b831502be 0x108c25983d10866 0x13342298407036a 0x11f423f801900da)) (q (w 0x1b422687c3020a 0x47c00c887300eb 0x1d403684cd0f86 0x13ac0c8406d8032) (w 0x187c36186530af6 0x48c18f86b90c62 0xa542118017061e 0x9dc036847f0ffa))) (q (q (w 0x101c00c807500a2 0x663e18453000a 0x83a036c19d1631 0x29d203ac34d068e) (w 0x643cd410589be 0x2dac5d584228033 0xf2c4d3411f880e 0x295a091c11f09ae)) (q (w 0x48c210412584ea 0x1eac217871102d6 0x1c42091c019080e 0x2e642bd421b96e2) (w 0x2694121c63109d6 0x1a421187fd002e 0x2b1c121426384ee 0x90e2118297052a))))))) (q (q (q (q (q (q (w 0x2cc00681cd0fbd 0x2c62059caad017a 0x5c45c242af832a 0x1406987370e8a) (w 0x1c9c09180190f56 0x1e62158c7c308e6 0x1e2217bc7c308e2 0xe74593853f0c9e)) (q (w 0x135c34183ef0796 0x108c1b3842f0702 0x56c059430f880e 0x1d5c16d8073061e) (w 0x101c217803701a6 0x2cc06f82628167 0xdc237847108ca 0xac4203842f0f56))) (q (q (w 0x11b409180190f86 0x48e11485e88167 0x1f0c23980b30e4d 0x1d04532877a8167) (w 0x34c3f5875684c7 0x1bfa158c0190f56 0x15bc445430f90ba 0xe0c55f850f0d7e)) (q (w 0x343a18559001e 0x6bc0e681cf0c1a 0xa3425f87df06a2 0x1d245d9842f0b12) (w 0x1eac06980db01ae 0x1c0c3a0873d0b3a 0x2cc00c84070562 0xa043ab42b19342)))) (q (q (q (w 0x86c1588745063f 0x13241d542b18032 0x18443cc43238986 0x2cc5c082b086b7) (w 0xf6600b89a48563 0x2ab2121c2970486 0x13bc4d2447d9062 0x15cc13d80170b9e)) (q (w 0x101c14a82990846 0x1082259c037062e 0x1dfa121c4230486 0x12cc0da80b38166) (w 0x101c00c87ab085e 0x70c02941b58562 0x18b40c686370cde 0x43400b8ba50c46))) (q (q (w 0xc540af82790532 0x7cc1ce41c38f92 0xfdc3f08a5703ea 0x108c1b3824304ea) (w 0x12fc1a881530236 0x101c1c0872b02ea 0xdc06989a115f2 0x35c203842f0966)) (q (w 0x2cc0da87570f56 0x35c0e180190562 0x108421183b7036a 0x101c2178037000a) (w 0x86c00c82b10f56 0xc5454140198032 0x2cc2268018836b 0x134c08f89a68033))))) (q (q (q (q (w 0xa1452f40b382d6 0x297c2c686dc823f 0x643cd41c38a72 0x7ce5b586968033) (w 0x5720fac19516a5 0x73448c421b800a 0x20fc03a88148563 0xe22259c32d07ef)) (q (w 0x13860e086630d36 0xaec285823f0072 0x12c420384330f76 0xe60028019067a) (w 0xf4c285823f09c1 0x1419e85f9117a 0x1eac203842f006e 0xdac4d744e18032))) (q (q (w 0x108c275c005080e 0x11b413184070d2e 0xfda2b7c0190956 0x2af453188af1442) (w 0x1e0a31ec28507ef 0x11b4140863d0ade 0x1d422b7c0190956 0x12ac385856f0436)) (q (w 0x13ac5d4456f8032 0x101c34b84af0c7b 0x192e00c85ab1116 0x1c14327c4070846) (w 0x198e47c800c8cb7 0x196c07d80f508da 0x1ffa333c65b0502 0x27419286630ff2)))) (q (q (q (w 0x5d41c286311266 0x1c3437f870f06d6 0x192c08f8a65050a 0x128c236842311f6) (w 0x101c21986970ade 0x196c14086670032 0xa141fb8714813b 0x1e2c409872487ef)) (q (w 0xedc31e83a48c97 0x12c425784230f86 0xa041fb84070032 0x276236809d0eae) (w 0x13742718a750ea9 0x1d4c0ce853f0a02 0x1994211836706d6 0x14203869703e6))) (q (q (w 0x18f606d842d0032 0x26dc4d7815f1755 0x1f0c21183b7074a 0x1c3c4e081048cb7) (w 0x4643f641058e1a 0x24cc192813b0556 0xdac532872502ea 0x1a5c332810503e6)) (q (w 0x1f0c21188fb08c6 0x642518005080e 0x47c532842d0ade 0x1d5c140809d01a6) (w 0x196c1fb409d88da 0x101c3ab8281013a 0x12bc255846d000a 0x1c4204ec0190962)))))) (q (q (q (q (w 0x27604e803901ba 0x1d4167832503e9 0x73407d81751266 0x1bfc14282810562) (w 0x4163858705061e 0xdac3bd8baf0df1 0x173c2a180e88277 0x4ec0ce806d060e)) (q (w 0x4c086815b02ce 0x414327863d16d6 0x16942e285ab11f6 0x118c25584a30bd6) (w 0x1f0c1db83a506ce 0x101c21184b1095e 0x12cc03640e98032 0xdac067870d014e))) (q (q (w 0x41a082c41b001e 0x26dc388815f16e6 0xedc1d284ab01d2 0x108c25884af0f86) (w 0x2eea074c019080e 0x1c3c28685110bda 0x67428084dd09c6 0x18c41b5870d0a7e)) (q (w 0x86c4a8842d01c2 0xe94074833d0072 0x1f0c2118367076e 0x12bc2368407013a) (w 0x1d4204ec0190962 0x3bc57240e9889a 0x12ac47d85c701d2 0x4ee04e846d0032)))) (q (q (w 0x71c0f9c0751671 0xa1453188af107e 0x209c07481f585be 0x40c00c84ab0276) (w 0x1fea09dc46d013a 0x20fc036421b91f6 0x1d2259c7870f26 0x7ac58c850d832a)) (q (w 0x14cc0fe456f907e 0xb7c2b745c783a2 0x198400681eb069a 0x86c2b7c0e905be) (w 0x4ec05f80b50186 0x27423680190956 0x277 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,8412530502476195242009),(12,567520080482197589),(13,57128534157826009028796549),(20,71335183677961894102401192),(28,36573843393999663182307350),(31,9076843046387410083975),(33,609136019573626447386241253544),(34,7305658333200229924999),(40,391858251249393671),(46,10268852361),(51,42041297915282863952277048821665562757),(52,4026982453),(54,1031427681043259561),(58,12819292332),(60,68725181653069),(69,113260906021007),(70,9408668240540165546134),(78,448180237867033507853721313332),(79,16617317571325542482079106699482030086),(88,118209647976595),(89,29319919505400516942438423),(114,84023517582450822507331602),(116,100065826570294),(117,100615582834820),(118,9408979012007419560093),(121,74356870835014338048475289),(123,4021840617514677665836),(130,2821294745845939576302475944127193408080117765),(136,42041460300838040539006814173208412305),(143,8523224525002711048342),(145,9445872506202152607909),(146,1148518521434718259),(147,77380587633755065189351436),(157,448170868064701659176665268276),(161,8228238735114278961292),(163,68725651120160),(174,391859900516728857),(183,140200551858348),(187,727940178971584252433408524311),(189,59243416400319521383055493),(190,7674552683927042113669),(194,88255606532848564664836100),(198,6778429485),(212,76473302878739515617616004),(213,75264044833085625088704680),(216,631425893006340754539971584148),(217,139103322218702),(218,2545889388896698163206),(221,56628540227631),(222,468430991934283783),(225,8523287575947384266902),(226,140199880499254),(240,21104029984378296954341960026960355332),(241,572024229395554336),(245,7010591510957722378375),(249,824253301151547545),(250,9334876759545986883732),(257,1819488887966720044),(258,1843224),(259,8449491592453157101716),(288,77380661434350473758605366),(289,311998369736639699619477078022),(294,9076626847213997645974),(302,76776124724066510945616060),(305,67706598167939919077179444),(306,240188780698889963043815800864),(312,11879645328),(313,1071984270166769830),(318,67623992074276),(320,55919571480725637013626965),(321,14351828127814722674706),(327,9335160511064274591891),(335,6789217066326187810964),(343,846777347407716521),(344,855785096552456327),(345,1040457421158686884),(356,855785096552431766),(360,828761848849604741),(376,307039960893341203269674926084),(378,2576098779594782961546606078746642),(379,138544975372373),(380,22655293802982244864396244360796815091537029562391),(384,1108009767241474203),(385,4649007398023202455628),(391,6678405983748827086872),(399,55919497423524017543487542),(401,17114587340),(402,103915996954781),(404,139100905914525),(409,9408969982265559056532),(417,74357498236005667501957255),(418,222105442885678),(420,140200551833772),(429,141304358772860),(438,1459212464192790532),(447,8560320698775009263749),(453,119861197504711),(463,17282053177007426723718187985863229444),(464,184724061036560),(466,224306412503116),(472,53332622811168),(476,4095636594411230838790),(478,37782953708079374922121269),(490,38387453479846891496267846),(492,30226281806191365070143494),(493,118210855846020),(494,450407797197561881),(496,139654017458350),(497,628941247698974383220416757902),(500,139654017573038),(502,1071978770998018193),(507,455617249491749857040320659480),(512,123709689569425),(527,631425589151405739210628366364),(555,906210194384796718875747663942),(556,572024229395554366),(557,1044961022799683748),(559,702640708921819161),(566,756671264831758421),(574,55616823422432118175875206),(586,70124486727690471777304711),(601,569507733106027369673414983780),(602,8523251547150365327510),(608,139102919516317),(618,1004356049392238624),(624,4464580491881843695671),(628,8818579617206003564694),(629,1012671525978862086128430260249),(633,9445746397716005126301),(637,9445872502353392214173),(646,860288146289795237),(650,9187550532977523703905),(654,495452590638030889),(656,1148555359436914863),(663,1121527164602982497),(674,68726255427661),(678,119860458823823),(683,138554371514540),(688,1648378493358686257),(695,448185376982547662272922910774),(709,1022438075987951764),(723,77380439978821254500040758),(727,1153061707239112815),(729,69826370846779),(730,247617327702713385267551584260),(735,9408668240540568223894),(736,68725584339004),(739,69823915520285844989608071),(740,9408830384972439847069),(741,441397847553171511),(753,1153060608666992819),(769,9445881522749001547998),(770,631425591586668726654827495614),(772,1153061708313116862),(773,631418941572030871145016434838),(777,1148554809748234424),(783,213856219611140),(784,436900846605959197),(785,216055242866692),(786,1992356458997280194564),(787,218254266122244),(788,6509764616),(789,213858904293420),(790,222652312633348),(791,3318039),(792,224851335888900),(793,7748447747163028619411),(794,27203708975711765798494254),(796,3318025),(797,75866884406893704238850142),(800,3252503),(801,3173083187703512612868),(802,3320765255823988736044),(803,83018967064646),(804,3186971),(805,564556275254159242178469855260),(806,3318043),(808,76472675441732034132869265),(810,3252517),(811,1319609671501783044),(812,9408695262138332397718),(814,631423775762676315618001911977),(815,3252519),(816,138548733771872),(818,3350823),(820,14646976032994075500562),(821,217707194990636),(822,17531416866987303042596868),(823,222105241501740),(824,224854020571180),(826,121332028120386467543837097988),(828,213861052039244),(831,9076766462650871070886),(832,32946549363266367393218604),(833,14610258207224705490976),(836,6644211748),(839,3252549),(841,3318085),(845,3318087),(847,222657145061452),(850,224307217989731),(854,405368501919383568),(856,3318097),(861,3318109),(864,486445941139087401),(866,1783494178157273166),(867,2213848004917117108228),(868,2213848004917117394950),(870,68915560935102388437680265),(871,4058752127206894788649),(874,69827377455136),(875,8560329705973257527462),(878,8560329705973257527465),(879,5111776342236889379783277655851156),(880,9445872513899875238061),(881,9445872513899271258316),(882,29140279623709),(883,2109620691987370612849340470935556),(977,463924093772251215),(978,436900846203625504),(979,6936804533563372576901),(980,69827377741886),(981,51682885672982),(982,563009333223923780),(983,69825297276990),(984,8523332619641111781512),(985,2576009637333004807194080471728132),(987,1071984270166614182),(988,47832447057945),(989,572017629976780822),(990,51682885394454),(991,34088551882774),(992,1153061709319864540),(993,6174728277),(994,6936791011218812985484),(995,10268893316),(996,3557179421),(997,5570469917),(998,981885336094474395),(999,495453140528439366),(1000,136349710483540),(1001,8053850136),(1002,109411541114962),(1003,1153061709319733436),(1005,10268442710),(1006,7932847631706153353351),(1007,1148519072331514006),(1008,1148519072331612310),(1009,9076843046387410722982),(1010,572017632124526614),(1011,1153060609605738557),(1012,1153061709319864508),(1015,100065826471990),(1016,69827176415287),(1017,1148557008301686972),(1018,75867068878839691840135316),(1019,689132662241525788),(1021,85772175409180),(1022,3691421732),(1024,846777897163399315),(1025,959370087072440467),(1026,117110136283270),(1027,9408695262688423854230),(1029,9445872513898734067869),(1030,121510330744989),(1031,105015844151461),(1032,9445881522746786488477),(1033,9334881264245931221140),(1034,7010591510958125162646),(1035,69219120699700039325655188),(1036,1148557009912398008),(1037,9445854497302006636713),(1038,1153060607592603709),(1039,5839167556),(1040,69825498669118),(1041,139103053660317),(1042,46733808074805),(1044,572010484828921878),(1045,7932928714643804045462),(1046,69827377725500),(1047,69822679760934),(1049,117112150016204),(1050,201766424133708),(1051,4095636601008770613294),(1052,743151116342337574),(1054,31131979875570177766735876),(1055,139100905971886),(1056,4990022473769221393641325496246414),(1057,2576098780501477326252078119567364),(1058,32989040255012),(1059,3689754181594427990020),(1060,828762948898160788),(1061,572010484829143110),(1062,30238717452307),(1063,9335097462319832735940),(1064,69822679744544),(1065,34088551882790),(1066,71334740861516985945653381),(1067,42041622560114869863118230785761714326),(1068,125907303022726),(1069,9076626847213997441172),(1070,99516339626118),(1071,9224412492627606724791),(1073,3837377660034230853670),(1075,9334881264245931221125),(1076,69827377856604),(1077,69822679785510),(1078,53332018872349),(1079,1139541011611467950),(1080,53332622934041),(1081,8389058613),(1082,5152351084307246199882218994311192),(1083,8389361717),(1084,2039892),(1085,140204578291884),(1086,136901614182452),(1087,69827377725493),(1088,8191210155471317213334),(1089,6509764630),(1090,184665178586136593),(1091,201764276387884),(1092,10133700633),(1093,563017029469773901),(1094,571996610207115187458072174742),(1095,846777897297813668),(1096,7859137233649826865285),(1097,1040433780048076967),(1098,8449437548707872874653),(1099,1121496924677243028),(1100,1044961022798503973),(1101,8254881845),(1102,68725986992181),(1103,74357461157846294518423702),(1104,68725651431484),(1105,563000536661000252),(1106,141303955308668),(1107,9224371956933029675165),(1108,1148538865957093533),(1109,53332018757661),(1110,1121499673590669445),(1111,828761849185280148),(1112,71333560125763489279221905),(1113,1121499673590669476),(1114,9224227824150620029085),(1115,1121500773102297238),(1116,9335097462319832473764),(1117,69825297104947),(1118,572008833883758630),(1119,391858252256043033),(1120,1148555359906676919),(1123,68725986992210),(1124,47834460635158),(1125,247720521641435143),(1126,141304224751742),(1127,9371648620262064824402),(1128,113263389155483),(1129,1153061709319823535),(1130,69825297104955),(1131,30240126844950),(1132,68727664902197),(1133,68725651243061),(1134,12012978229),(1135,12214837301),(1136,9224480046622218576019),(1137,7748434238013413949587),(1138,117110270566547),(1139,959367336481177747),(1140,76169374120719644240347284),(1141,4095636594410358423596),(1142,572025878663061559),(1143,2039904),(1144,1153058409375260853),(1145,68723033899040),(1146,68727664713757),(1147,486445941139071012),(1149,68725315903517),(1150,9408839390520346411162),(1151,7674633757517434462344),(1152,68725181661213),(1153,118209782145156),(1154,139654017376430),(1155,38387490413869084560539692),(1157,8781695141208258961583),(1158,9076838540034976899143),(1159,6936804533563037032601),(1160,1040432681274720431),(1161,846777897163235461),(1163,1022420481855627428),(1164,855785096552431751),(1166,125352446599209),(1167,8191210148874247389329),(1168,936845490053595281),(1169,1135011021691650204),(1170,8449437547608159715461),(1171,9076874545743393079471),(1173,76473819184913246393303190),(1174,495453140528439334),(1175,8523251547150365401238),(1176,9664077865),(1178,66497856797758229383905413),(1179,544992186539229222),(1180,97318457376933),(1181,6494006103054195196039),(1182,9224480046619869487251),(1183,1121500773102297223),(1184,69827377872958),(1185,140200014946457),(1186,9445881518899099713708),(1187,53803323994527483543601180),(1188,126451958227045),(1189,69825297080375),(1190,846777897163571333),(1191,3136320334185749331972),(1192,47832917008403),(1193,9445881522749001416894),(1194,752158315597078564),(1195,2089231806845254059076751080964100),(1196,55529028624425),(1197,9408965480865357799581),(1198,34088551653395),(1199,53332421550148),(1200,572010485097168925),(1201,1153060605445120093),(1202,391851654649405465),(1204,1153060607593251003),(1205,37478951172067865758367772),(1206,1026918033095172228),(1207,3837386691973973729321),(1208,69822679752751),(1209,247725470047715335),(1210,7674638256169058181253),(1211,65893984233300869403254917),(1212,53199119357155448965890183),(1213,1807965588250882678806),(1214,563003285440167968),(1215,8389361723),(1216,9408965508355497582782),(1217,69827176046639),(1218,69825296998447),(1219,468430992672219143),(1221,1012666387416795292665098059782),(1222,74960337607122626161082516),(1223,222105241526313),(1224,240188478356786131135161884676),(1225,1761364),(1226,626472621138346745410595561624),(1227,1153061709319749815),(1228,22542136057861),(1229,19042574141505591390339090),(1230,8523595835),(1231,14631403599),(1233,53328260309014),(1234,3689731665791421562884),(1235,1837521980522930254),(1236,1824002384541089808),(1237,486445941273698340),(1238,3726656680789526233092),(1239,15089828510544655753220),(1240,3837386691975785865248),(1241,139652406165588),(1242,486445941273698372),(1243,37480242601799905253621788),(1244,468429892825489444),(1245,9445872501803636400285),(1246,4575283473772683313201),(1247,3557138473),(1248,544992186538844167),(1249,69822209974304),(1251,2029367050631890780169),(1252,4648863265240792809516),(1253,38386863166017186210103340),(1254,68725584339012),(1255,9335115471767049961629),(1258,131400163344478),(1259,53332488609824),(1260,1824027674583752780),(1261,1783495277937418316),(1262,1148536114828992690),(1263,1148536114828992693),(1264,563003286044188704),(1265,563003284902903825),(1266,68725987065885),(1267,9076798001593969074199),(1268,609136625549340423124380074134),(1269,4624854909797813294788254985568404),(1270,119860794851473),(1271,9335178522162772680869),(1272,69827377872990),(1273,7859141737249454276765),(1274,3837386693622704234528),(1276,8560081976655523119113),(1277,463901001544548359),(1278,468430992672694351),(1279,7674638256168252850309),(1280,32988368936977),(1281,74355948497810652570968233),(1282,130300517253180),(1283,55531511914501),(1284,981902380739747991),(1286,4021840609816753848364),(1287,53332622876701),(1288,6936791021115223023769),(1289,122601385640006),(1290,121502545199136),(1291,3689691126247949647876),(1292,76473782494107423842164917),(1293,1153058409375654072),(1294,6457112614906776092808),(1295,100615448576132),(1296,12282159236),(1297,53198824209243672341971077),(1298,1035925232349929606),(1299,9445872506202488479932),(1300,8449437547608159789189),(1301,9076626847213796245639),(1302,572010484829167645),(1303,8818543570815791923350),(1304,1148545463832297679),(1306,1153061708313141438),(1307,9335178530960543547549),(1308,1035923583082487951),(1309,563003283896442905),(1310,53330475032593),(1311,71637267518359673010102420),(1312,9076798001593970114695),(1313,69822679785494),(1314,3691421725),(1315,9335178518314481852525),(1317,1946361878),(1318,69823015346224),(1319,572004985123282969),(1320,68726725247029),(1321,34088417493021),(1322,70126220762173494038659208),(1323,1148518522240155798),(1324,15053115172981817532478),(1326,752158319288533062),(1327,8523224525002509721750),(1329,846777347407683732),(1330,1031424932129874068),(1331,423386197419933718),(1333,139654017433777),(1334,8449455565305607004329),(1335,8523251547150365376678),(1336,9408911461862038323398),(1338,727940178971584252433408524294),(1339,1040457421293019305),(1340,631424986976103888759909777558),(1341,563003285440069692),(1342,9445872513898734149806),(1343,8338887678205421756457),(1344,6789122479188201341073),(1345,2545920927288229289990),(1346,8560068465856640852101),(1347,16040902799),(1351,74357276694911356073320595),(1352,70124745022643199228035236),(1353,828762948495548566),(1354,172880225806060309890126654625872573833239),(1355,22542136057873),(1356,9335097462319832539309),(1357,1116994424628510761),(1358,2576173057811192995662985037332508),(1359,9261373532570748764310),(1360,631423777755100336306609701014),(1361,572025879535558743),(1364,1031445275242807444),(1365,633901773084911518938060529812),(1366,6789163015433339715732),(1367,140754199961769),(1368,1130524467044843668),(1369,105181121517887267174752284),(1370,572010485164728345),(1371,4685909891720273322016),(1372,9224227824150620070045),(1374,824258248953725061),(1375,544996034964398118),(1376,544994935452770340),(1380,3837386660635610390535),(1381,9408979023553500029150),(1383,14831755346),(1384,9445872513899807023186),(1385,9224480048822248685746),(1386,2990417),(1387,33539064520742),(1388,47832447000584),(1390,423386199231766547),(1391,255042852133805447216663412740),(1392,17115717215089039464917264092310323204),(1395,722988418703555085364703068164),(1396,9408884439712303276198),(1398,110016824845891428028088388),(1399,110016824845891427021455428),(1400,69826371084375),(1401,3763487110841554223108),(1402,38386900045993434027507756),(1403,4027015221),(1404,140204712927415),(1406,191870819483724),(1407,307037240588872628475169177628),(1408,9076870067985376010409),(1409,76473819184913245789298838),(1410,30224768984008543076139012),(1411,572010485164728352),(1412,436899197473169440),(1413,1819487238497837088),(1414,4058752127205888016406),(1415,55528894382121),(1416,92918531563654),(1417,1071983716921057446),(1418,8744747577974843482260),(1419,9076622342514455814294),(1420,846777347407683748),(1421,1783478785128718412),(1422,9187334333253415149718),(1423,8449433044008532385925),(1424,77078245480485829779841196),(1425,391847256133115929),(1426,1071983720276615337),(1427,3763541157889266212870),(1428,463904850171043881),(1430,1071984270166507591),(1431,391843405828792327),(1432,423386199232012307),(1434,28715308994614063085436932),(1435,855785096552431769),(1437,9076653869361651949734),(1438,69827377856572),(1439,468429893160902701),(1440,224854221955118),(1441,31131795439656287464644612),(1444,9076622340864583655447),(1445,53330475089945),(1446,161082346160172),(1447,68726725238869),(1448,11878776864),(1450,2576175538225075449395465706487852),(1451,11073454133),(1452,454896551270432809),(1453,34088820334630),(1454,30831187487404843432730630),(1455,631424986976103888759440015510),(1458,8523726907),(1459,1842033274382549031),(1460,14942047364883322912774),(1461,1842020078028251140),(1462,9076653868811761819798),(1463,13221158997),(1464,423386199433338905),(1466,9445746397716004733073),(1467,30829748429675369062522886),(1468,12818284576),(1469,653650476290362128947812024324),(1470,77078319276469324007325886),(1471,222109872152620),(1472,1253472),(1473,91813382119446),(1475,554003234286264358),(1476,2287666511357753499685),(1477,468430992672546863),(1478,2213848007116476194855),(1479,7748456756011550802067),(1480,53332018634781),(1481,47831507476487),(1483,6612379995671306050116424070217734),(1485,1819524072674402333),(1490,3689691126247949672454),(1491,1148518522441482390),(1493,37935298846725),(1494,450407797197316118),(1496,1139511323186667673),(1499,55617340012335922936791142),(1500,14905541200598582689821),(1502,55528894308381),(1506,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752133,get4 s2752133 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752133 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac103844d0ef5 0xd9c1db83a50c62 0x12ac20387c30846 0xcf44a8846d05be) (w 0x27409d803901c2 0x81e00c84af0962 0x7f43be84dd14b9 0x67429f85c70a02)) (q (w 0x3402d844d0ef6 0x18c41b5836705be 0x1f0c21183b7074a 0x38410380b50186) (w 0xcf401c8951085a 0x12bc258809d0276 0x11b400c84070956 0x113413187508073))) (q (q (w 0x27623581e080b7 0x27407481f50cc1 0x101c217805b06d6 0x2cfc1b0405b876e) (w 0x17e42ae890704ca 0x6fc496409d89be 0x15ec04e833f0bde 0x38c04f80a109be)) (q (w 0x197c5938465076e 0x135c34183cb0c82 0x16c2328aad02b6 0x143e18423076e) (w 0x10bc01b80d3133a 0x6401c87ab080e 0x16e23682df0206 0x2763fd847f0add)))) (q (q (q (w 0x27404fca2d0e4d 0x2fc05a80c30f86 0x16e00c846d00b6 0x14242bd80a105e9) (w 0xf4c3e1846b164e 0xdc2d589f11116 0x643d58407085e 0xcd440a883e813b)) (q (w 0x13ac52c8a630143 0x101c21787870f26 0x34c08f8a65076e 0x192a071c0190f56) (w 0x4c1b5810d02be 0x2b8434e8b9681d3 0x38c07489af0cda 0x11b40028a6507ee))) (q (q (w 0x101c2178037133a 0xe404e805b0f56 0x207c00c87c3076e 0x286440a40e38eae) (w 0x47c3c387930966 0x414197806c81d3 0x4161b587150e1a 0x266c36585490441)) (q (w 0x2bc4284857b0506 0xcfc1ab83590b62 0x4340af8a9d136e 0x540748383020a) (w 0x101c009836b002e 0x18ec1db8463133a 0x2dec1784015850a 0x2e5c2418ae10632))))) (q (q (q (q (w 0x189434e86bd0c6e 0x18c4311866d1086 0x101c2178037133a 0x245c197871c81d3) (w 0x14fc086850102be 0x1d4c382875b033a 0x10bc23680e3002a 0xd9c02d80d3080e)) (q (w 0xedc074836b0026 0xe43d5809d0f86 0xc7c40f80050032 0x5406b8710802b) (w 0x5601c805b0f56 0x101c4d286e70c49 0xdac31482f8813b 0x18ea071c5a50026))) (q (q (w 0x1c1414288750502 0x16943d580d30bd6 0x35c071809c81d3 0x207c3e1801501d2) (w 0x101c217803700b6 0x138400c80390f56 0x2c0200ac7450072 0xe62d08a77120a)) (q (w 0x10bc059816b0f49 0x15841ae405b880e 0x2204107409d8bea 0x260c1ae40b380ea) (w 0x6345bf8af501c7 0x13bc10e854a81d3 0x5418b85cf0532 0x16ac445869f0da2)))) (q (q (q (w 0x207c00c84af0962 0x87400b8184820b 0x4ee18b85cf0532 0x9e400b80e906dd) (w 0xc543e482990ae6 0x19e4345869f002a 0x6425784b1076e 0x12bc25583b7136e)) (q (w 0x41440f80190962 0x24141a68a2e81d3 0x1f0a082c6dd0a36 0x195409d418581d2) (w 0xf4c21185ab0d8a 0x1084203842f13e2 0x5400c8005080e 0xd5c14c4005830a))) (q (q (w 0x2e944d2810d002e 0xedc2038a9501ae 0x2a74388813b806e 0x22ea0c6c4cd076e) (w 0xdc3e481b50276 0x5400c818d037f 0x6143d58407085e 0x636226881f000a)) (q (w 0x7865bf89070bf1 0x1a7c0f083131505 0x7ac23e41e1876e 0x1c8c54e833502e2) (w 0x7820f5c2db08ca 0x1df20f0c0370706 0xb241ab81cf09ae 0x17e42b98335052a)))))) (q (q (q (q (q (w 0x2c9c1e583d30be6 0x26740da81eb03c2 0x34c16d8103076e 0x101c3d5842f006e) (w 0x140c280150032 0x2a720dac18d103e 0x4ee1db870b0276 0x135c2fc83571505)) (q (w 0x78459383cb07a6 0x6fc09d846500b6 0x10bc01b83b7133a 0x5400287ab080e) (w 0x61440f818d036a 0x11b43e187570032 0xa5410c8190800b 0x3a42704015852e))) (q (q (w 0x162038421000a 0x280a00cc2850dbd 0xa94457832500ea 0x146a02dc2850b2e) (w 0xd9c1ce40e9920a 0x61612989048277 0x70c52f8b130592 0x2b4006418d839e)) (q (w 0x26da0dac4e50b22 0xc9415741bf876e 0x23d20e1c34d00ea 0x143cb41e18b56) (w 0x7d62388b0683d7 0x31c50f420782d6 0x16e0f5805b016e 0x7ac02d81c3116d)))) (q (q (q (w 0x7fc1cc827280b7 0xa1445780748437 0x73c3fa81b48443 0x24fc16581b5838e) (w 0x225c152819b0442 0x7ac2cb828514ca 0x98e061800c8443 0x1d2132c0a701e2)) (q (w 0x1c9a00dc2c70036 0x112c3c1428183c2 0xa04141c72b145a 0x6c16581c7107e) (w 0x29c13280cf115a 0x165c142841b0442 0x32110c05b03d6 0x1c8a132c0c3016a))) (q (q (w 0x78437f82070896 0x24ac2c842078506 0x33c0ca84e50156 0x20fc45688b300da) (w 0x73442d8265040e 0x88408f824d059e 0x7ac2cb82850836 0x1504478420780b6)) (q (w 0xa1427285910bb2 0x14dc10d42218b2e 0x3449380ad0442 0x6417d883f101e) (w 0xa141528a650596 0x6d42cb88970336 0xa141528a650b2e 0x7fa00cc8970336))))) (q (q (q (q (w 0xec17d880f0a82 0xa9400c893f039a 0x98a00cc285112e 0x6c06741b5814e) (w 0x3200dc0a7036a 0xa14165801b115a 0x33a00dc0a70b2e 0x169a0dac41b089e)) (q (w 0x86e2a0844b0c32 0x240420388c70e45 0x1e0a110c4070896 0x88420f844b10da) (w 0xab4203883f0436 0x81c00c801b038e 0x6e20d81eb00b6 0x29c00d88ad0369))) (q (q (w 0x6e0f5805b0032 0x29c00480f1019d 0x7ac20d80190036 0x20fc474401980b6) (w 0xd4410d401b854a 0x165c12682ad107e 0x2a3c00640f1916e 0x1b40ca84e5041e)) (q (w 0x6c07888ad1166 0x22dc12682cf039a 0x16c1038019023e 0x1d1414281eb0b2e) (w 0x6e54381548033 0x14dc3db81850db9 0x165c167858d0592 0x3c629b8a1a80b7)))) (q (q (q (w 0x1d1a0c2c1991171 0x1400c82dd05aa 0x83c43d895a8033 0x81e25587aa836b) (w 0x243a02bc05712f1 0x1544107421b865e 0x245c45c820e8443 0x804122883f14da)) (q (w 0x674039853f03fa 0x6d619281b484c7 0x996280855709fd 0x7aa140c0bf053d) (w 0x643ab4283889e 0xa7e02f84948033 0x1c42157c44b03d5 0x183c40d42838506))) (q (q (w 0xcfc3d442f18b26 0x15e136805685eb 0x1dfc17cc16b0f71 0x661418019055e) (w 0x2b8418fc36b0845 0x101c58484ab08de 0xbe43c2435982d6 0xe66463879886c3)) (q (w 0xfde24484970755 0x10ba20fc5690c19 0x2c9a236c3830962 0xcfc071447d8066) (w 0x2094277829881c7 0x1a43ab4495862e 0x12ce1c0842e892f 0x16a26ec55904e5))))))) (q (q (q (q (q (q (w 0x1d458e405b839e 0x13ae00b882489c3 0x14022a4c8df0031 0x5b41fa45578afe) (w 0x171e157861c8adf 0x18622ecc47110fd 0x17f43db45ed855e 0x17be0e78a5f0592)) (q (w 0x1dfa312c44f0b8d 0x227400c4629855e 0x14dc2f746378c52 0x17be25588a48a6f) (w 0x189438a816b1111 0x18f615786370f06 0x5ac08380db06b1 0x1564496435989a6))) (q (q (w 0x1f840d785890c1a 0x190625183510fbe 0xa34006800f15c1 0x36c1a887e10562) (w 0x2c242378641020e 0x1e4c210816b080e 0xb7431e85ed0a6e 0x1e2c2e384070b2e)) (q (w 0x18dc3c186250e2a 0x1ee43ad4537855e 0x1c540b585370bdb 0xabc31b87830c4a) (w 0xa3442c85008a6f 0xd443f082b10b1a 0x186630c808d0332 0xae20edc24503b5)))) (q (q (q (w 0x222430c463d835e 0xb74312871502d6 0x1e0c2e385370a7a 0x1c5229bc2af0c6e) (w 0x14dc3ad862505f2 0x14de15786370f06 0xe42e3c34d05a5 0xe045094619839e)) (q (w 0x7ac29b8aae8c4b 0x18de23888da8a6f 0x1c522a4c5370a91 0x19062a481eb089e) (w 0xd660b584ab06b1 0x19040b585370bd9 0xabe15785490f06 0x137229bc38515bd))) (q (q (w 0x16140c244dd8702 0x108a2a4c5e710ae 0x17b614b89a5002e 0x119408986490ca5) (w 0x29418983090322 0xa5c210800301be 0x21b413b85ed052a 0x9ac10740a5880e)) (q (w 0x6465a681908227 0x6fe21181bf0841 0x264230cc5a10c31 0x101c211842106d6) (w 0x80e19b82028c83 0x1fa2076c49901d9 0xf6414c46498aa2 0x4414c43d9904a))))) (q (q (q (q (w 0x193e30a877e8c97 0x7aa32dc1eb055e 0x196c15785c50bde 0x198622787168bdf) (w 0x16a331c44f0e21 0x28542a4405b85ba 0x15041ac87890aa2 0x16c270878f0662)) (q (w 0x183c3ab872705ba 0x101c43682af03d6 0x17bc08380d316e2 0x2294141865b02d6) (w 0x16e0f582af0b8a 0x3c638882e301e1 0x16c0f58aaf0ead 0x1526227870e86b3))) (q (q (w 0xc7c31889a70841 0x81c06f80e1080e 0x774203846d014a 0x64314820701c2) (w 0x3c42a4431f86b2 0x12ac1ac8b71063e 0x3c602d81eb0c52 0x1e1218fc7e70529)) (q (w 0x2c8a236c2f90896 0x164c4a98549866a 0xa0c5b884a308da 0xabc00c80f106b2) (w 0x181a00cc05b03d6 0x164c3d584a30a92 0x275428a405b8b6e 0x7ae0c387b281e3)))) (q (q (q (w 0x2212141c33d1651 0x5a454b42af82d2 0x11b6183829886b3 0x16a28ac2510591) (w 0x2074360405b81ba 0x19244a245498532 0x164e4a98353107e 0x108a2f7c8b5041d)) (q (w 0x176c0a0462989da 0x8628084fd0042 0x10c212ac25507c5 0x2f401043e381c2) (w 0x6a4280402186f6 0x69c28041a989fa 0x247439b464986f6 0x199e2b3851a8cb7))) (q (q (w 0xd9c2f385850351 0x2f4210842308c6 0x10844b186c0817b 0xb4c0ea85ee8cdb) (w 0x95428f467b8b42 0xa2c15e87b7041e 0x207c5d58a1684ab 0x1ff4276881e857b)) (q (w 0x199a341c0050cfb 0x199e2cc820f1126 0x2c0a342c373109d 0x19ea343c585030a) (w 0x62414c467b80ea 0x1a3655c820e8d17 0x1a2a348c5291355 0x9ec14b4697860e)))))) (q (q (q (q (q (w 0xc4c184839f0d33 0x137c0c484f506d6 0x101c336439f8a52 0x263c431466d8a52) (w 0x36c06b883d0c5a 0x1a2c08383130612 0x62427a836b02d6 0xe7a294c52909be)) (q (w 0xa64203884b006e 0x12ac3d585290312 0x16e424785e6873f 0x13760d784dc891f) (w 0x17dc2f98339120d 0x5be1a5816e8a53 0x1e221a5c07b00e9 0x118c3e146a18312))) (q (q (w 0x17942db879a8d47 0x1e6c46983288d4f 0xf2432046a78d4e 0x1d444f46a98756) (w 0x1d5c3548553041e 0x5ac0838b7101a6 0x1dfc33184ab0b2a 0x17942c485b90b76)) (q (w 0x3c2354c6970bd2 0x1e22078c5850b52 0x1a9e35186a70d52 0x1e2434b866d0f1d) (w 0x21b4393466d8d4e 0x101c353c77f0d2f 0x19b6225866d0d53 0x1cda359c4a3132d)))) (q (q (q (w 0x924137466d8cda 0xf244c842498126 0x46c06883ab001e 0x2c54118813d0152) (w 0x118c081841b0aaa 0x1ade03a84b48d6b 0x179a35ac5530d69 0x118c25586b501e2)) (q (w 0x1d42c682548d6b 0x7544e742558d6e 0x95433d82d30baa 0x185421486b500ea) (w 0x165406984630c1e 0x19ee1ac86fa84ab 0x1a2c183825502e6 0x41c5b887890eae))) (q (q (w 0x956255887102d6 0x2a408d897701a1 0x154c1138231027a 0x14d412a40a982e6) (w 0x1e241cf878e84ab 0xd1212ac66304aa 0x9543bf439f8c5a 0x1e1212ac615119a)) (q (w 0x27c3bf46b5919e 0x185420382550d6a 0x95639b866d0c1e 0x265a336c54f15a1) (w 0xb9433683238646 0x14ec2db8819089e 0x882172c4070f36 0xb9412a42218b76))))) (q (q (q (q (w 0x154403a868c85cb 0x2294172466d8bce 0x238c00642e58b8a 0x153c25085e08d1b) (w 0x3c4294878e8d6b 0xc4c2f280f18b52 0x118c58483d9060e 0x36c203887108de)) (q (w 0x12ac0b5810701ae 0x1ae629d84e70cc6 0x23ba35fc0db0f55 0x1ae612a82e50d72) (w 0xd12361c1eb0525 0x3c4336823516d2 0x11bc23183070626 0x35c1ec816b10e2))) (q (q (w 0x5ac35f82071612 0x139c203844f0e22 0x28b4393853b0956 0xf8c06f85ec81e3) (w 0x3c43ab8277040e 0x1cdc25584e7080e 0xb9435c86150efe 0x12408540df84aa)) (q (w 0x37e06f874481e3 0xca42f282210bd1 0x9560ea85c68443 0x48e2a881231171) (w 0x242a172c4990441 0x13a446043e38ace 0xf1a274c35101de 0xdcc25083ff00fa)))) (q (q (q (w 0x60c14943738a9e 0x4f408b80d08a77 0x22e40d2822b0282 0x168412a41a58662) (w 0x2bc22e841884ab 0x2be145885f060a 0x2c7a22ec2851121 0xb5408f45c7850a)) (q (w 0x185626488fc823f 0x27a235cc59d1641 0xb7c13146bf8b3e 0x18ee2c4863a84c7) (w 0x26ea362c32f1001 0xcc5d244fb89f6 0x15e0b980568d97 0x19a336c3290cd9))) (q (q (w 0x75c515406782e6 0x101c567880a8da3 0x112c354860f0b6e 0x164a354c0df0f36) (w 0x14d44784593897e 0x118c4f781aa8a6b 0x18ec2ac84d30a5e 0xcd441f888f0bf2)) (q (w 0x41c069824d125e 0x12ac2cb82d902d6 0x204c368830e8a5f 0x165c16c8a2d0dfe) (w 0x113e297844f050a 0x1aa4227864f0a69 0x18ec2c8444f81be 0x6ac116848f0832)))))))) (q (q (q (q (q (q (q (w 0x223c255842909ca 0x40c00580cf107e 0x764004885b0836 0xb641268285059e) (w 0x68c03a400b8b2e 0x22dc41f888f0016 0x5ac08380d3049a 0x27a005c59705b2)) (q (w 0x23bc00587111762 0x2e35480df089e 0x27e06e820711dd 0x12bc0df40cf8eae) (w 0x2c067866281bf 0xb743ab400b8d52 0x22942a085a6819f 0x620d5c0cf0b8a))) (q (q (w 0x6ac00541bf8a4a 0xb7630783608357 0xbe43a0805b0f09 0xb8c388805b85ba) (w 0xb7622581ab0016 0x2064225805b0cc1 0x2c2a081ab05ba 0xa3449e813e80b7)) (q (w 0x734035800d022e 0x8b411881f90402 0x18ec19885e7044e 0x63425584e709ca) (w 0x19b209fc5eb01a6 0x82409f87890d0e 0x118c2cb854109c2 0x12ac08380d310e2)))) (q (q (q (w 0x28b43ab872702d6 0x16ec0c2820e827f 0x23ba0c6c66d0b0a 0x2c33180cf027e) (w 0x112c3a040cf80b6 0x4fe06e8207149e 0x77400c867d0149 0x4fc3e9820701c2)) (q (w 0x1d14005805b019e 0x1504178879a8033 0x11cc0e1872680b7 0xa140e782cb09a6) (w 0x33e17085950eae 0x16442aa83a71411 0x91c23185bb139e 0x7fc16784d3101e))) (q (q (w 0x139402f81cd127e 0x2c64036800d032a 0x106c433832f0d8a 0xa142cb82e10852) (w 0x4fc3108726827f 0x5ac25580cf0eae 0x198c2a0805b11de 0x62067c00b0032)) (q (w 0x198a005c00b00b6 0x1e5c067800b013e 0x73c2d081048017 0x15f42c482d28033) (w 0x83c2dd80ae80b7 0x2a6404fc83f00ea 0x14c414284e304aa 0x1d448f80b2819f))))) (q (q (q (q (w 0x13242b283ec820b 0x16341438666827f 0xcbc10d8a11032a 0x70e08d81528357) (w 0xf8a088c32f0221 0x138c057820f0a62 0xd4c20f42078692 0xfec26d421b8992)) (q (w 0x4fe1c6813e8463 0xa1e39a852b0ef9 0x33a16ec52b0e6d 0x1e3c27186491442) (w 0xbb4175865b05ba 0x14942d2841b0852 0x226a170c00b000a 0x135c2f985f906ae))) (q (q (w 0x12ac42583cb07a6 0x2d743e142e3880e 0xb8c2038431006e 0xde20384ab1096) (w 0x212c45e84dd0bf1 0x123c1d542e38956 0x16dc19482070aa2 0x101c436420787c6)) (q (w 0x12dc243824085d7 0xbac3bf86110756 0x10a451882070e4e 0x149427186850836) (w 0xb743c782ad0cb6 0xa62120c00b000a 0x149418a881f1132 0x2dbc0d442f1800a)))) (q (q (q (w 0xdc5c040218042 0xb5c3a282410f36 0x2c00282dd05c2 0x128c2598a7086c3) (w 0x101c0da85210ace 0x16941b082e71532 0x196c16e878f09c6 0x143cd85b70a4a)) (q (w 0xe3620386970016 0xe9e3bf86110b25 0x1e3c3cd8599071a 0x1694173865b05ba) (w 0xb9e005800506c2 0xb9c19e82e31701 0xb743c783610eae 0x14292840705c2))) (q (q (w 0x14b43a942e18016 0xcf417142e78e62 0x15fc2c682cc86c3 0x234c3518220871b) (w 0x1c9c16e878f0cb6 0xf8e005800505d6 0x14941f185dd0041 0x1d5c17c871102e2)) (q (w 0xb743c784e30482 0x1417587270cb6 0x8a424740218016 0x8427f80290756) (w 0x28c434282eb0e4e 0xb743c784e30a4a 0x8600580050cb6 0xbc439388d301d9)))))) (q (q (q (q (q (w 0xb743c7865b09c6 0x1dfc308800b000a 0x12d2010c7450042 0x147c12983810c8e) (w 0x14942d081d51216 0x812076c4e3000a 0x3b43ab833d1646 0xb8429282e50246)) (q (w 0x1e6c01b877f0932 0x138c01082f10e4e 0x196c3a282dd0f1e 0x19b2091c00b000a) (w 0xb842a885d501da 0x1c9c01b877f0932 0x1e6c091874505e2 0x1e3c32d84e30042))) (q (q (w 0x48e005800505ba 0x8ac0d280bd0281 0x48c27f80290452 0x1494203841b02ea) (w 0x1e6c01b877f0932 0x138c01082f10e4e 0x196c3a282dd0f1e 0x17b2014c00b000a)) (q (w 0xcf413b805112a2 0x843cd80290eae 0x196c27384070e8a 0x32010c00b000a) (w 0x6d42b38a710726 0xb8420386970d8a 0x196c27186491532 0xb743c7879b0a4a)))) (q (q (q (w 0xe9c00580050042 0xb743c7879b0b32 0x8400580050cb6 0x1d5c06980ce8053) (w 0x10a425583610862 0x1e3c29284070836 0x84002865b05ba 0x27a014c00b0052)) (q (w 0xb8420d842901da 0x1e3c27180211532 0x14292865b05ba 0xf7410240218016) (w 0xa43bf80210eae 0x2c002865b09ce 0xa608e84608043 0xde3c685270f29))) (q (q (w 0x156416983350bf1 0x34c28f82730b1a 0x168442584310702 0xf2c320409f8956) (w 0x43442584d70d96 0x41c26980d708de 0x12ac203816b103e 0x20fc4b4820e817b)) (q (w 0x35c0928242819f 0x101c08380d301b6 0x34c0e7811f0e8a 0x1e6c3dc81070eae) (w 0x842e2816b017a 0x25243c440ed8e22 0x1dfc57c879a8247 0x2c002812301da))))) (q (q (q (q (w 0x6962c285e4824b 0xcd424184af1175 0x34c5b582d30d7a 0x12c4579422984ea) (w 0x10c446480330483 0x9ec18a82290212 0x13b41b582970532 0x14142e281250f12)) (q (w 0x48c0e785a101da 0x108c21083b70042 0x2c20380050e22 0xf8402387b0824b) (w 0xe04139810904a6 0x29bc0698af91192 0x1d1416a8285023e 0x73c2118367024a))) (q (q (w 0x1c440108525080e 0x1409180ed0efe 0x5743ab40ed8016 0x1c4401081dd01da) (w 0x7fc11181f281db 0x73c039852514aa 0x1407682db0246 0x292092c0210016)) (q (w 0x296203868300a2 0x840ee87451702 0x2c092875701da 0x1e6c0d5869683e7) (w 0x48c292840706c2 0x7cc16f81250eae 0x2c002802101da 0xe2076c0ed1702)))) (q (q (q (w 0x251c169820704a6 0xf940e785a1055a 0x1d2a01cca77164a 0x9d414582970cce) (w 0x6042a784730072 0x27c15984fd0842 0x207c464836701a6 0x73c203841b0852)) (q (w 0x1429284e3030a 0x8453b83810016 0x8d40c6403981da 0xc00083d9068a) (w 0x1e3c3d188470d3e 0x8400285250d4e 0x119440f83b708c6 0x3b427384070842))) (q (q (w 0x601c87450016 0x1dfa01cc33516a1 0x2943bf40018002 0x2c00087450eae) (w 0x37a000c02103ba 0x57c1ab88bb0962 0x17b415e83d90f36 0x2eb406d80d715f2)) (q (w 0x133407684e70b8a 0x207c2038421076e 0x63a28001040a 0x25441b786930405) (w 0x17b400b8313076e 0x207c3fe80690842 0x1d5c203827700a2 0x407684e70e8a))))))) (q (q (q (q (q (q (w 0x71c54882ca8003 0x155c2ee85df019e 0xb54142819d0a06 0x108a028c06d065a) (w 0x1494203805106ce 0x1400080ed0042 0x98c388400b8016 0x3b401081dd02ba)) (q (w 0x600587570002 0x1d9a005c1890a91 0x111c3cb40218002 0xeaa067c021014b) (w 0x11206fc48b0936 0x9449a404580b2 0x14c41bb845b0352 0x1e6a076c4e3093e))) (q (q (w 0x2ad426981258d66 0x79414c418588c6 0x12ac31d418d86ca 0x17942db879b0353) (w 0x34c0c2818d060e 0x6163a2810d020e 0xcfc24f87d70eb9 0x263c1a2871d06c6)) (q (w 0x18b41838309062a 0x41c026818d01ae 0x1cf43a68b93021a 0x1cea0c2c001030a) (w 0x6ae55a84d30d66 0x7ce2db86e10f81 0x6a42f2822f0bc1 0x6ac23181f30e76)))) (q (q (q (w 0x1cc408380d30d6e 0x33c2d282ed030a 0x1594306418582d6 0x134c39684a306a2) (w 0x6ae2d083ab156a 0x128c16687cd02a5 0x7ce08384d301a6 0x7cc0bf854d1081)) (q (w 0x41c06985a1099a 0x1d2a0bfc4d30946 0x5fc19a835114a6 0x127c24584ab0356) (w 0x175c01084d30936 0x862d282ed08c6 0xeac213839b1461 0x186c454800d0192))) (q (q (w 0xa340eb8a370aa6 0xb2419885890b1e 0x168425a838d059a 0x186a0bfc5a505da) (w 0x81e0bf81f386a2 0x88e38d86c10e49 0x8a63a286c10f11 0x150c121c5510cb6)) (q (w 0xc1c14a874484c7 0x9d42c482630bce 0x1adc0f985a1059a 0x34c0c284cd0042) (w 0x33c2d282ed020e 0x218c3a940218e6e 0xd8c076823d05ce 0xd1438e898f02e6))))) (q (q (q (q (w 0x63418383150612 0x3b6316873d0e62 0x41c378804d01ae 0x1d341ac8b93021a) (w 0x33c00080210e62 0x75c1c980448043 0x860b58020808b 0x3240c2c0450019)) (q (w 0x8438841f38282 0x98e12d89c28043 0x63457c83450eda 0x1e12159c7610c5a) (w 0xc540c642bd8886 0xb86248849f0e46 0xd8c2a881e70451 0xb341678335111a))) (q (q (w 0x17a42c385890a86 0xc1c2d081a50bca 0x13415982e1031a 0x35c06982ed0002) (w 0x1cdc2d2810d01b6 0x8a6221861a83cf 0x1fcc391835102fd 0xb840c683150452)) (q (w 0x5fe00082b30b4a 0x1340bf83070319 0x43406d80d701a6 0x33c010873703ce) (w 0x3b4378417f8e8a 0x1cc43a6804f009a 0x41c01780d702fe 0x3b600080cf021a)))) (q (q (q (w 0x1d8c2a1852d0d81 0x126419882210bd2 0x57c35b871f0412 0x90c446417f8ec2) (w 0x150c2c38589059e 0x168451381a50bca 0x96c363418d8922 0x61c166833506ba)) (q (w 0xc1c14a829904ea 0x16844df877f031a 0x5fe2d282ed02fe 0x1694391849f040d) (w 0xa5c33686a0830f 0x75c16782750b12 0x1ec0a080c9001a 0x168435b82090df6))) (q (q (w 0x79e393818d91ce 0x1adc0f383310e4d 0x59c0af81870922 0x1d9c2d282ed02b6) (w 0x45c9802102fe 0x79e06780d301da 0x239c198807b03e5 0x1adc377871b03e7)) (q (w 0x1d040b3815f0922 0x8406981e70e7e 0x33c2d282ed0002 0x24a0f3c0ed02b6) (w 0x345ba8077029a 0x1c7c07d80f50932 0x1bcc0af840302fe 0x3b40ad80210ec2)))))) (q (q (q (q (q (w 0x42402780471726 0x536067800103ce 0x5042c789110651 0xde403b80c9084e) (w 0x1bdc3918a21093e 0x340648b14840f 0x8b42a88a7f0446 0x16ec488820f0a86)) (q (w 0x289c0d285e50b12 0x90421942238922 0xa542bc827b0f7a 0x2be415e8223060e) (w 0x81c28280fb01ea 0x840a6817f02be 0x2e4c076815b05da 0x79c084804d009e))) (q (q (w 0x13606785a50002 0x21c06888550755 0x24c08d81170152 0xcc403d813d0282) (w 0x1dc12489748153 0x1adc07d80f5001a 0x100c38f84990152 0x43b086f302be)) (q (w 0x13c0c640a982b6 0x1c9c35b83310922 0x1694176815f030e 0x3240a040d182b6) (w 0x110c103414d80ee 0x134054815f01a2 0x3b40ad82ed0042 0x79c084804f008e)))) (q (q (q (w 0x1d02026c0cf0b4a 0x13439f804f8886 0x1ada026c0010042 0x24a054c49103e6) (w 0x34608d81450802 0x1dc06480470272 0x2a40698a210212 0x57c24886ed0e32)) (q (w 0x134399873502ce 0x169417680010042 0x1d5c076815b019e 0x13604381568043) (w 0x2a6473814d0019 0x3b6271853108b5 0x19a010c0210e21 0x29ac0fd414d80e2))) (q (q (w 0x61e123820e82ff 0x146c36e82551209 0x16842f281a50b12 0xf8428d418d839e) (w 0x7ce03a805a83cf 0x5042f380231561 0x12440ba80c9147e 0x78c19f8634840f)) (q (w 0x15c420687af052a 0x27c4ce83b10af2 0xc7c269409f8956 0x265c52b84a304ea) (w 0x34c04f876d0b6e 0x1cfc3b0816b020e 0x2ad4396409f8002 0x88e231849f0e46))))) (q (q (q (q (w 0x57c5258b4906bd 0x43412c89f88453 0x17d43c2424186ca 0x34c083816b06ae) (w 0x1564482825300b6 0x6942d4851b0dba 0x73c2d082230bca 0x1c8c0b581aa8447)) (q (w 0xf0c231849f0916 0x88c2db87e90bca 0x6ae0e7809f062a 0x16dc36e87d50319) (w 0x1c8c24f85e5034a 0x604114824102d6 0xa5414c82750af2 0x73c04f85a10356))) (q (q (w 0x7ec0318a20813f 0x1bdc194826b04aa 0x9040b581670e46 0xa6413a81810452) (w 0x168404f8307052a 0x902031c745039e 0x2374114409f96ae 0x37c2f3418d862a)) (q (w 0x15940c081fb044e 0xa2c3db82970cce 0x16dc0e782750b1a 0x27a06fc1cf14ae) (w 0x11c3b380df060e 0x5ac083810d01a6 0x11c06f41ab839e 0x88e083810d01a6)))) (q (q (q (w 0x37c054858d007d 0x127c0e785a114ae 0x3240a640a98e46 0x59c37b80a91442) (w 0x1c8c24f822302b6 0x2ba42bc86248153 0xc1c19482950a42 0x6ac3b087230152)) (q (w 0x73c2d08001031a 0x67c1bf40a98b6e 0x2a43a240df89c6 0x33c03185a50c36) (w 0x126438f40638042 0x161400c40a98922 0x8b409e85e70296 0x9640fd81ad0456))) (q (q (w 0x186419a820706c6 0x5d40e785a105a6 0x6041f2817e8033 0x16343db82970dba) (w 0x1c9a067c1cf04ea 0x33c05487670032 0x34c04f8307008e 0x6340008107021a)) (q (w 0x79a00cc5a1039e 0x8ac2f3809b0b0a 0x73c2d081fb045a 0x1bec03a807104da) (w 0x73c2d082d304aa 0x16840e7818d0152 0xfc588414b8002 0x16842c6828d019e))))))))) (q (q (q (q (q (q (q (q (w 0x52c1948726807f 0x16840e7818d04aa 0x46408940cf807e 0x1dc012813d03f6) (w 0x1bcc0068a8500ce 0xf1404940258e3e 0x4740a285550802 0x19e2dd83050bce)) (q (w 0x9ac0428a2303f5 0x1bac5428067041e 0x73c00680df040e 0x2952033c0f501f6) (w 0x341608075032e 0x9206fc0fb01ea 0x3ec05481cf00ce 0x2bca012c0df01ea))) (q (q (w 0x1ef421983d10066 0xc1c14a857904f6 0x11c006800f004a 0x34c07d80f50212) (w 0x6342828001019e 0x59c01f85a1039e 0x1d1457c801902b6 0x34200cc0630042)) (q (w 0x19ba012c07702ea 0x8201fc30b0632 0x13d200cc0190a72 0x643ab40218026) (w 0x163453740198e22 0xe042ac83350a46 0x10c421a87e50f5e 0x2cb44b240638b42)))) (q (q (q (w 0x2e0c06e87bb0ab2 0xbbc5bb406781ba 0x1a411e8b2f0432 0x1ff459182b915b2) (w 0x271c054c0dd04ee 0x33e06e82770ffa 0x1cfc06e8883009d 0x141456c80cf0002)) (q (w 0x84c1b240198032 0x1c42027c3130532 0x1ebc17140198032 0xdf41d540cf8956) (w 0x37e0b5835e81a3 0x1ab2078c0db01e1 0x10c43f283d3081a 0x44e2558435055e))) (q (q (w 0x127c2dc8411114d 0xd7c19c898e8233 0xdc4213411d86ca 0x51645a886e827b) (w 0x8e011801f0125 0x52e257840d0861 0x19420a6c40f1661 0x2434217417582e6)) (q (w 0x24a0bfc7af0bf2 0x3844b9418d8102 0x6b647b8b588357 0x306060849f1555) (w 0x79e13b81b70571 0xb2a103c0dd1345 0x79a111c5810b1e 0xdb426a422781ba))))) (q (q (q (q (w 0x262c2ac86950c12 0x62c27881bd0a3a 0x137c29381b71582 0x6f62a783aa8317) (w 0x2c2a114c63d0a3d 0x96c1b1422b807e 0x2ee2115c22b0676 0x32116c9610d3e)) (q (w 0x150c0d6405580aa 0x6242f287c1060e 0x112437f41ad8b6e 0x1a440ef8abe8483) (w 0xd945c5803e83bf 0x1a7c3568267147a 0xecc278424382ca 0x14b426f8243075e))) (q (q (w 0x8fc1e983b88487 0x22ec15a884b0a16 0xcf407087af0bf2 0x1c02070c4ab1052) (w 0xc6450042498892 0x2adc356864504d7 0x13ec22487028567 0x112438642bd8482)) (q (w 0x258415942e182d6 0x12ac4ce84d70762 0x5341a086c28567 0x7aa171c2770356) (w 0xb8c14981ab11aa 0x18220a6c277029a 0x1a2c3a241ab8ad2 0xa4e39b81eb8f12)))) (q (q (q (w 0x21404a80470219 0x1b8c1e284490e22 0x1e6c41f85b70f82 0x135c1f787371262) (w 0xc1c149836504b2 0x15640ef878e812b 0x1f0430488d30a86 0x1cdc3c4879b107e)) (q (w 0xcd414980950946 0x256183836506be 0x1e243a281ad0f35 0x13ec12041ad8cb6) (w 0x5ac0b28249035a 0x6ac41f4095812a 0x1cdc0f5879b0756 0xd7c26983350946))) (q (q (w 0x59439341ab860e 0x127c245849b0356 0x1c9a04ac09508c6 0x7ac11681ab89f6) (w 0x135c1d88ab70e6e 0x9220d6c4ab133a 0x1d120efc1ad02d6 0x1e24393868b09f6)) (q (w 0xaf434582e083d7 0x77a124c16502d6 0x2540d6816503d6 0x16643c74095860e) (w 0x49a0c5c6070316 0x191432683b5022a 0x254412d830b007e 0x62c19a836306be)))))) (q (q (q (q (q (w 0x128c25281250eae 0x136439382110792 0x122c2aa83ab09a6 0x150c1e18463093e) (w 0x1e6c2db87e90bca 0x45639b80010f12 0x59438880c10e4d 0x30608a815b02d6)) (q (w 0x2c11681ab0e89 0x118c55b865b0f12 0x1cdc26984d70762 0x2e06084ab133a) (w 0x16a42fb83570491 0x90208ac4ab0bca 0x5ac0b28115093e 0x25439b80c10016))) (q (q (w 0x256112826e8017 0x1e3a060c3230ead 0xc8c24b411585ba 0x1c9c40886b50e8a) (w 0xd92093c5b702ca 0x30406e8a6712f6 0x1c4439b87c10a9e 0xc1c3cd81270892)) (q (w 0x1e6c0938a150016 0x1e3a060c00b060e 0x1c443a28019044e 0x62e0db8b0c824f) (w 0x18243c7855905ba 0x49c41f835311a6 0x128c092875701ba 0x1e6c22487110182)))) (q (q (q (w 0x2adc4d440c18e6e 0xd7c26b83b116fe 0x12ac1b2826104ce 0x24a093c737060e) (w 0x132c1ef817d00aa 0x239c0a7811b0266 0x1d5c077810500ea 0x8843a28085029a)) (q (w 0x1bec24f84fb0662 0x5940b687110e4e 0x12ac093815b02d6 0x10a439b80c10bd6) (w 0x1c42005c3070016 0x4943ab8449040e 0x1c9c0b2846309a6 0x1e6c2db85e5093e))) (q (q (w 0x13ec17681a880ab 0xacc089872701a6 0x1fc43ab84490e22 0x135c23185e50b52) (w 0x169413184d30762 0x2c02a84ab0e6e 0x15622487108017 0x2e3bf800b02d6)) (q (w 0x5941b28b9b1695 0x127c06581b08183 0x49657e84848227 0x41a093ca471581) (w 0x32c088413396d6 0x13440b486ac8223 0x135a0a6c12509a6 0x127c088414f956e))))) (q (q (q (q (w 0x5a60e287448223 0x2bba099c1330749 0x2dac34a86d306da 0x5f61e5842f086a) (w 0x4ca022c0d30089 0x14b4388899902fa 0x134c26b84690762 0x5f60b280010b8a)) (q (w 0x1c44099c9990265 0x5f425284a902ca 0x3402287568357 0x2ec06682071496) (w 0x14840c0883f131a 0xebc3c786fb09ee 0x1c443a283f30766 0x11dc5de84d90486))) (q (q (w 0x128c25484a50356 0x59430d85b702fa 0x14b4266800b0b4a 0x1342022c4490e6e) (w 0x13da0bec4d30ade 0x6ae26c83b3075e 0x6418381270f1d 0x49e14881890d16)) (q (w 0x19640c0893112a9 0x44c142898d02e6 0x49c3a280cb065e 0x34c06e875706a2) (w 0x1c440a6840d0862 0x14b400085c50e4e 0x16dc39b80450892 0x133400585a50c36)))) (q (q (q (w 0x5cc08880188227 0xfc43e786fb0f1e 0x5ac26b83cb079e 0x1c42088c7270e22) (w 0x44408983b102d6 0x11422487370a5a 0x1c440b581328223 0x129425487370892)) (q (w 0x26543a241118222 0x6aa089c1810312 0x1c440b581131372 0x112402281110e4e) (w 0x11639b85a50a5a 0x1e22088c4ab029d 0x10ac0834045808a 0x49e1ff89ec8227))) (q (q (w 0x158c13c8b8d0a25 0xc54372825b131e 0x11a4269414d8db2 0x2dac157414f894a) (w 0x1e3a0d5c3a50d5a 0x1d5c05d80cd030a 0x37455489b10e8a 0x10142ba87cb01a6)) (q (w 0xfc421784350df6 0x1c444cc81ab0796 0xec426b814f0e6e 0x112402284d308c6) (w 0x1c442168a4a830b 0x1d140d78ba68357 0x18b42ac814d0a26 0x34c06d80d71182))))))) (q (q (q (q (q (q (w 0x6ac45f84330eae 0x16dc25584a30226 0x1c444cc85a50c36 0x133400584490e6e) (w 0xa2089c1850952 0xeac10785db0822 0x148451881a309fa 0x138c07685310032)) (q (w 0x4cc1d681130f1e 0x186c39b87110b6e 0x61425184a906ee 0x114266800b0b4a) (w 0x1722014c14f0892 0x10bc37d840506e6 0x44e1e483cb07e2 0x1f4183893106c9))) (q (q (w 0x3442a783c7146e 0x1674336821b0756 0x103421880dd0eae 0x16dc0898aff08a2) (w 0x1cdc30d87270e22 0x2c2d280010b8a 0xa42248045099a 0xfbc26984630762)) (q (w 0xd641fa40d189ae 0x19e409286ab09b2 0x167410d866c8227 0xeac08380dd0eae) (w 0x127c08c8113075a 0x186c39387110b6e 0x13342d280010b8a 0x1cdc25284a90946)))) (q (q (q (w 0x2c224802901a2 0xeaa014c045099a 0x160420880d18436 0x16dc24f8aa902ea) (w 0x3ec3ef411386e6 0xd5c594870503a6 0x26fc01682350d92 0x1a41ab8b288267)) (q (w 0x1c3c099866d0e0a 0x3400c870305da 0x44c06480cb0172 0x1ba424f861b0b6e) (w 0x169422487010dfe 0x5ac02284cd0016 0xa6014816d02ca 0x2aa2089c2d710b5))) (q (q (w 0x176c41985910536 0x6434284fd1462 0x16dc271859901da 0xb7430d878f06ee) (w 0x133400585a50892 0x2e0148525008a 0xa61c0842d0451 0x24c0aa813102e9)) (q (w 0xbe402a404591fe 0x14fc1bb839c81db 0xcb432e883e8263 0x4ce2ce828505aa) (w 0x14da0a6c0ed0ead 0x53c08686ad0096 0x17c58841758706 0x1f2c4d88afe830b))))) (q (q (q (q (w 0x820d5c575081a 0x2bb2010c10d031e 0x18c434a86d306da 0x4c2010c4df0042) (w 0x1c9c3c488e7030a 0x34c1f7838102ea 0x36c06b80210eae 0xec400580ed020e)) (q (w 0x1714000805509ae 0x42e281ab085e 0x8626984d70762 0xacc34f89850181) (w 0x30608883b1029e 0x1abc59f8a010741 0x4c62bd86691336 0x643c780210e89))) (q (q (w 0x1a240bb40218892 0x4342168b6b0022 0xe9432f8175820e 0x5de25284a91636) (w 0x1e220bac66502e9 0xeac2b4866d136a 0x1d5c39388c10232 0xeb423b83b70776)) (q (w 0x2c0ee846302ee 0x15401084a301da 0x4433a41198b6e 0x8e413d80db011e) (w 0xa54083810d009e 0x1b9418a80df0532 0x5d60ba83a482ef 0x1c40b98a870089)))) (q (q (q (w 0x1bec1a888c1093e 0x5d41f987570e4e 0x46426c83ef02ee 0x64076800b03ba) (w 0x129425484a30892 0x1e6c2db80550042 0x1e3c3a280210956 0x2db2010c4490032)) (q (w 0x34c3ab83510b3a 0x2c0768021020e 0x4c43a9404580aa 0x205c217833f0a12) (w 0x103422a882115e2 0x1c7457f80cb065e 0x1d74088899d0182 0x118c1d884d701da))) (q (q (w 0x11408380d709a6 0x400580210522 0x37a060c0550b8a 0x28616a83070142) (w 0x223c0ca892b04b9 0x13342d282d50142 0x41c23180d30182 0x154005804509a6)) (q (w 0x14fc22d40c18042 0x65444485be81af 0xb541428133111e 0x3403a82b08233) (w 0x298c44780bb032a 0xb5422e8a210142 0x30425580450eba 0x8402a80ed0016)))))) (q (q (q (q (q (w 0x1e540d485e4808b 0x41c069811f0142 0x134c23181190c36 0x11402a84cd0b4a) (w 0x2c010814d05aa 0x1e54510811e8143 0x117405084ab0232 0x8402a800b029a)) (q (w 0x8602a816b008a 0x103457885071095 0x161423685e6808b 0x9ec06d8b048143) (w 0xa54083804f0532 0x3242c540c1862a 0x35c0608727093e 0x25240ee800f033e))) (q (q (w 0x48c1bb80510e8a 0x1540b58525029a 0x432007c00b0042 0xc5406080c98c96) (w 0x3b613a82968183 0xd244708a1f0cb1 0x179208cc5b70b3a 0x5ac04f830703e6)) (q (w 0x46430d8889013f 0x35c0c081f101da 0x127c00784cd0b4a 0x1d140b580c10e4e) (w 0x14940a6837700a2 0x2c0ee894900aa 0x35e01081230aa2 0x734169803903f5)))) (q (q (q (w 0x43400680d3008e 0x13e42c580b9020e 0x27a01cc57f0b1a 0x23430d8221038e) (w 0x35c2a884cd0b4a 0x304393849f0072 0x5ac00781dd1292 0x1541bb80510e8a)) (q (w 0x840918525029a 0x1540b588890016 0x140c0c080a0801f 0x1c9c24f800f09fa) (w 0x1443a2816b0182 0x48c4a4805506ee 0x84292800b03ba 0x91c41f400f829a))) (q (q (w 0x143416a8b1903f2 0x6416a828514de 0x73c01085250892 0x2e005814d001e) (w 0x1dfa007c4111151 0x3ec169400b8016 0x2e221800a8043 0xe606d83850869)) (q (w 0x1bea028c40f15b9 0x110c3bf408d82ce 0x28659f896a813f 0x82033c33d00cd) (w 0x168459d402183ae 0x1baa05cc1cf05aa 0x15aa060c16502da 0x94428b80d787ca))))) (q (q (q (q (w 0x18242c3805b086e 0x9ca076c59d0c0e 0x236208cc6bf0c02 0x15d421741318a86) (w 0x1d9a099c9fd079a 0xf620a6c0010016 0x2b2a0bac57904f6 0x123400741778b36)) (q (w 0x43401789ac801f 0x186a0c2ca07020e 0x6a62f485e70b6e 0x253a0d5c3210a75) (w 0x1094210802f0026 0x14420d6c107021a 0x270408580310066 0x1d3c000874c8063))) (q (q (w 0x15cc09885028067 0xc5c14c82950302 0x400587608217 0x5de25d81768263) (w 0x166c1f383eb1541 0x102c21041b182ae 0x75e1a085b2838b 0x77e23f88a11201)) (q (w 0x2a5a0f5c0ff14ad 0x3fc08241f182ce 0x1464128856c83e7 0x1ec09b42078a3e) (w 0x137c5c589f48443 0x63602c818c844f 0x87e10f821706c9 0x1e6238807909b1)))) (q (q (q (w 0xd8a114c0fb0cb1 0x1832116c5f9099e 0x261c4fd401b8036 0x163c1628436846b) (w 0x7ce0b981f28483 0x168c14680f9059d 0x91e19e80de8487 0x180a04bc081012d)) (q (w 0x16dc3038a7d04a6 0x976129856c8493 0x61a099c3cb0265 0x1ff20c3c2fb044a) (w 0x632112c10d0022 0xe4c1a1426787fe 0x97428d426f8b42 0x2bc15282bf0692))) (q (q (w 0x18ca13cc2850b42 0xa3614282a50586 0x754485825305a5 0xbec13c42538b42) (w 0x168436b82d307ca 0x161c105828509c6 0x2b405584170826 0xbec15f82a484f3)) (q (w 0xa741324293850a 0x138c057892f064e 0x105c20985870416 0x9e428d40ad815a) (w 0x168405580ad0526 0x3a436b40ad89c6 0xa14056859110f6 0x82c10685a109c6)))))))) (q (q (q (q (q (q (w 0x24bc1508264815f 0xbfc057828d014e 0x164418085bb05fa 0x138c2d0820b015a) (w 0x28c42e140ad850a 0xe5410340af8752 0x164405783ab0b7a 0xf0411782a90156)) (q (w 0x68c54c850109fe 0x138c2d081d5041e 0x972057c0ad050a 0x2ac16985910bfe) (w 0x1b5c1f28285014e 0x168427180af0a36 0x13fc11782a8814f 0x3d412940ab8346))) (q (q (w 0x2b405380ab041e 0x9ba053c28509c6 0x1924053800d09c6 0x82053c53109c6) (w 0x43bb40218b42 0x114c41b40ab8ed2 0x17dc2fa823b07ae 0x16ac46c83bb06ba)) (q (w 0x203a056c317105a 0x8e434040af8516 0x25fc1b2835f0ba6 0xeec41a40e9828e) (w 0x16ac41685cf013a 0xf5c2d585d108a6 0x221a04ec9410f52 0x19fa0eac56112e2)))) (q (q (q (w 0x13240d842078b46 0x4160b981048363 0x2322018c5270061 0x10841db81090d96) (w 0x211a105c81f080e 0x82c3d5800307a2 0x2dbc085420d9192 0x82a085c0050a4a)) (q (w 0x1e6c2cc802904fe 0x3745b888bf00ce 0x42c3a280a70eae 0x43cc8525080e) (w 0x196c08a84e309ce 0x1e62014c205000a 0x36c10640678002 0x207c1db84ed02ea))) (q (q (w 0x21dc2e08299052a 0x19c0028711062e 0x47c3ab410b889a 0x45609180d301ba) (w 0xedc235847d0211 0x19c203881f0842 0x1eac1e881230a0a 0x42c3a281151192)) (q (w 0x14014844d0e22 0x4242738bac8213 0xc9414f885c822b 0x67403682d514ca) (w 0x149439387450eae 0x1447d811501ba 0x424085802900ce 0x12e42794029840a))))) (q (q (q (q (w 0x82449140dd8912 0x16b422985d08213 0x12ec30882488217 0x1dc40008762822b) (w 0x14c41bd8500823f 0x138c29887e282eb 0x1f413342058b3e 0x400587648417)) (q (w 0xf3c1e689f0841b 0x46c2448460845f 0x16f408d801a8493 0x16f426186068037) (w 0x976142882a84a7 0x2664115884d0c59 0x12c134422b82be 0x18b43398265821a))) (q (q (w 0x21444b8803f0c56 0xc2c18c80d901aa 0xfe0b582471106 0xfa133c225073d) (w 0xfe44180d90456 0x70433286db0ac1 0xbcc56b8b6508b2 0x11640ea41c192d6)) (q (w 0xcf42d58941061a 0x99c10a81c1042a 0x21444b8888301b2 0x5ac123833d12ba) (w 0x149c4da403f807e 0x98418d83648383 0x151c59f8b3c83ab 0x91e25582f48457)))) (q (q (q (w 0x25f2133cb670db5 0x152c5a7426982d6 0x2cf2137c6d3074a 0xe3c08c4279843e) (w 0x10dc28b860c8233 0xa362db861c84ff 0x1732074c0e909b1 0xa4e23a84d10766)) (q (w 0x15d415c89e70a21 0x255a14dc579080a 0x11cc3b5429f81aa 0x44e2c081128543) (w 0x2112157c16b06c9 0xccc3a242b39712 0xaf634d83868573 0x2cd2124c4b90491))) (q (q (w 0x102400983af01b2 0x41c26c810d0816 0x11cc43688ab0c42 0x275c0c2416182c2) (w 0x5ee032817a830b 0x1db215fc14d0f31 0x1c7a162c7790052 0xb22169c7210052)) (q (w 0xa6216ec03d0076 0xc8459e821d843a 0xfd456a854a85c3 0x11e438f42e38766) (w 0xe2c21b42e588e2 0x4961d8812485cf 0x1dba106c20d0ee5 0x11d45aa41318262)))))) (q (q (q (q (q (w 0xbbe1848af685d7 0x47613183450239 0x1e64178c89d0ecd 0xbee21f877485eb) (w 0x23620e1c4c30385 0x43b742fd8ae6 0xc6c33842ff8ece 0xbf617e82948603)) (q (w 0xc1638f80010e41 0x502003c0070e89 0x417b4319864a 0xcf418b82b2863f) (w 0x2141a981548567 0x6d419282208647 0x46e2de811b0a42 0xc8c09b807b0369))) (q (q (w 0x21e400082fa8443 0xbec477887905ee 0xc9e06a888285ef 0x117a198c89d0ebd) (w 0xfdc0a0433382be 0x26c0428087012a 0x5cc013801f0046 0x25343a2401f80ee)) (q (w 0x9e264804c8047 0x1d12026c27916fd 0x49c49040958196 0x2fe05f874484f3) (w 0x55a1a0c8b70e89 0x1d12094c1590252 0x119c26942898512 0xd1645687448687)))) (q (q (q (w 0x94a065c0cb0631 0x57c027425386a2 0x2364109827c8633 0x87e189821f06ca) (w 0x1d1213ec553078d 0x6843a2432b8656 0x6560ca87448343 0x1d12151c2a30e89)) (q (w 0xb443a242a7854e 0xa96152874485a3 0x1d1216cc2d90e89 0xaa43a240c5818a) (w 0xaae15587448553 0x1d121abc7c50e89 0x31c3a2435d8f4e 0x2de05b8744818f))) (q (q (w 0x1d1205ac0b50e89 0x30c3a240bb8176 0x33606687448187 0x1d1216fc2df0e89) (w 0xb543a2419b8336 0xb5e16b874485ab 0x1d12142c2850e89 0x68c3a2419d833a)) (q (w 0x69e0d387448347 0xba2176c29105d9 0xa743a242e98522 0xcbe1978744853b) (w 0x1d12196c32d0e89 0x22cc3a24361911e 0xdb642d874486d7 0x1d121b8c8670e89))))) (q (q (q (w 0x244c3a24325864a 0xdee4a1874486f3 0x1d121bec8af0e89 0x9343a2437f907e) (w 0xe164928744849b 0x1d12058c0b10e89 0x26343a2438b8d9a 0xe4e4f98744871b)) (q (w 0x1d121cdc8050e89 0x27ac3a2439f927e 0xe9e4ef87448743 0x1d121d4c85d0e89) (w 0x28a43a243ad912a 0xede4248744876b 0x1d121dccb170e89 0x2db43a243c18b8e))) (w 0xf1649587448787 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,66527433515093),(3,8412152194057900466201),(5,139102516093015),(7,140202431127709),(10,10773348928149529100292),(12,1139537711398584407),(13,631423777459952433325743014045),(15,68009752086159050356695173),(16,1040435979809603719),(17,846777896961876020),(18,68007870329103000978653317),(19,9408771827179080302737),(20,123703179010133),(24,36573806527539157284364295),(25,1139528367697477686),(27,9371981942711529709673),(28,463922444504342535),(31,4685932415214223163417),(33,609136019573626447386241253544),(34,4685945929314459148375),(38,14905541237433698844704),(39,3557138464),(40,51682885181459),(42,1744920),(43,779215654804922503),(45,1130507972356915350),(46,10268852361),(49,571983915489803958286568579094),(51,8322211925),(52,4026982453),(54,1031427681043259561),(58,12819292332),(60,563003285440143392),(69,113260906021007),(70,9663946777),(74,117108525670452),(75,7674638256168252833927),(78,572025878998401084),(79,1744992),(80,2515276312909971273525938507595804),(82,1745016),(83,127008962437301),(84,3763527634444456624153),(85,1139547059529613432),(86,572025878998401077),(87,860288146155643045),(88,118208037281844),(89,67102135280663800793243798),(90,84122639949876),(91,86321663205428),(92,1040435979809628329),(93,117107988783156),(94,572010484829167641),(95,86321931657268),(96,85771571437601),(97,84122639835188),(98,117108257234996),(99,86321663090740),(100,270245116848054277),(101,66498779207027205682208908),(102,117107988668468),(103,70126220505421030774784055),(104,9408965512753275568303),(107,131407076188334),(110,1153045214363517085),(111,53330475188249),(112,69825498636343),(113,69827176136751),(114,84023517582450822507331602),(116,37782510945688110338900000),(117,100615582834820),(118,77380661294731186580938902),(120,391835709717291015),(121,74356870835014338048475289),(123,4021840617514677665836),(130,8191178622027387027601),(132,138551150108828),(133,68725852823612),(136,572010484829118496),(137,7785350257353310781588),(138,9408979023552627572951),(140,77077581330132535361192086),(141,5172586444332789281549260474712209),(142,1819524072003149856),(143,1139536064413335652),(145,126459139006569),(146,2515258979633616757054436358225948),(147,14631444625),(148,8191210138977971642510),(152,1139533865389334624),(153,468430991934496847),(157,1044949476047913029),(158,990909030104408212),(159,140203236384913),(161,8228238735114278961292),(162,5132068671379934140420398895186077),(163,68725651120160),(165,69825095983126),(166,16979533911),(167,436899197472735261),(174,391859900516728857),(176,436895896790343705),(180,140198000640052),(183,17114325164),(186,1040457423171911813),(187,1148557009174143191),(189,7231862353554629075077),(190,12396648918379894784076),(191,609136323133165828765366542398),(194,3726679202636423757849),(195,12819341489),(197,4058752127205888040982),(198,936836693155217543),(200,30225285519868054475153412),(202,95119098552372),(205,92919806599220),(206,125905424130100),(208,95118829854772),(209,125905692565556),(210,1153060608063275196),(211,125905155432500),(212,9335169523762027266236),(213,562979093835259945),(214,3394583758416938008601),(216,9408807865323961450646),(217,139103322218702),(218,1148517422460141725),(221,56628540227631),(222,1139541013222342862),(223,128104446746709),(224,544994935452770372),(225,9408825870374608806038),(226,6174711827),(234,68722496970784),(235,69826370822199),(237,1035927981732978822),(239,68725181480989),(240,69827377668125),(241,572024229395554336),(243,463901001746030614),(245,1148536114761842854),(248,2751668241),(249,8191322743263783526545),(250,4686035998007800537120),(257,222105577119788),(258,127008962699430),(259,968378385771675814),(261,923325895078453383),(262,1139537163924217958),(269,1148555360443424943),(270,59927410679853),(271,68723033874464),(272,5172564151134810630853120736002193),(273,950363987329343654),(274,247727118711201797),(275,468430992873742368),(276,9408695262138332397703),(277,4686036001857030864941),(278,4685968444013792444464),(279,69827377635407),(280,77379554490089513927573649),(282,3837386691972967055367),(288,74357129229051205103542439),(289,968375087236694163),(291,572025878663061551),(292,1126023616599310493),(294,9076626847213594787892),(297,1153061708849963191),(298,1040432131183337622),(302,7932928714644005372054),(305,69822142816288),(306,752682354924100121503320973317),(307,1652882090032988199),(308,563003285440167961),(309,24740957986833),(311,123315045737117300424278060),(312,11879645328),(313,1071984270166769830),(316,981881486327300241),(318,76472675594879163092541580),(319,42374213577181429352227435052864430230),(320,6789217066326187810969),(321,572013781216305193),(322,12282388532),(323,8486511172590022500448),(324,12013690932),(326,1157565308813115616),(327,9335160511064274591891),(329,563017030140936269),(333,609133602643964089856338354214),(334,103916265316404),(335,2089231806845254059076751081005060),(336,9298113844446847803421),(337,846777896962129972),(338,846777896961998900),(339,828760198978109492),(340,846774597487591476),(341,846777896022474804),(343,53330340872217),(344,855785096552456327),(345,572025875844210729),(348,9408969982263881269300),(350,1824005133320118278),(351,8322490455),(354,9371959417022582866041),(356,855785096552431766),(360,828757449729155124),(361,8301998720048258031644),(362,101717107875892),(363,101717107744820),(364,136901614297140),(366,855785096552194183),(367,101716168220724),(368,69827377405997),(369,4021840612566875078672),(370,954848891298914397),(371,74357129242571351646634134),(372,1116994424628510773),(373,314474553005990655443782287404),(374,1116994423688986677),(375,483381),(376,116556621946933),(378,138552692973621),(379,249),(380,53332152868889),(381,2039894),(382,68726724984885),(383,1139533865390080096),(384,1842040971165384750),(385,4649007398023202455628),(386,1139528367697264668),(391,6678405983748827086872),(396,29140078272537),(399,6510272597),(401,9408839372927153684625),(402,103915527053364),(403,53330005139475),(404,139100905914525),(405,103915459944500),(406,139100905906228),(407,139100905775156),(408,7896161295394677637173),(409,85771570913305),(416,1121500773102043188),(417,563003286044237856),(418,1121499673590276148),(420,140200551833772),(421,860288144678985869),(427,6936696433976699617332),(428,53329065615377),(429,141304358772860),(430,6936804526965497307188),(432,846777897297674292),(437,1121499673590530100),(438,9076626847211917049908),(440,9334881264244320411700),(441,1139536613564719249),(444,846777894210412596),(445,140200014716980),(446,828760199582089268),(447,139100905914420),(450,8449437545956878884916),(453,68915560921586090655162420),(454,74960337548573631176671284),(457,7859141735599918260276),(460,138544975355986),(461,117107988676660),(463,1121500773101920308),(464,4624854908890749959165362425724980),(466,224306412503116),(467,1148536114828992564),(468,86321663098932),(470,8449437548707335872564),(472,53332622811168),(474,8449437545957482864692),(475,828762947757178932),(476,9076622339214444511284),(478,37782953708079374922121269),(480,1031424930250530868),(481,9076653868810956357684),(482,76473819184913245789143092),(490,38387453479846891496267846),(493,118210855846020),(500,139654017573038),(507,123709890871453),(512,123709689569425),(555,906210194384796718875747663942),(586,563009883583717429),(608,139102919516317),(628,77078245408419437031456921),(629,382838957232398341),(650,8818399452329718177942),(656,1148555359436914863),(660,38387896242240906133602348),(674,68726255427661),(683,1112516666678870180),(688,1648378493358686257),(727,1153061707239112815),(730,247617327702713385267551584260),(735,9408668240540568223894),(736,68725584339004),(741,441397847553171511),(748,572025878663045173),(753,1153060608666992819),(759,75564874335436931207626909),(770,631425591586668726654827495614),(772,1153061708313116862),(773,631418941572030871145016434838),(777,1148554809748234424),(778,1148531716178313370),(783,213856219611140),(785,216055242866692),(787,218254266122244),(788,472933491916029989),(790,222652312633348),(791,3318039),(792,224851335888900),(795,563003285440004149),(796,3318025),(801,3173083187703512612868),(802,3320765255823988736044),(804,1044961022799421573),(810,3252517),(811,1319609671501783044),(815,3252519),(817,2039832),(821,217707194990636),(822,76473782494107423305220253),(823,222105241501740),(824,224854020571180),(829,79171347095577),(834,1139538264443338957),(838,63475173277805887074910340),(839,3252549),(841,3318085),(844,3557064723),(845,3318087),(847,222657145061452),(850,224307217989731),(854,405368501919383568),(856,3318097),(860,9408965508355497320620),(861,3318109),(863,70126220933327874010955926),(866,1139511872942481555),(867,2213848004917117108228),(868,2213848004917117394950),(871,4058752127206894788649),(874,69827377455136),(875,8560329705973257527462),(980,69827377741886),(982,563009333223923780),(988,47832447057945),(991,34088551882774),(993,6174728277),(995,10268893316),(999,495453140528439366),(1000,136349710483540),(1005,10268442710),(1006,7932847631706153353351),(1007,1148519072331514006),(1008,1148519072331612310),(1015,100065826471990),(1019,689132662241525788),(1022,3691421732),(1024,846777897163399315),(1025,959370087072440467),(1027,9408695262688423854230),(1030,121510330744989),(1031,105015844151461),(1041,139103053660317),(1042,46733808074805),(1046,69827377725500),(1047,69822679760934),(1052,743151116342337574),(1058,32989040255012),(1059,3689754181594427990020),(1061,572010484829143110),(1064,69822679744544),(1065,34088551882790),(1076,69827377856604),(1077,69822679785510),(1078,53332018872349),(1081,8389058613),(1083,8389361717),(1084,2039892),(1086,136901614182452),(1089,6509764630),(1092,10133700633),(1102,68725986992181),(1105,563000536661000252),(1108,1148538865957093533),(1109,53332018757661),(1112,71333560125763489279221905),(1120,1148555359906676919),(1125,247720521641435143),(1128,113263389155483),(1131,30240126844950),(1132,68727664902197),(1135,12214837301),(1136,9224480046622218576019),(1138,117110270566547),(1141,4095636594410358423596),(1142,572025878663061559),(1143,2039904),(1145,68723033899040),(1153,118209782145156),(1164,855785096552431751),(1166,125352446599209),(1176,9664077865),(1179,544992186539229222),(1180,97318457376933),(1181,6494006103054195196039),(1184,69827377872958),(1187,53803323994527483543601180),(1188,126451958227045),(1189,69825297080375),(1196,55529028624425),(1198,34088551653395),(1199,53332421550148),(1205,37478951172067865758367772),(1206,1026918033095172228),(1207,3837386691973973729321),(1208,69822679752751),(1210,7674638256169058181253),(1215,8389361723),(1216,9408965508355497582782),(1217,69827176046639),(1219,468430992672219143),(1223,222105241526313),(1225,1761364),(1227,1153061709319749815),(1228,22542136057861),(1230,8523595835),(1231,14631403599),(1234,3689731665791421562884),(1235,1837521980522930254),(1238,3726656680789526233092),(1240,3837386691975785865248),(1241,139652406165588),(1246,4575283473772683313201),(1247,3557138473),(1249,69822209974304),(1252,4648863265240792809516),(1253,38386863166017186210103340),(1254,68725584339012),(1260,1824027674583752780),(1261,1783495277937418316),(1262,1148536114828992690),(1264,563003286044188704),(1265,563003284902903825),(1266,68725987065885),(1272,69827377872990),(1279,7674638256168252850309),(1280,32988368936977),(1282,130300517253180),(1286,4021840609816753848364),(1287,53332622876701),(1294,6457112614906776092808),(1296,12282159236),(1298,1035925232349929606),(1304,1148545463832297679),(1306,1153061708313141438),(1308,1035923583082487951),(1309,563003283896442905),(1312,9076798001593970114695),(1313,69822679785494),(1314,3691421725),(1318,69823015346224),(1320,68726725247029),(1323,1148518522240155798),(1335,8523251547150365376678),(1338,727940178971584252433408524294),(1340,631424986976103888759909777558),(1341,563003285440069692),(1344,6789122479188201341073),(1347,16040902799),(1353,828762948495548566),(1357,1116994424628510761),(1359,9261373532570748764310),(1361,572025879535558743),(1368,1130524467044843668),(1369,105181121517887267174752284),(1370,572010485164728345),(1374,824258248953725061),(1380,3837386660635610390535),(1385,9224480048822248685746),(1395,722988418703555085364703068164),(1403,4027015221),(1404,140204712927415),(1415,55528894382121),(1428,463904850171043881),(1435,855785096552431769),(1438,69827377856572),(1440,224854221955118),(1441,31131795439656287464644612),(1445,53330475089945),(1452,454896551270432809),(1453,34088820334630),(1455,631424986976103888759440015510),(1467,30829748429675369062522886),(1468,12818284576),(1470,77078319276469324007325886),(1471,222109872152620),(1472,1253472),(1475,554003234286264358),(1479,7748456756011550802067),(1480,53332018634781),(1481,47831507476487),(1499,55617340012335922936791142),(1506,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752133 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d12187c30f0e89 0x1b43a241b5836a 0xa06140874480db 0x1d121e3c8010e89) (w 0x19243a243cb8d8a 0x2e605c8744879f 0x1d1200cc2910031 0x29c3a242919006)) (q (w 0x97612e8744814f 0x1d121e8cabd0e89 0x46c3a241138226 0x88611087448237) (w 0xa5a065c0cb0e89 0x4c00884230af2 0x4e17b87688023 0xa620bac4e302e9))) (q (q (w 0xa34304429789d6 0x1dca146c5990c1a 0x4521e9c0130002 0x5dc2cd85650366) (w 0x5de0328092822b 0xc920d9c30d0601 0x272a110c2210646 0x15dc4b743018762)) (q (w 0x29c0034323856a 0xf762c182a687b3 0x1b3a191c1b70645 0xc8e19183350b5e) (w 0x1912169c2d30e51 0x1240f743df83c6 0xf86005877483df 0x5621f1ca050a05)))) (q (q (q (w 0xbb404a43e5950e 0x161c2c4813d0fc2 0xbac55a413d893a 0x136026835e87cf) (w 0xaa21f5c1a10551 0x1b541ef43ed8346 0xd9423a8467042e 0x20b446c816b01c6)) (q (w 0xd0a10bc5ab062e 0x9d44ee4343894e 0x31c0a043df852a 0x84c42243f580ee) (w 0x260c11b8b868427 0x214c01a87be87f7 0x10941d781ac806b 0xebe4768066835b))) (q (q (w 0xc5c52883bd14f5 0x12f411843bd88e2 0x101e01a8b768463 0x103e4cc862d0239) (w 0xc941e380230019 0xb5415882851526 0x288406383d08563 0x5ac47942b18562)) (q (w 0xf1e388877f0f32 0x8bc2ad84b107a9 0x1b60368736845f 0x187a1e8c33d0159) (w 0x1caa1eac0d501b2 0x1de2150c2e50542 0x1db2172c76d0002 0xa43a74411913a))))) (q (q (q (q (w 0x103a209c7510e9a 0xc02944199592 0x260c4e1400381ce 0x1a7c1d2804d0366) (w 0x16ac0b689e30686 0x14e1008736809b 0xa9a0cec19d0e6d 0x1205ac0b50512)) (q (w 0x7f439b41b38a56 0xce4130867083fb 0x98c5a0835f06ca 0xe961eb88ea8403) (w 0xd7c18c82390d8d 0x4340838365005e 0x71c1924319862a 0xf5e16a82850596))) (q (q (w 0x55c104808103b1 0x107e1a884c703e6 0x4f406582510c09 0x194048413d893a) (w 0x109e042807704a3 0x50e264880d0285 0x884215c0650049 0x8c08480428443)) (q (w 0xdec388442d850a 0xf0c0428a388863 0x251c25f835102ae 0x56c14282ad0666) (w 0x10c40af859d0bd6 0xccc142860a8667 0xccc16a87e08667 0x4f43b04333850a)))) (q (q (q (w 0x4c4143807d000a 0x107c3c083ab0ede 0x70c1a080270786 0x1c8c37b835114ae) (w 0x16740ad82850666 0x57c0b581670206 0x214128413d8862 0x1dc07d8a2503b2)) (q (w 0x92c5be42519442 0xa1416582d9084e 0xfaa125c3510b3a 0x92c199c1b5064a) (w 0xa1c00287610286 0xb2c16c87810262 0xd442ce828504a2 0x1dbc5108077018e))) (q (q (w 0xf5c1ae413181fe 0x28841a8813105aa 0x4c62ce87230dee 0xb541eb835d0019) (w 0x136a0a1c3510b3a 0x92e1d583f707fa 0x28d412585690665 0x9c2125c0c7097e)) (q (w 0xe840448257004a 0x68400e81a7036a 0x9c2128c0c70552 0x22412b86150856) (w 0x2262fd8251064a 0x6d419281a10719 0x92c06380890436 0x56c08184bf0036)))))) (q (q (q (q (q (w 0xac03286fa8113 0x1fc0a0829d06ea 0xb0c04483ab07ee 0x31c0a1828505b2) (w 0x3ec07a800d0036 0x4f409884bf0b3a 0x10c40b3816b02be 0x1bea00dc35102b6)) (q (w 0x93c0aa838b004a 0x6c1658043076a 0x3d40a1800d018e 0xa1425f835101f6) (w 0x57c09e81310b3a 0x56c218816702d6 0x184c0df842c8037 0x167438f82d305b2))) (q (q (w 0x3d400684430e42 0xd4457c80ff01f6 0x57c09e81310036 0x56c218816702d6) (w 0x10e0af87268037 0x110c383407f8e22 0x22638987090052 0x124c0658ab10a41)) (q (w 0x1dc200801f0ece 0x1e5c37d80290236 0x841d484bf05ee 0x7e1a880b9050a) (w 0x59c00f82210de9 0x3403f83a90112 0xd4401080ff01ea 0x56c14280ef097e)))) (q (q (q (w 0x1dfa00fc01b05ee 0x1c4400f808982d6 0xfac006401f86f6 0xc941d481170173) (w 0x95425f81530166 0x56c14283510042 0x2ce03f801b003e 0x1ba403d83570171)) (q (w 0x484385830f02da 0x2e619281b502b6 0xfd40d083bf02f5 0xeac1ab800d018e) (w 0x5ac37b802700f6 0x6d419280b902ce 0xd4401082550386 0x56c142807f0166))) (q (q (w 0x6e1bd801b003e 0xa1416e837d00e9 0x1bdc0b18722803f 0xf741dc82810182) (w 0x30c0878061003a 0x3bc22682d702b6 0x7c5c7800c8043 0x2fc0878113003f)) (q (w 0x165c1b6402785ae 0x1bdc16b8a8080c3 0x84013872302c6 0x2ce226815b01de) (w 0x1d8417f81e10f31 0x2e421487da8173 0x9c39180b3018a 0x113400d815b0f0a))))) (q (q (q (q (w 0x1c82013c02101de 0x2fc3fb8441063e 0x1bc06040b382ca 0x9c059815b021e) (w 0x44c00f82d701de 0x56c01380b3021e 0x7e01080ef05ae 0x1dc1bc8025026d)) (q (w 0x9601487748043 0x9e21d84430ece 0x1be374816b0ded 0x2ce0b3816d0e15) (w 0x7c01380890e21 0xdac407893a804f 0x2dc192807b001a 0x93403a8347018e))) (q (q (w 0x165c1a08061059e 0xdaa044c2850f02 0x1ec02b893b12da 0x31c1878325075a) (w 0x184167824d00ea 0x5ac38985970682 0x4840ad82850112 0x7c059806f004e)) (q (w 0x7450e82ca80af 0xa9c03b8075064a 0x165c00ec37d054a 0xa14389830f001a) (w 0x31c00e40898242 0x5ac3c08a210b2e 0x15c07d80f50112 0x56c14280b300de)))) (q (q (q (w 0x27fa00ec027003e 0x91400680850806 0x24a02bc0f501f6 0x31c1c280770716) (w 0x92451084010562 0x15c16582230afa 0x15e142834d010a 0xc9400680c70041)) (q (w 0x56c02b80f501f6 0x7c388401d803a 0x7402bc08d0043 0x24e41a58090803b) (w 0x3401e8041039a 0xdac05b80c702b6 0x184167824d064a 0x7414285970682))) (q (q (w 0x1fc013879700ae 0x10c010401d803e 0x9e21d8774803f 0x7416c8797029a) (w 0x5541608150807b 0x634032800c8083 0x10408b81350126 0x100c25e80870462)) (q (w 0x5240bb800c8083 0x82c1d48139022e 0xfdc1d584db00fa 0x56c20180dd0082) (w 0x7416c8617003e 0x59c37d801b007a 0x840b5877f0042 0x1d3c00580328037))))))) (q (q (q (q (q (q (w 0x78c1a189ca803b 0x8610683d2803f 0x1ba01ec59d04a5 0x160c12040418166) (w 0x15e07a8b8e8087 0xfea030c1f500cd 0xbdc14640658476 0x1de18b82fc80df)) (q (w 0x9fa03fc52708ad 0x16ac07140878b32 0x2361c1822e8113 0x1cda018c4df0061) (w 0x65c39b409184da 0x2ce0ca87368127 0x1cda05bc53d0e6d 0x14cc39b40b98a82))) (q (q (w 0x30e29f87368183 0x1cda063c5390e6d 0x1cc39b407180e2 0x17e02f873680e7) (w 0x1cda065c19b0e6d 0xb5439b40dd85b6 0x3ee0e3873681c7 0x1cda08dc1c90e6d)) (q (w 0x74439b41318396 0x4de0e78736826b 0x1cda09cc1990e6d 0x1ac39b413d833e) (w 0x5060e6873680d7 0x1cda0a1c2df0e6d 0x7e439b414990fa 0x54e0fb873682a3)))) (q (q (q (w 0x1cda0adc1ff0e6d 0x7740ec416383f6 0x5b60ee82ec82cf 0x147a0bbc19d0a01) (w 0x16743cd417b826e 0x5ee2d0817a831b 0x1b220cac0f1081d 0x3a2078c31701e2)) (q (w 0x3a626c83cd0216 0x7f2020c0410219 0x4641a482c10126 0x374079409380d6) (w 0x32418c40f38b46 0x1ba064c15f062a 0x18b2037c3530ace 0xe5421b410b838a))) (q (q (w 0x20604081668233 0x10a400c800b0041 0xcd42c6817e8043 0x18c06982c9059e) (w 0xb2a031c5a1026e 0x13a20afc10902ce 0x76c0fe417f898e 0x2bc0ad419780a6)) (q (w 0x83a057c2c9059e 0xd2414582c901f6 0x6741db415b8b7e 0x66e00b87fc8333) (w 0x2d6a0cfc31115ed 0x686130898f0406 0x542057c0af03f9 0x25020dfc2cb030e))))) (q (q (q (q (w 0x1fa0e1c33f0aba 0x1fe49b87cf04ce 0x8ca040c0850101 0x21609c807b0122) (w 0x4e62a8813909fd 0x2d7a0e3c0b306c1 0x9720e4c59d098e 0x40607181410202)) (q (w 0x71e071832d038d 0x72e3a680050e9d 0x131c1a880ff01d9 0x73607183a681db) (w 0x3413a80cb0551 0x34c07e82b70752 0x13c14f41cf8162 0xad41718bc483a3))) (q (q (w 0xcec1b1825f046e 0x13641e6826f0ce2 0x25fc2698079028e 0x20c1d5414788e2) (w 0x20e04b809900fa 0x66204bc1cd0ead 0x73608080e30752 0x26020eccb790599)) (q (w 0x5043ee41db8ab2 0x108c1b3802b001a 0x4ac34c840b0302 0x4a40ac8643022e) (w 0x2a1c0238011005e 0x3fc460810d0392 0x1d5c0b5810706a2 0x131c21485b70e22)))) (q (q (q (w 0x3b444e875a8057 0xac39341178c3a 0x11042d28b91022e 0x195c00a402b8efe) (w 0x1084211846f002e 0x6a42b481bc802f 0x1304097812d0cda 0x45e2db84c71182)) (q (w 0x8d44d889a71359 0x1e3c13b801509be 0xbc06a86530c62 0x894086810707aa) (w 0xd8a094c71102d6 0x18b402982590406 0x60406c80d5008e 0x1ff4083804f021a))) (q (q (w 0x1494388816b044a 0x169415682e90252 0x10ec220802b0efe 0x14e30e80ec8057) (w 0x1da015c02b0ecd 0x19a094c19f141a 0xac3bf8775113a 0x212012c02b004a)) (q (w 0x943b3402b8aa2 0xc41c38a74804b 0x3440da408589be 0xcbc1b9802b0982) (w 0x2342015c5b70b36 0x2640aa83f907fe 0xcd412c8981150e 0x2660b9835f06ca)))))) (q (q (q (q (q (w 0x702068c31d03bd 0x25a095c9bd083a 0xe445204097804a 0xa8c155858f0752) (w 0x3407e8118825b 0x163c1448177079e 0xeaa097c0c30b1a 0x1f413e41558aa6)) (q (w 0xb9c0b783970942 0x101453c84370232 0x28419b85cb039e 0xcbc26081730132) (w 0x131c2db859b0242 0x10144d2407d80e2 0x3f406a804b086e 0x220c086802d0722))) (q (q (w 0x4bc15486fb0752 0xae263832f0056 0x1c440b581610e4e 0x166c3c4819d0882) (w 0xaf403f402d8f32 0x37c50083370406 0x1024095818480ff 0x28419b85cb1696)) (q (w 0x1c9c03e86fb00fe 0x58411380311362 0x137c220871102d6 0xb400285eb0f1e) (w 0x1104388402d8f32 0x1f61e681ac8063 0xc40b5826913c2 0x943bf802d08e2)))) (q (q (q (w 0x10ec0028775012e 0x6fc07d8324805b 0xa14061819d00da 0xb43ba407f81c6) (w 0xac3cc402d800a 0x166c0e68757028e 0x48c0ce816b1292 0x283c03e84d88057)) (q (w 0x5ac015872708e6 0x9401680310efe 0x1f606887268057 0x65a015c43b0055) (w 0x50c14081fd0236 0x43ba409780e6 0x1c440ae87748133 0x6742928757012e))) (q (q (w 0x167403f40978246 0xf8a03fc123012e 0x11fc18e88a306ce 0x2643cc807f0e4e) (w 0x14940128123033a 0x963b3802b005a 0x54a015c165029d 0x5d2016c2c7030e)) (q (w 0x1054147800d027a 0x1a1409c83ab041e 0x4c409a84e3018e 0x17f40a2407f840a) (w 0x9cc2c681a50bce 0xca42db85990a3e 0x163c0a285e6812f 0x235c19a80d3010e))))) (q (q (q (q (w 0xeac04b81af10a6 0xca426385b71046 0x1c402040978982 0x80c4294041808e) (w 0x36400881af0c5a 0x41c08681fd01aa 0x5ac02082190302 0x1d5c3bf80690ffa)) (q (w 0x31c2d282e90062 0x18a400b40418882 0x5ec2c681ea808f 0xe3c0638041026e) (w 0xca42f74041804a 0x130c037816f0b1e 0x1a1441183ab1152 0x1e6439085b70272))) (q (q (w 0x138c44e8a3100ce 0x1dfc5c88025018e 0xc7c3b840718082 0xef415f87748133) (w 0x1043bf80710132 0x1c601480268083 0x28c403f40418082 0x1fe063859909c6)) (q (w 0x14042a183670f59 0x266271819d09fe 0x40453780930019 0xa1407181370486) (w 0x10401280c70eae 0x17c035800c8127 0x80c047836280bf 0x5ac1f8869f021a)))) (q (q (q (w 0x6a41e4815480d7 0x118c232808f8606 0xe741f784d909ae 0x2862d2836706d2) (w 0x135c231846f011d 0x26a047c5a509b2 0x1ee0b9807b0122 0x1ec37d83f300d5)) (q (w 0x2844af808f07de 0x1bc02f81b50422 0xcbc26380b10982 0x1c440b0816b0e4e) (w 0x24c21485eb0f12 0x1041c780c70882 0x1e643bf802500fe 0x1ee060809880d7))) (q (q (w 0xc0c02f813b1399 0x1c9c1f783cd0162 0x5840b5826913c2 0x11043c487110a8a) (w 0x17ac03d80c7071e 0x11c42148041004a 0x1063bf806b0126 0x17e09b835114dd)) (q (w 0x1dfc020831f0ee9 0x1ae2020c76700e2 0x1ae104834f0a2a 0x201c4c080d70085) (w 0x5c40bf40438592 0x10a03dc7570e4e 0x2e4403d816d00d6 0x1d5c1a880ff098e)))))))) (q (q (q (q (q (q (q (w 0x1dfc2db80410b4a 0x1d5a021c0010eea 0x1ae2d2861d01da 0x1ac3c781b30ee9) (w 0x1c42021c0430082 0x29e40b881730cf6 0x166c263833501a6 0x1dd43938b2903ce)) (q (w 0x10c52280410f1e 0x10e3bf80010b6e 0x34c1c08a9f0c0d 0x2ca40f38323066a) (w 0x22743cc406b8b36 0x22a021c77f0086 0x6c40ab805b0102 0x16e1a880ff0392))) (q (q (w 0x12ec3cc835b132d 0x4a42af850e80f7 0x125407b85771686 0xa5c2e0829508f6) (w 0x1ec18b887700ee 0xd6a03dc52b137e 0x1d5c0358069062e 0x12ec020852b00f6)) (q (w 0xa43ba878f0086 0x163c04340438086 0x3fc1a889dd0fbe 0x16942db816d098e) (w 0x14c409f809680d7 0x1bec2638521071e 0x2564393878906b2 0x1c44035875702c2)))) (q (q (q (w 0x1043cc85b70882 0x1dfc178877f0086 0xc5c0b683de80d7 0x1e6422088df0b4a) (w 0x10c020806b022a 0x19c44e877e8087 0x10e02187750052 0xaec0c5833503b5)) (q (w 0xf6c520406b836e 0x1694029407b801a 0x1fe19583ec80a7 0x5a202dc05b0081) (w 0x154445840818086 0xf92043c32f0346 0xd4407f88c1022e 0x131c02d85a50b6e))) (q (q (w 0x1dfc2148711000e 0x16d202dc0410086 0x11cc455840b005e 0x1c9c4368883021a) (w 0x2664273805300b6 0x10a40408711000e 0x1d5c00d80410efe 0x5a438840538086)) (q (w 0x10c3ab805307b2 0x14e020877f0852 0x60431681a103d1 0xcbc035812d01aa) (w 0x14ac263859b0b6e 0x6dc14d8399036e 0xab454d859b0a56 0x5ac46589990b4a))))) (q (q (q (q (w 0x1dfc0b087270086 0x14c2208711098e 0x163c03d405b8082 0xc940d182d10546) (w 0x16c3c7806f036a 0x58439384c70162 0x11043888a9b000e 0x1042d28053055a)) (q (w 0x1dfc2cd84290086 0xc7c3bf40418876 0x1043ba80438052 0xdbc21140418ece) (w 0x1df4053877a80a7 0x283202dc52b0a5a 0x1ae2e885cf08f6 0x3c2037c3270c59))) (q (q (w 0x744441407b84b6 0x2060b582770376 0x3a2045c4390081 0x23e18e89e508f2) (w 0x89403483090101 0x594047406982d6 0x10940cd86228103 0x9dc01a80e50c7e)) (q (w 0x13140f94035838a 0x153c2a884c10756 0x6ac5ac8a0c811f 0x24e21f87968123) (w 0x1dfa04bc373133d 0x37403140998876 0x24e04987748137 0x24c3cb806710f1)))) (q (q (q (w 0x28622587968127 0x1062060c12509a5 0xbd43bf40d58d32 0x28405280930b8a) (w 0x28604486c88127 0xa6206bc20d0f25 0xb2a06fcaf70322 0x22c3c240e581f6)) (q (w 0xcfc5a540e98ede 0x6ec14f406580ca 0x743ad40ed84ee 0xc8410e82fc803b) (w 0xa542bb898681e3 0x84c52640fd8d92 0xbc08641158626 0x4340018117820e))) (q (q (w 0x101c4354003820e 0x22c3b84119867a 0x9541f4411b8f1a 0x3fc13986bf0b1a) (w 0x31c1c781370dae 0xfc3c787750eae 0x2643ba403f8bd6 0x22c3cd403f807e)) (q (w 0xfc091c7750243 0x28c023403f8126 0x44321827b0d32 0x5ac083810d005e) (w 0xfc0108798808f 0x1d410340218126 0x134c0298ab2807f 0x16c42f884d70762)))))) (q (q (q (q (q (w 0x7943528b4b0af6 0x9ec34c80a3161e 0x41c086802f081e 0x1a4c10089990192) (w 0x840b5811d0d76 0x24c045879b0132 0x35c00c87748043 0x65200cc0930042)) (q (w 0x86255816b00a2 0x3b200cc0190f31 0x290c08a835f0612 0x26c40424051867a) (w 0x12c13d801509be 0x195432f800301ce 0x19ac31c862f0d36 0x41c08681170cde))) (q (q (w 0x5ac04982ef009e 0x1a421480650007 0x11c3b340158032 0x1a42148439002a) (w 0x89c00b40158032 0xc13d80a30d32 0x4401780470c86 0x10e43b68107021a)) (q (w 0x10a40458069002a 0x460b580930032 0x560b5822500a1 0xa00bc3e10125) (w 0x24c00a8065029a 0xbe023875e8007 0x12ac08880450181 0x324001802f00ce)))) (q (q (q (w 0x6400a816b002e 0x10417240038022 0x440018017002b 0x14ac06a40038126) (w 0x23c2f140118126 0xb343c486fb0c36 0x7941838363066a 0x41c08680d301fa)) (q (w 0x5ac26685a503e2 0x6240c180930a56 0x443ab87270b46 0x17ac2d2816d0192) (w 0x64141816b04c6 0x1dd2008c0930006 0x4600180110042 0x119408d8097108d))) (q (q (w 0x1304587842308de 0x1bf413d80a3038a 0x41c0f881170c86 0x32439684390eda) (w 0x2664214808b00d2 0x5200bc09302d6 0x44049801707c2 0xe04c80190006)) (q (w 0x24c001814d0ee9 0x16404140038f32 0xa008c975001a 0x22c3904015842e) (w 0x22c4d940178e5a 0xc44e87750126 0x1043b64019802a 0xbe0cf89c88043))))) (q (q (q (q (w 0xabc10f82390152 0x6418b816b1476 0xba00ac003002a 0x87c0348239042e) (w 0xc5c0b58a3b055e 0x135a00ac0150006 0xe2200cc4a90266 0x10340a5842f01b6)) (q (w 0x1af424083a3095e 0xbbc07886710d3a 0x2cf41dd80890052 0x3240498317105a) (w 0x110c010402f8efe 0x1dfc022c0930052 0xc00a802f008f 0x12bc01c86c6805f))) (q (q (w 0xa64506818f0c8a 0x2340e182ef01e2 0xc5c4168b3d0776 0xc00a802f008e) (w 0x13bc04480de805f 0x3c403b88250532 0x1d9a01cc317052e 0x11e00180390886)) (q (w 0x11c3b784390ec1 0xbc00180150072 0x5401380e88073 0x5601780390126) (w 0xa6404481890251 0xc5c43b847b01e2 0x85c21c876e805f 0xe401787608073)))) (q (q (q (w 0x9c0018015042e 0x3c418b80a0805f 0x54001802f1726 0xe60498123005f) (w 0x1ea017c02f008a 0x1dfc1e3816b04c2 0xe400a80030b8a 0x49c0084003805e)) (q (w 0xe00187108023 0x563bf8775087a 0xcd406e8137166d 0xc1e880ad0e9e) (w 0x11143bf402f8ee6 0x1dfc01487670006 0x2ba00ac093002a 0x1124001403981de))) (q (q (w 0x24c0208410808b 0x24c020879a808f 0x8fc116404b87a2 0xbbc0b1811904b2) (w 0x1d7c3fe80350302 0x45441780cf035e 0x12c3cc82e5067a 0xc0818073018e)) (q (w 0x1140208505002a 0xa01ac09304ee 0xd601a804b8882 0xc04d85d90e99) (w 0x542558045006a 0x4dc2d08038802b 0x1043ae803981ba 0x1cc0498045006a))))))) (q (q (q (q (q (q (w 0x1e62027c0c70006 0x1e64017804f002a 0xca00ac04f0a0a 0x1cc06380150072) (w 0x110402280350006 0x2c3cc40158006 0x19c023877e805f 0x114012876d058a)) (q (w 0x1d9a012c093002a 0xc7c3b240338052 0x119c1708528806b 0xd418b882d08ea) (w 0x16ac02280150956 0xafc0018b81004a 0xe02587750126 0x562ec88730e99))) (q (q (w 0xc5c00a86370ed9 0x96295878e802b 0x1d9a01ac04b0ee9 0x24c01a8005008a) (w 0x1e640a680348073 0x10400a40478126 0x560238093008a 0x1dfc20982b30589)) (q (w 0xc0258047002a 0x5604980450082 0x12c0228331008d 0x23644ce8090809f) (w 0xe044258579062e 0x168414985590a32 0x12ac1238aa309c6 0x14943b687650b56)))) (q (q (q (w 0x11c00a80390a56 0x24c02280410006 0x56023889d009e 0x543bf80330069) (w 0x1dc200ac093008a 0x11400a87630086 0xc02580390a5a 0x155c0df40038126)) (q (w 0xa140ce83770186 0x56001806d01c6 0x1e5c21c83e10f31 0x10e43ba4033888e) (w 0x1ee40b5809e806b 0x10e02a80350073 0x52022c3b301ed 0x38c0cc839b0282))) (q (q (w 0x10e0218756802b 0x5440fe818705b9 0x11e001814101c6 0xf9a00ac0030029) (w 0x8a2025caa30daa 0x13e001828503a6 0xabc12c82791261 0x340d382a9060e)) (q (w 0x1e6c0da803d009e 0x1e3c02588e500ea 0x254142807f014e 0xc019801b03aa) (w 0xcc2e284cd0c3a 0x1540218015006a 0x2043934015813e 0x5404f8033006b))))) (q (q (q (q (w 0xe7c0064015888e 0xa141a887e101ea 0x1dd2019c00305b2 0x1e6a01ec7110882) (w 0x10401e875701c2 0x158201ec797002a 0xbcc0eb81b703c6 0x21441af898f0342)) (q (w 0x10e36c816b067a 0x992025c0150ecd 0x276c4ec86270cee 0x11c4237896b1296) (w 0x6b2027c003042a 0x14626984d9095a 0x5844b880d9009e 0x2144083835f12ba))) (q (q (w 0x1e6c027c16b067a 0x16600a804b0082 0x266403780430f35 0x5402080591196) (w 0xf601e875702d6 0x134c26c84a70089 0xf43cb404383c6 0x11603382fa807b)) (q (w 0x1dd202cc0150ece 0x1d9c032c43f0f86 0x1d9c02c8471002a 0xa8a01ec03d002a) (w 0xc15340598006 0x1be00182d080d3 0xaa2039c0030549 0xc04a40778006)))) (q (q (q (w 0x1fe00180ba80f7 0xa12040c0030199 0xc0c940838006 0x2260018360810b) (w 0xdc2046c00306d9 0xc192408f8006 0x24e00183448123 0xdf204ac00306f5)) (q (w 0xc1bf40978006 0x27e00180b08133 0x1a050c0030571 0xc1c940078006) (w 0x8e00180228147 0xf02054c0030769 0xc1e240ad8006 0x2c60018ae6815f))) (q (q (w 0xa4205dc0030795 0xc1cd40c18006 0x29e00180a68187 0xb5a063c0030225) (w 0xc16c40c98006 0x2fe00180be819b 0x522062c0030189 0xc0ce40cf8006)) (q (w 0x32e00180ca81ab 0x38a00dc0030035 0xc05940d98006 0x2d600180b48167) (w 0x71a036c00300d9 0xc08040db8006 0x16e001805a81bb 0x1dfa001c003010d)))))) (q (q (q (q (q (w 0xc6c1d2403d807a 0x2743d48941061a 0x2fc3e3868c810f 0x1e5a04ec5830b02) (w 0x12c01e82f700e2 0x860108768807b 0x1c63bb80410ef1 0x37e38980410e2d)) (q (w 0x19c3ba80f30e21 0x1e6404c80fb0096 0x38e01e806d0106 0x20c08380d303b1) (w 0x6c06c806d060e 0x38c01e85a3007a 0x38e02580670eea 0x35405680b50019))) (q (q (w 0x1c4405ac03d01b2 0x3a601e80dd01cf 0x18402380b501bd 0xa4002877f0a4a) (w 0x1b406a80150b4a 0x39a05ac775007a 0x2d43cb80b7008e 0x1b406a804b01d2)) (q (w 0x1f2023c03d0036 0xcd416480fb0122 0xc1c08380d306be 0xf400d80d900da) (w 0x11e071804b008e 0xe00184a30209 0x18b4237840b00a5 0x2c2036c6930216)))) (q (q (q (w 0x19ac03686550092 0x11c2738261131e 0x1b45bf407d8096 0x7b40f480490432) (w 0x81c0d7807d06ca 0x20c27383350672 0x6c025899904c6 0x126023852b007a)) (q (w 0x263c03e81b900d9 0x1b6025804709ce 0xc2c4ce80030e4d 0xd7c12c893100da) (w 0x266413180491696 0x14ac01e80ff0036 0x1dfc3cc8031008e 0x1e5c01e80a70f1e))) (q (q (w 0x10ec3cb84290246 0x11c402188688007 0x2fc04640438b56 0x10c38587230192) (w 0x139c035831d01fe 0x1b540ea85ab0b46 0xf400d804b04c6 0x11ec0294049808e)) (q (w 0x14e316810b0816 0x139c3be805b1592 0x1b6023803d014e 0x1b403c89d913c1) (w 0x1a3c0248999010a 0x98c335866f0caa 0x6c27381d50daa 0x126023803d0096))))) (q (q (q (q (w 0x126024843d0e21 0x21a029c4e700a5 0x14c56481ef06aa 0x1954042868f0cde) (w 0x139c03589990cd6 0x98c36a81d50b56 0xf400d804b0092 0x11c0538025008e)) (q (w 0x1e5c0018121007a 0x6cc3cf4003887e 0x11c01e80a70f2a 0x1dd2012c0150042) (w 0xac18040038006 0x1c4a024c4ab0222 0xf4053870f0366 0x7843944053808e))) (q (q (w 0x274046406b817e 0xb7416481670212 0x1cc04b810f00ea 0xa4075817900d6) (w 0x29c04180610efe 0x4033801b008e 0x1b601e80c9015a 0x14c03680950049)) (q (w 0x14e001803d0096 0x140ea804300b5 0x11c01e801b09ce 0x10e001804b00ce) (w 0x14c02180bd0f01 0x1e5a021c0030096 0xc02580430052 0x14e02087968087)))) (q (q (q (w 0xc00a8043004a 0x6c03088ee802b 0xc025803d002a 0x24c054815e804b) (w 0x1e6c01983510012 0x3340258001004a 0x20c00180150b2e 0x6023803d014e)) (q (w 0x32001c9930ee9 0x1a2004c0c10046 0x23200ac0810196 0x54481800d00fe) (w 0x22012c0d901ba 0xb2407d81410132 0x36404180db00ea 0x168c04180248013))) (q (q (w 0x1c0278756804b 0xc018877f0002 0x3403780748067 0x20c07f809f059a) (w 0xf606e80d90b46 0x1d406d82a100a1 0x36407f803d059a 0x20c20d8031000e)) (q (w 0xcc00d80030b46 0x23c00640038002 0xc3bf40318176 0xce07080038eea) (w 0x19c15f87d10e25 0x1ac40be40438006 0x8ac1498b7f05d6 0x1ea44f883390ab6))))))))) (q (q (q (q (q (w 0x16ac255852709be 0x1d5a023c0010f12 0x1c44255878f0136 0xc0218797008e) (w 0x9ac35640438066 0x2462015c02b0092 0xc12023c0d90282 0x135c02380310056)) (q (w 0x1d400c82270762 0x47c06d852702d6 0x12ac214802f0f32 0x35a00cc00101b2) (w 0x7406c801900c6 0x2aa00cc4ab0852 0x288400184290012 0x2ac06c8083002a))) (q (q (w 0x1e743ac80030852 0xc02180330032 0x13423386ac8013 0xa4c0f18ab509ae) (w 0x16ac00184ab02d6 0x111c004c0090086 0x1d9c05e86628033 0x2600180090032)) (q (w 0x1e64001800b0f2d 0x2e00180670ece 0x23b420d87ef0e09 0x91c0ea801e8033) (w 0x7625585ab0526 0xc00e801b0031 0xa00cc00b0012 0x640b5801d803a)))) (q (q (q (w 0x72a00cc00b0012 0x7400d87530a5a 0x4001842911da 0x43c02b805c803b) (w 0x3240b880ef018e 0x1ac4f287590e52 0x743b48713075e 0x1da200fc0030956)) (q (w 0x6400e801f017a 0x2600480030016 0x22005c0010f11 0x198c0044019888e) (w 0x5ac0308012803b 0x2400e85a50006 0xafc3cb40038032 0xe001877e8013))) (q (q (w 0x90c057813715a5 0x8c006841701f2 0x168c06c80dd01b6 0x262009c0010106) (w 0x36c009803f01f6 0x9c00140138106 0x1d9c22180028033 0x6400187970052)) (q (w 0x22c38b400385ee 0x48a00cc0030e12 0x7e3cb801d8006 0x82011c0030f35) (w 0x2c293800500aa 0x1d5a013c003003e 0x1401080270072 0xc00f800b0a4e))))) (q (q (q (q (w 0x3ac0ad400b8f2e 0x31400a80970ef2 0xc06c8083004a 0x7c2208070803f) (w 0x238200cc0030032 0x36061800d0142 0x314075818d0119 0x36404180150e22)) (q (w 0xdc002401f8006 0x6400f80210082 0xc000800b0a0a 0x20c1a780e48033) (w 0x3200fc59d01b2 0x2224167400d8b3a 0x7c051800d0282 0x139400a80230b3a))) (q (q (w 0x6c06c80830a0a 0x6600080190016 0x1e84068803d002d 0xdc00287790026) (w 0x141400c80210082 0x1600080030016 0xd24059802d0111 0x50416782cb0076)) (q (w 0x20c00a80a3001a 0x2e00f859d01b2 0x102002c0050f2d 0x102006c02300aa) (w 0x8c00e87570072 0x102006c797001a 0xc27287950016 0xec061400b8002)))) (q (q (q (w 0x2cc02c8069005a 0x29bc01180410692 0x140058137176e 0xc00680d90106) (w 0x1e7c02f87908017 0x3404180d90016 0x111c002c003000a 0x14022800b8ece)) (q (w 0x342388064801b 0x1dfa005c0050016 0x33c05c80230c26 0x1d9a002c0050016) (w 0x8f441c400b80aa 0x1a006c9c900ee 0x4e000800505f2 0x1d5a00ac3590009))) (q (q (w 0x4e005877f0026 0xd94183830d0019 0x5cc00882591696 0x1ec472800f0df6) (w 0x5ac0ea8035002a 0x8c003891d0012 0x16940098083055a 0x400180050016)) (q (w 0x1d9c22180a50efe 0x14c01140018836 0x2f70002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h120 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752133 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1041,Z2052,Z3257⟩,⟨(R u79 Z331 79),(R u57 Z1254 57),Z2351,Z3602⟩,⟨Z558,(R u85 Z1490 85),(R Z2591 u122 122),Z3922⟩,⟨Z883,Z1765,(R u121 Z2937 121),Z4138⟩⟩,⟨⟨(R u65 Z67 65),(R Z1102 u150 150),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u1 Z420 1),Z1328,Z2375,Z3663⟩,⟨Z671,Z1518,Z2645,Z3951⟩,⟨Z926,(R u37 Z1875 37),(R u121 Z3040 121),Z4167⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R u108 (R u100 Z2258 100) 108),Z3425⟩,⟨Z498,Z1373,(R u79 Z2421 79),Z3756⟩,⟨Z723,Z1566,(R u100 Z2693 100),Z4041⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),(R u121 Z3150 121),(R Z959 u17 17)⟩⟩,⟨⟨Z178,(R u32 Z1193 32),Z2325,Z3503⟩,⟨Z532,Z1435,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3868⟩,⟨Z790,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2829 u53 53) u56 56),Z4115⟩,⟨Z992,(R u101 Z1987 101),(R Z3205 u122 122),Z992⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1060 85),(R u57 Z2070 57),Z3261⟩,⟨(R u79 Z346 79),(R u121 Z1271 121),Z2359,Z3613⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u32 Z1501 32),Z2606,Z3930⟩,⟨Z898,(R (R Z1788 u33 33) u36 36),(R u121 Z2941 121),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1107 85),Z2170,Z3322⟩,⟨(R u65 Z437 65),(R Z1339 u122 122),Z2387,Z3670⟩,⟨Z698,Z1536,Z2651,Z3958⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),Z3105,(R Z930 u81 81)⟩⟩,⟨⟨Z149,(R u85 Z1158 85),(R u108 (R u100 Z2264 100) 108),Z3441⟩,⟨Z503,Z1388,(R u79 Z2428 79),Z3774⟩,⟨(R u79 Z765 79),Z1592,(R (R Z2774 u53 53) u56 56),Z4048⟩,⟨Z968,Z1958,Z3168,Z968⟩⟩,⟨⟨(R u100 Z182 100),(R Z1205 u56 56),Z2333,Z3519⟩,⟨(R u79 Z539 79),(R Z1443 u96 96),Z2547,Z3895⟩,⟨Z795,Z1729,Z2852,Z4121⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1998 101),(R Z3210 u122 122),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u121 Z2096 121),Z3293⟩,⟨Z400,Z1288,Z2367,Z3637⟩,⟨(R (R Z640 u5 5) u15 15),Z1507,(R (R Z2618 u59 59) u179 179),(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z906 u17 17),(R u100 Z1800 100),(R (R u121 Z2945 121) u122 122),Z4151⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨Z455,Z1355,Z2399,Z3694⟩,⟨Z702,Z1546,(R u100 Z2676 100),Z4018⟩,⟨Z941,(R u37 Z1907 37),(R u57 Z3117 57),Z941⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1168 85),Z2276,Z3473⟩,⟨Z509,Z1392,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),Z2797,Z4056⟩,⟨Z972,(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z972⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1233 u96 96) u120 120),Z2341,Z3525⟩,⟨Z546,(R u21 Z1452 21),(R (R Z2562 u58 58) u178 178),Z3902⟩,⟨(R u79 Z804 79),(R u100 Z1749 100),(R u57 Z2924 57),Z4125⟩,⟨Z1017,Z2020,Z3227,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1081 21),(R Z2112 u97 97),(R (R Z3314 u96 96) u120 120)⟩,⟨Z404,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2371,Z3645⟩,⟨(R u79 Z647 79),(R u32 Z1514 32),Z2641,Z3943⟩,⟨Z922,(R u108 (R u100 Z1853 100) 108),(R u121 Z3036 121),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u108 (R u100 Z2251 100) 108),Z3357⟩,⟨Z492,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3746⟩,⟨Z719,(R u32 Z1557 32),(R u100 Z2683 100),Z4032⟩,⟨Z946,(R u37 Z1911 37),(R u121 Z3137 121),Z946⟩⟩,⟨⟨(R u100 Z174 100),Z1182,(R u37 Z2290 37),Z3496⟩,⟨Z520,Z1424,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u79 Z776 79),(R u32 Z1614 32),Z2806,Z4062⟩,⟨(R Z985 u81 81),(R u37 Z1973 37),Z3188,(R Z985 u81 81)⟩⟩,⟨⟨Z286,(R u57 Z1242 57),Z2345,Z3553⟩,⟨Z554,(R Z1470 u157 157),Z2574,Z3910⟩,⟨(R u79 Z810 79),(R u100 Z1753 100),(R u57 Z2928 57),Z4132⟩,⟨Z1037,(R u100 Z2044 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u100 Z2055 100),Z3258⟩,⟨Z333,(R Z1256 u17 17),Z2353,Z3603⟩,⟨Z565,(R u85 Z1493 85),(R Z2593 u122 122),Z3923⟩,⟨Z894,Z1782,(R u121 Z2938 121),Z4139⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u1 Z421 1),(R Z1336 u122 122),Z2382,Z3665⟩,⟨Z681,Z1525,Z2646,Z3952⟩,⟨Z927,(R u37 Z1879 37),(R u121 Z3041 121),Z927⟩⟩,⟨⟨(R u65 Z128 65),(R Z1154 u151 151),(R u108 (R u100 Z2260 100) 108),Z3427⟩,⟨Z499,Z1375,(R u79 Z2424 79),Z3765⟩,⟨(R u79 Z757 79),Z1571,Z2753,Z4043⟩,⟨(R Z960 u17 17),(R u101 Z1939 101),(R Z3155 u117 117),(R Z960 u17 17)⟩⟩,⟨⟨Z179,Z1194,Z2329,Z3505⟩,⟨(R Z533 u15 15),Z1440,(R u121 Z2516 121),Z3870⟩,⟨(R u32 Z791 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2830 u53 53) u56 56),Z4116⟩,⟨Z995,(R u101 Z1995 101),(R Z3206 u122 122),Z995⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R u57 Z2074 57),Z3262⟩,⟨(R Z349 u69 69),(R u121 Z1274 121),Z2361,Z3632⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1503 32),Z2613,Z3931⟩,⟨Z899,(R u100 Z1796 100),(R u121 Z2942 121),Z4146⟩⟩,⟨⟨Z87,(R u85 Z1108 85),Z2183,Z3323⟩,⟨(R u65 Z441 65),(R Z1340 u122 122),Z2388,Z3689⟩,⟨Z699,Z1543,Z2656,Z3959⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3106 57),(R Z932 u81 81)⟩⟩,⟨⟨Z152,(R u85 Z1159 85),(R u108 (R u100 Z2266 100) 108),Z3445⟩,⟨Z504,Z1389,Z2429,Z3810⟩,⟨(R u79 Z766 79),(R u79 Z1595 79),(R (R Z2776 u53 53) u56 56),Z4049⟩,⟨Z969,(R u37 Z1959 37),Z3178,Z969⟩⟩,⟨⟨(R u100 Z183 100),Z1214,Z2335,Z3521⟩,⟨Z541,(R Z1445 u96 96),Z2551,Z3896⟩,⟨(R u32 Z796 32),Z1732,(R (R Z2855 u117 117) u120 120),Z4122⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),Z3211,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u121 Z2100 121),Z3296⟩,⟨Z401,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2368,Z3639⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1511 32),(R (R Z2619 u59 59) u179 179),Z3937⟩,⟨(R Z908 u17 17),(R u100 Z1801 100),(R u121 Z3026 121),Z4152⟩⟩,⟨⟨(R u1 Z92 1),Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨Z486,Z1358,(R Z2406 u15 15),Z3742⟩,⟨Z705,(R Z1550 u96 96),Z2677,Z4023⟩,⟨Z943,(R u37 Z1908 37),(R u57 Z3118 57),Z943⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1170 85),(R u37 Z2278 37),Z3488⟩,⟨Z512,Z1393,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),Z2799,Z4057⟩,⟨Z979,(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z979⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1234 u96 96) u120 120),Z2342,Z3545⟩,⟨Z548,(R u21 Z1456 21),(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨(R u79 Z805 79),(R u100 Z1750 100),(R u57 Z2925 57),Z4126⟩,⟨Z1023,Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1082 21),Z2117,(R (R Z3315 u96 96) u120 120)⟩,⟨Z405,Z1322,Z2372,Z3649⟩,⟨(R u79 Z648 79),(R u32 Z1515 32),Z2642,Z3944⟩,⟨Z923,(R u108 (R u100 Z1858 100) 108),(R u121 Z3037 121),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),(R u108 (R u100 Z2254 100) 108),Z3359⟩,⟨Z495,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3747⟩,⟨Z720,(R u32 Z1558 32),(R u100 Z2687 100),Z4033⟩,⟨Z954,(R u37 Z1913 37),(R u121 Z3138 121),Z954⟩⟩,⟨⟨Z175,(R u32 Z1187 32),(R u101 Z2317 101),Z3498⟩,⟨Z521,Z1428,Z2485,Z3825⟩,⟨Z777,(R u32 Z1620 32),Z2823,Z4063⟩,⟨(R Z988 u81 81),(R u37 Z1974 37),Z3198,(R Z988 u81 81)⟩⟩,⟨⟨Z287,(R u57 Z1245 57),Z2346,Z3557⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),Z2586,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u79 Z812 79),(R u100 Z1754 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨Z1038,Z2046,Z3239,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1046 21),Z2064,Z3259⟩,⟨(R u79 Z334 79),(R u121 Z1265 121),Z2354,Z3608⟩,⟨Z570,Z1496,Z2594,Z3924⟩,⟨Z896,Z1785,(R u121 Z2939 121),Z4140⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3320⟩,⟨(R (R Z429 u10 10) u137 137),(R Z1337 u122 122),Z2383,Z3666⟩,⟨(R (R Z692 u10 10) u142 142),Z1532,Z2647,Z3953⟩,⟨Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,Z928⟩⟩,⟨⟨Z139,(R u85 Z1156 85),(R u108 Z2262 108),Z3428⟩,⟨Z501,Z1381,(R u79 Z2426 79),Z3769⟩,⟨(R u79 Z761 79),(R Z1579 u15 15),Z2770,(R (R Z4046 u56 56) u120 120)⟩,⟨(R Z962 u17 17),(R u101 Z1941 101),Z3158,(R Z962 u17 17)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1196 32),Z2330,Z3506⟩,⟨(R Z534 u15 15),(R Z1441 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3871⟩,⟨(R u32 Z793 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2849,Z4117⟩,⟨Z1001,(R u101 Z1996 101),(R Z3207 u122 122),Z1001⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1066 85),(R u57 Z2076 57),Z3263⟩,⟨Z370,(R u121 Z1277 121),Z2362,Z3633⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u32 Z1504 32),(R (R Z2615 u59 59) u179 179),Z3932⟩,⟨Z901,(R u100 Z1797 100),(R u121 Z2943 121),Z4147⟩⟩,⟨⟨Z88,(R u85 Z1109 85),Z2188,Z3325⟩,⟨(R u65 Z447 65),Z1341,Z2390,Z3690⟩,⟨Z700,Z1544,Z2662,Z3960⟩,⟨(R Z934 u81 81),Z1905,(R u57 Z3111 57),(R Z934 u81 81)⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R u108 (R u100 Z2267 100) 108),Z3447⟩,⟨Z505,Z1390,Z2435,Z3811⟩,⟨(R u79 Z768 79),(R u79 Z1596 79),(R (R Z2777 u53 53) u56 56),Z4054⟩,⟨Z970,(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z970⟩⟩,⟨⟨Z184,Z1220,Z2336,Z3522⟩,⟨(R u79 Z543 79),(R Z1446 u96 96),Z2557,Z3900⟩,⟨(R u32 Z797 32),(R (R Z1734 u33 33) u36 36),(R (R Z2856 u117 117) u120 120),Z4123⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,Z3225,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1078 21),(R u121 Z2102 121),Z3302⟩,⟨Z402,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2369,Z3641⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1512 32),Z2630,Z3938⟩,⟨Z920,(R u108 (R u100 Z1846 100) 108),(R u121 Z3027 121),Z4153⟩⟩,⟨⟨(R u1 Z102 1),Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨Z488,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3743⟩,⟨Z706,Z1553,(R u100 Z2681 100),Z4025⟩,⟨Z944,(R u37 Z1909 37),(R Z3129 u53 53),Z944⟩⟩,⟨⟨Z172,(R u85 Z1171 85),(R u37 Z2284 37),Z3491⟩,⟨Z515,Z1422,(R (R Z2459 u64 64) u176 176),Z3820⟩,⟨(R u79 Z774 79),(R u32 Z1608 32),(R (R Z2802 u117 117) u120 120),Z4058⟩,⟨Z980,(R u37 Z1971 37),Z3186,Z980⟩⟩,⟨⟨(R Z270 u5 5),Z1235,Z2343,Z3547⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨(R u79 Z807 79),(R u100 Z1751 100),(R u57 Z2926 57),(R (R Z4129 u56 56) u120 120)⟩,⟨Z1024,(R (R Z2034 u36 36) u56 56),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1024⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1083 21),Z2122,(R (R Z3316 u96 96) u120 120)⟩,⟨Z406,Z1325,Z2373,Z3651⟩,⟨(R u79 Z660 79),(R u32 Z1516 32),Z2643,Z3945⟩,⟨Z924,(R u100 Z1867 100),(R u121 Z3038 121),Z4165⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),(R u108 Z2256 108),Z3375⟩,⟨Z496,Z1369,(R u79 Z2417 79),Z3749⟩,⟨Z721,(R u32 Z1560 32),Z2688,Z4034⟩,⟨Z956,(R u101 Z1934 101),(R u121 Z3143 121),Z956⟩⟩,⟨⟨(R u100 Z176 100),Z1188,(R u101 Z2320 101),Z3500⟩,⟨Z522,Z1429,Z2488,Z3854⟩,⟨Z788,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2824,Z4064⟩,⟨Z989,(R Z1983 u167 167),Z3199,Z989⟩⟩,⟨⟨Z288,(R u57 Z1248 57),Z2347,Z3560⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R Z2588 u122 122),Z3917⟩,⟨Z814,Z1755,(R u121 Z2935 121),Z4134⟩,⟨Z1039,(R u100 Z2048 100),Z3246,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2067 57),Z3260⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),Z2358,Z3610⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1500,Z2600,Z3929⟩,⟨Z897,(R (R Z1787 u33 33) u36 36),(R u121 Z2940 121),Z4141⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),(R Z2168 u122 122),Z3321⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),Z2385,Z3668⟩,⟨(R (R Z693 u10 10) u142 142),Z1533,Z2649,(R (R Z3957 u56 56) u120 120)⟩,⟨Z929,(R u101 Z1891 101),(R Z3100 u122 122),Z929⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R u108 (R u100 Z2263 100) 108),Z3430⟩,⟨Z502,Z1384,(R u79 Z2427 79),Z3773⟩,⟨(R u79 Z763 79),(R u79 Z1591 79),Z2771,Z4047⟩,⟨Z967,Z1957,Z3166,Z967⟩⟩,⟨⟨Z181,(R u32 Z1199 32),Z2332,Z3517⟩,⟨(R Z538 u15 15),(R Z1442 u96 96),Z2541,Z3872⟩,⟨(R u32 Z794 32),Z1712,Z2850,(R (R Z4120 u56 56) u120 120)⟩,⟨Z1008,(R u101 Z1997 101),(R Z3209 u122 122),Z1008⟩⟩⟩,⟨⟨⟨Z35,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2080 57),Z3291⟩,⟨Z372,(R u121 Z1280 121),Z2365,Z3635⟩,⟨Z612,Z1506,(R (R Z2616 u59 59) u179 179),Z3933⟩,⟨Z903,(R u100 Z1799 100),(R u121 Z2944 121),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u65 Z450 65),Z1352,Z2394,Z3691⟩,⟨Z701,Z1545,Z2675,Z4017⟩,⟨Z936,(R u37 Z1906 37),(R u57 Z3112 57),Z936⟩⟩,⟨⟨Z158,(R u85 Z1167 85),(R u108 (R u100 Z2269 100) 108),Z3449⟩,⟨Z507,Z1391,Z2439,Z3813⟩,⟨(R u79 Z771 79),Z1597,Z2796,Z4055⟩,⟨Z971,(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z971⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1230 u96 96) u120 120),Z2340,Z3524⟩,⟨(R u79 Z544 79),(R u21 Z1449 21),Z2560,Z3901⟩,⟨(R Z799 u15 15),(R (R Z1735 u33 33) u36 36),(R u57 Z2923 57),Z4124⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,Z3226,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1080 21),(R u121 Z2106 121),(R (R Z3312 u96 96) u120 120)⟩,⟨Z403,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2370,Z3644⟩,⟨(R u79 Z645 79),(R u32 Z1513 32),Z2639,Z3939⟩,⟨Z921,(R u108 (R u100 Z1849 100) 108),(R u121 Z3029 121),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2222,Z3352⟩,⟨Z491,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2411,Z3745⟩,⟨Z718,(R u32 Z1554 32),Z2682,(R (R Z4030 u56 56) u120 120)⟩,⟨Z945,(R u37 Z1910 37),(R u121 Z3132 121),Z945⟩⟩,⟨⟨Z173,Z1180,(R u37 Z2287 37),Z3495⟩,⟨Z516,Z1423,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u79 Z775 79),(R u32 Z1609 32),(R (R Z2803 u117 117) u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨Z982,(R u37 Z1972 37),Z3187,Z982⟩⟩,⟨⟨Z284,(R u57 Z1239 57),Z2344,Z3550⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),(R (R Z2567 u58 58) u178 178),Z3909⟩,⟨(R u79 Z808 79),(R u100 Z1752 100),(R u57 Z2927 57),Z4130⟩,⟨Z1036,(R u100 Z2042 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u1 Z417 1),Z1326,Z2374,Z3661⟩,⟨(R Z669 u69 69),Z1517,Z2644,Z3950⟩,⟨Z925,(R u37 Z1873 37),(R u121 Z3039 121),Z4166⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R u108 (R u100 Z2257 100) 108),Z3424⟩,⟨Z497,Z1372,(R u79 Z2418 79),Z3752⟩,⟨Z722,(R u32 Z1562 32),(R u100 Z2689 100),Z4039⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),(R u121 Z3144 121),(R Z957 u17 17)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1190 32),(R u101 Z2322 101),Z3501⟩,⟨Z528,Z1434,(R u57 Z2490 57),Z3866⟩,⟨(R u32 Z789 32),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2825,Z4114⟩,⟨Z990,(R u101 Z1986 101),Z3204,Z990⟩⟩,⟨⟨Z291,(R u57 Z1251 57),Z2348,Z3598⟩,⟨(R u79 Z557 79),(R u85 Z1488 85),(R Z2589 u122 122),Z3918⟩,⟨(R Z829 u96 96),Z1758,(R u121 Z2936 121),(R (R Z4137 u56 56) u120 120)⟩,⟨Z1040,(R u100 Z2050 100),Z3252,Z1040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
