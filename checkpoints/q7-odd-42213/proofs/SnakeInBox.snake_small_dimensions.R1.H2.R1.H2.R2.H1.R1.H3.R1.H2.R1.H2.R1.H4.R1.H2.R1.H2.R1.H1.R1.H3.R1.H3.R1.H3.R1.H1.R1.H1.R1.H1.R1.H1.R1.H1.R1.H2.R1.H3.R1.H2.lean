import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (lf 4094009357) (lf 7315497029) (lf 2040049)) (node (node (lf 13490069641) (lf 1490998) (lf 13490069641) (lf 13490069641)) (lf 12550840499) (lf 132506252353681) (lf 679987)) (node (node (lf 12147925125) (lf 139653010145376) (lf 12147925125) (lf 12147925125)) (lf 106115557187765) (lf 136903762026697) (lf 9445872513899808129212)) (node (lf 35736342700049) (lf 5167980613) (lf 12913153249393756520526) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 7449747535) (lf 139104127393965)) (node (node (lf 26940249612297) (lf 123157382692916) (lf 26940249612297) (lf 26940249612297)) (lf 846776247694688404) (lf 14698569875) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 8255152219) (lf 140204578693311)) (node (lf 123708011454617) (lf 56630151028807) (lf 53332689952801) (lf 3293473))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 14966972559) (lf 132507192058031)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 9003002018649834291348) (lf 9372063017957162926262)) (node (lf 17593863946248) (lf 140200686117039) (lf 68725987057749) (lf 141304358772929)) (node (lf 1324087980348203014) (lf 127008023044231) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 40133315338245) (lf 138548129792016) (lf 40133315338245) (lf 40133315338245)) (lf 16174686381) (lf 101553310987325458780586000) (lf 62129789829168)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 16845873339) (lf 9076770979996205891734) (lf 17114816699)) (node (lf 12550627475) (lf 35738154827808) (lf 15101305045) (lf 3195139)) (node (lf 385069) (lf 114912455614601) (lf 61029808365639) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 14027432133) (lf 1941613)) (node (node (lf 9731940485) (lf 1753174) (lf 9731940485) (lf 9731940485)) (lf 12550824083) (lf 5839167571) (lf 2007267)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 123709622395033) (lf 69827243663455)) (node (lf 1297071879269580816) (lf 4899512325) (lf 140202833862875) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 7449862223) (lf 69826572574823)) (node (node (lf 2951695242168969052172) (lf 139650057355316) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 9002857884217955877012) (lf 51132995510293) (lf 16980549845)) (node (lf 118209782145171) (lf 35738356211759) (lf 6376087579) (lf 9445881521099733975230)) (node (lf 3557138469) (lf 56629748359175) (lf 436900847076114464) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3342715) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 1107989974220062870) (lf 47834326425623) (lf 2056315)) (node (lf 88520954929289) (lf 9371810785588751548590) (lf 12839492374438441861204) (lf 141304224686273)) (node (lf 11745419399) (lf 1646665) (lf 843875) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 100065759117336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174817457) (lf 114912858284177) (lf 132507192107217)) (node (node (lf 10268876947) (lf 136353669906516) (lf 10268876947) (lf 10268876947)) (lf 9224227824150620029082) (lf 119311441764553) (lf 68727732019261)) (node (lf 10805797013) (lf 141300197744801) (lf 139103053717709) (lf 3293443)) (node (lf 1433773) (lf 745549) (lf 60480052543558) (lf 3326271)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 15906480325) (lf 68727060930637)) (node (node (lf 13758505101) (lf 2031736) (lf 13758505101) (lf 13758505101)) (lf 33538661834773) (lf 5839151123) (lf 2023635)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 139101174472885) (lf 8265118743802991411352) (lf 69827176546398)) (node (lf 10805780625) (lf 11953868503918762827780) (lf 140202699612375) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 14027448519) (lf 69826572574767)) (node (node (lf 7674638256168252850316) (lf 117659958689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 414377900465750036) (lf 16712130775)) (node (lf 963870385950048390) (lf 69823216672815) (lf 14967070931) (lf 141304359002361)) (node (lf 11611185285) (lf 12027736546106405347334) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 53331750395977) (lf 1080995317645164718)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124059) (lf 47834259308566) (lf 8523833435)) (node (lf 7969714099905612644488) (lf 35738356260913) (lf 123709890978005) (lf 141303419248833)) (node (lf 15503515783) (lf 44535120437257) (lf 6644342821) (lf 3195187))) (node (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 132505178579145) (lf 16175177937)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (lf 68723570860085) (lf 136904298930391) (lf 68727664902204)) (node (lf 14832607393) (lf 869299194305052832) (lf 1826911) (lf 3178761)) (node (lf 1417261) (lf 1794253) (lf 16040911047) (lf 3162439)))) (node (node (node (node (lf 4630618117) (lf 3195229) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 15906480269) (lf 13429788193594314162220)) (node (node (lf 1216014783430647814) (lf 105565196386356) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988906012692) (lf 14698586323) (lf 2056371)) (node (lf 10256632912558071889926) (lf 12685058221) (lf 9150593986187708924056) (lf 141304358985951)) (node (lf 15100813457) (lf 112163609419908) (lf 1144036915530088654) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3260783) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 14966972615) (lf 13503521126143398363182)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 34088551858198) (lf 8117540287063797563540) (lf 17114783927)) (node (lf 18143619768329) (lf 106115691405495) (lf 53332555817045) (lf 141304358969569)) (node (lf 1368103) (lf 127008023060679) (lf 141302345441489) (lf 3326247))) (node (node (node (lf 13745036271623) (lf 117657408552976) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607919) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 46732801122323) (lf 131954818023496) (lf 46732801122323) (lf 46732801122323)) (lf 8254906427) (lf 135804653068439) (lf 17114833147)) (node (lf 972865490711117960) (lf 35738289143856) (lf 14832853205) (lf 9482770504547611443392)) (node (lf 11879620745) (lf 43985364631560) (lf 59380205125668) (lf 3178813))) (node (node (node (lf 10268778629) (lf 136349643374616) (lf 10268778629) (lf 10268778629)) (lf 3959873587) (lf 132505178579089) (lf 1007699)) (node (node (lf 14295441557) (lf 139652339056726) (lf 14295441557) (lf 14295441557)) (lf 68723570810925) (lf 136903762043033) (lf 139104127525053)) (node (lf 990895282853200020) (lf 1153027620231053472) (lf 69825498701911) (lf 3326217)) (node (lf 7315267629) (lf 5436448837) (lf 1974503) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (lf 7315365933) (lf 7315628109) (lf 1974473)) (node (node (lf 13490135177) (lf 1572928) (lf 13490135177) (lf 13490135177)) (lf 12148170899) (lf 8855446076609906966728) (lf 67076786634802)) (node (node (lf 14295408773) (lf 131956831289446) (lf 14295408773) (lf 14295408773)) (lf 12953559227) (lf 119311307448473) (lf 9335178535360133824700)) (node (lf 53328528744465) (lf 42336097181701) (lf 12913288357932669026382) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 6375989319) (lf 131957301805228)) (node (node (lf 44533509398537) (lf 126455917625396) (lf 44533509398537) (lf 44533509398537)) (lf 1098981675319574692) (lf 1744981) (lf 16980582645)) (node (lf 100615582834823) (lf 1564735) (lf 6241869851) (lf 140203773386943)) (node (lf 123708011454609) (lf 43435608825863) (lf 53332555735073) (lf 3326241))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 16040714383) (lf 140203907735759)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 1107989974220161190) (lf 1761367) (lf 2039929)) (node (lf 17593863929864) (lf 140200551866551) (lf 68725987057741) (lf 141304224751841)) (node (lf 1324114368627269638) (lf 963883583378350214) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 139647641436176) (lf 40133852209157) (lf 40133852209157)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 62129789599792)) (node (node (lf 10182836929063844724740) (lf 123159530176596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819325083) (lf 9076798002144061472918) (lf 16846119099)) (node (lf 14698111123) (lf 106115691421873) (lf 139103322218701) (lf 3227907)) (node (lf 483373) (lf 14564270277) (lf 61029808365607) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 14832771277) (lf 8389533805)) (node (node (lf 95117487743109) (lf 1835104) (lf 95117487743109) (lf 95117487743109)) (lf 837769598330101906) (lf 6107603027) (lf 2007251)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 16980091067) (lf 136904298930329) (lf 69827243663423)) (node (lf 1297089471455625232) (lf 5704884293) (lf 123710025162959) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 4058562945784431820814) (lf 6375989263) (lf 62129856897103)) (node (node (lf 6493974569610265067656) (lf 105565330604086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098981675319459988) (lf 50583239802948) (lf 16980549813)) (node (lf 118209782145159) (lf 69823350956087) (lf 4501428942933745877018) (lf 9445881521099197104318)) (node (lf 3557072901) (lf 56630687948871) (lf 53332622835744) (lf 3309861))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 62127843434569) (lf 140203773452463)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 52232641372183) (lf 8523849851)) (node (lf 119307280507017) (lf 1144019871287689390) (lf 12839492374438441861196) (lf 141304224555201)) (node (lf 15503581351) (lf 44535120453701) (lf 1884387) (lf 3244337))) (node (node (node (lf 9740205143286557491204) (lf 105563317338136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 16174686353) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 136903762043093) (lf 68727731888189)) (node (lf 12684894363) (lf 106115557105825) (lf 14832804045) (lf 3318163)) (node (lf 1532077) (lf 745551) (lf 60480052543526) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 13758931085) (lf 68727060930605)) (node (node (lf 13758734477) (lf 2064508) (lf 13758734477) (lf 13758734477)) (lf 29140480991253) (lf 6107586579) (lf 2023603)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 12953559213) (lf 9150593986187843240088) (lf 69827176546366)) (node (lf 12953329817) (lf 117111747322053) (lf 140202699579599) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 14966989007) (lf 69826438291535)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 50583239688212) (lf 16712130743)) (node (lf 1253401) (lf 11732417495893935570990) (lf 14967070875) (lf 141304359002353)) (node (lf 12148056197) (lf 12027736550504854511622) (lf 123710025179297) (lf 3227943))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 62127843418185) (lf 1144046262788145326)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 8254890043) (lf 51682885550102) (lf 8523833403)) (node (lf 972865490711134356) (lf 35738356260897) (lf 139103322218715) (lf 9482770506747171700960)) (node (lf 127005875364007) (lf 43985364631620) (lf 7315431461) (lf 3227955))) (node (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 3691421747) (lf 114912724066449) (lf 17248952529)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977645) (lf 123709622509721) (lf 68727664771132)) (node (lf 12684796045) (lf 1153027620231151792) (lf 53332690034775) (lf 3211529)) (node (lf 3288703013) (lf 1794255) (lf 9076870067985174806694) (lf 3211591)))) (node (node (node (node (lf 2483200005) (lf 3244381) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 1695823) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 109963242962996) (lf 96216999387271) (lf 96216999387271)) (lf 29140413874196) (lf 14295916691) (lf 1859795)) (node (lf 10256777027746147745798) (lf 139100905971885) (lf 1794139) (lf 141304358887647)) (node (lf 15101075617) (lf 116561924366468) (lf 1843297) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 16040714439) (lf 13503584177088541343790)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 30239925518358) (lf 9003002018649834406036) (lf 16577781975)) (node (lf 18143619751945) (lf 140200686117051) (lf 68725987057755) (lf 141304358969537)) (node (lf 56628540203047) (lf 118210990497927) (lf 9445746397716005191888) (lf 3162411))) (node (node (node (lf 40133315338247) (lf 126453501706256) (lf 40133315338247) (lf 40133315338247)) (lf 132503030849681) (lf 53331750363153) (lf 62129856716849)) (node (node (lf 29138736029701) (lf 136352864600136) (lf 29138736029701) (lf 29138736029701)) (lf 4501284810151336230938) (lf 9076798002144061571270) (lf 16980599003)) (node (lf 155035032051730) (lf 35738289143840) (lf 16980353243) (lf 9482761497348356702400)) (node (lf 1351817) (lf 43985364615176) (lf 6577225764) (lf 3277117))) (node (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 132506252353737) (lf 1007667)) (node (node (lf 99516071190661) (lf 126458870415456) (lf 99516071190661) (lf 99516071190661)) (lf 11658630518499585720364) (lf 123709622493385) (lf 9445872513900345131228)) (node (lf 990895282450497676) (lf 1153027620096835744) (lf 69825498701903) (lf 3244301)) (node (lf 4094009381) (lf 6241787981) (lf 2040039) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (lf 3984766962290204639244) (lf 6241755149) (lf 2040009)) (node (node (lf 7379382255801213173892) (lf 1638472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 8855378520966094717072) (lf 2023669)) (node (node (lf 14295670933) (lf 136354877866086) (lf 14295670933) (lf 14295670933)) (lf 139101174472891) (lf 136903762026649) (lf 9445872510601273245884)) (node (lf 53330676293657) (lf 5704851525) (lf 12913288357382577635406) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 7449731143) (lf 138554371571884)) (node (node (lf 1771031555610981269512) (lf 131953475846196) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1098981675319574676) (lf 51132995625029) (lf 16712114389)) (node (lf 118207768879239) (lf 35738356244535) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 1351717) (lf 56630687899719) (lf 53332622934096) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 1107989974220161174) (lf 52232641470535) (lf 17249018073)) (node (lf 88520954929301) (lf 140200551833775) (lf 68725718556749) (lf 141304224751809)) (node (lf 1324114369164140550) (lf 1035941177416278150) (lf 9445746396616225063072) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 1245208) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 101553901350691461298487312) (lf 62129655382064)) (node (node (lf 10182981044251920580612) (lf 126458065109076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 16845889723) (lf 9076798001593970114710) (lf 2072701)) (node (lf 14698373275) (lf 141300197744829) (lf 15101305037) (lf 3252619)) (node (lf 483375) (lf 7969930299079227113608) (lf 56631493189671) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 15906513101) (lf 7584194637)) (node (node (lf 112709673787525) (lf 1884262) (lf 112709673787525) (lf 112709673787525)) (lf 1482805) (lf 5704933395) (lf 2007219)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 106115557138605) (lf 136903761928345) (lf 69827243532351)) (node (lf 1297089473536073752) (lf 46734412128261) (lf 140202833862871) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 7449731087) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 109963377180726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 50583239802900) (lf 16443416757)) (node (lf 819738705199775878) (lf 69823350956079) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 1315079681447600132) (lf 56630687883271) (lf 53332488618016) (lf 3326245))) (node (node (node (lf 11208351879) (lf 1179664) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 62128917192783) (lf 131407143362735)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 4228358203) (lf 51682885648454) (lf 8389615707)) (node (lf 119307817394313) (lf 1144019321196298414) (lf 12839492372788973043788) (lf 141303956250849)) (node (lf 12282290311) (lf 40136939708425) (lf 7315677253) (lf 3309873))) (node (node (node (lf 9731907719) (lf 109961363914776) (lf 9731907719) (lf 9731907719)) (lf 132504104607889) (lf 123709085573265) (lf 17248952559)) (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 35738222026805) (lf 119311441764505) (lf 68726792364093)) (node (lf 12684894357) (lf 141300197728433) (lf 16980353237) (lf 3326211)) (node (lf 1532079) (lf 181425459019852) (lf 56631426072614) (lf 3178821)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 15906611405) (lf 8389501005)) (node (node (lf 918828891648401540) (lf 2080894) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 12470404365078758055954) (lf 2056419)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472877) (lf 9150562459341049888920) (lf 69827176415294)) (node (lf 15100813465) (lf 117111478853765) (lf 1008928926708973774) (lf 3195163))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 16040730831) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 117112149942421) (lf 17114783975)) (node (lf 18143619768341) (lf 11732696719620923932718) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 99517413499013) (lf 118211393167559) (lf 123709890961569) (lf 3260711))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 62128917192781) (lf 1974385)) (node (node (lf 29138736029715) (lf 123158724870216) (lf 29138736029715) (lf 29138736029715)) (lf 4228341811) (lf 122610110881991) (lf 8255135803)) (node (lf 972861642219094152) (lf 35738356162593) (lf 15101305051) (lf 9482770506747171700928)) (node (lf 127005875298439) (lf 360328107062231048) (lf 7248560196) (lf 3309875))) (node (node (node (lf 9731907717) (lf 126454038577176) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 10268876933) (lf 136353804124246) (lf 10268876933) (lf 10268876933)) (lf 68723839311925) (lf 136903762043081) (lf 563017030879117372)) (node (lf 846764701211852940) (lf 1153027620231151776) (lf 69825498701915) (lf 3227913)) (node (lf 4094042157) (lf 14631420108) (lf 16712081639) (lf 3227975)))) (node (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 5436465223) (lf 139104396091565)) (node (node (lf 113811198713999) (lf 116560312827956) (lf 113811198713999) (lf 113811198713999)) (lf 32988905898004) (lf 14698602707) (lf 1859763)) (node (lf 10256777044238822162438) (lf 16980091061) (lf 6376104027) (lf 141304358887615)) (node (lf 106113677861009) (lf 1630279) (lf 53332690051153) (lf 3244321))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 13893165199) (lf 13503584176538181550126)) (node (node (lf 3422724115) (lf 139650191573046) (lf 3422724115) (lf 3422724115)) (lf 34088551759894) (lf 9002984002601856041108) (lf 16577781943)) (node (lf 17593863946260) (lf 106115691372719) (lf 68725718605909) (lf 141304358904033)) (node (lf 56628003266567) (lf 127008023109831) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 40133852209159) (lf 131951059927056) (lf 40133852209159) (lf 40133852209159)) (lf 12953460909) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 12819341499) (lf 8191327264458147414166) (lf 16980598971)) (node (lf 155037179535378) (lf 292768064666468384) (lf 123709890928845) (lf 3162371)) (node (lf 1450121) (lf 114912455614661) (lf 7248314404) (lf 3309885))) (node (node (node (lf 10268844169) (lf 139648178307096) (lf 10268844169) (lf 10268844169)) (lf 11289668611578937106450) (lf 123709085524113) (lf 811091)) (node (node (lf 117108257235077) (lf 131956428636256) (lf 117108257235077) (lf 117108257235077)) (lf 11658900736126696767532) (lf 136904298930389) (lf 9445872513900345131196)) (node (lf 990895282853150860) (lf 1613893) (lf 69825364451415) (lf 3244303)) (node (lf 3020201997) (lf 7315529805) (lf 1892553) (lf 3162443))))) (node (node (node (node (node (lf 141838207991812) (lf 3342667) (lf 141838207991812) (lf 141838207991812)) (lf 11879686309) (lf 3984911095072614285324) (lf 136355549855944)) (node (node (lf 1207006482650996740) (lf 1736788) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12282388627) (lf 1728595) (lf 2056437)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 12685107381) (lf 136904298930377) (lf 2089087)) (node (lf 53330676293649) (lf 46734143692805) (lf 123710025195735) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 5302181903) (lf 1957999)) (node (node (lf 2951695233922430500872) (lf 138550545711156) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1098977826827436180) (lf 51132995624981) (lf 16712114357)) (node (lf 118209782161559) (lf 69823350956091) (lf 8255168603) (lf 9445881521099734106302)) (node (lf 29140078338053) (lf 47833655336967) (lf 53332622934048) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3309947) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 1712209) (lf 132507191861423)) (node (node (lf 3025491222364862709779) (lf 126456722931776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1107986125593821334) (lf 52232641470487) (lf 1153058410315284696)) (node (lf 119307280507029) (lf 864796144299327662) (lf 12839366271999406669900) (lf 141304224686305)) (node (lf 12282355879) (lf 1035945575462789254) (lf 1859683) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460881) (lf 123709085573321) (lf 16175194349)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16845856923) (lf 123709622509781) (lf 68727732019293)) (node (lf 119859250946194) (lf 141300197744817) (lf 16980386013) (lf 3260675)) (node (lf 163831125229612) (lf 647245) (lf 61029808136231) (lf 3309887)))) (node (node (node (node (lf 9798992004) (lf 3293521) (lf 9798992004) (lf 9798992004)) (lf 11611185293) (lf 14832738501) (lf 7584194605)) (node (node (lf 11611021453) (lf 1966192) (lf 11611021453) (lf 11611021453)) (lf 33538661834789) (lf 6107619411) (lf 2056439)) (node (node (lf 30238247673863) (lf 139654083887216) (lf 30238247673863) (lf 30238247673863)) (lf 12953559221) (lf 9150593986187843240136) (lf 69826438225983)) (node (lf 1297089473536073744) (lf 5704818693) (lf 140202833862863) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 4058707078566841466894) (lf 69826572574799)) (node (node (lf 7674638247921714299016) (lf 116560447045686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307680295) (lf 46734747664404) (lf 17114800375)) (node (lf 963853893275631750) (lf 69823216705591) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 12148121765) (lf 12027664488512367419398) (lf 123710025212121) (lf 3162407))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 53331750412305) (lf 140203773255855)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 4094124083) (lf 51682885648406) (lf 8389615675)) (node (lf 720660063086346376) (lf 1581121) (lf 12839492374438441812044) (lf 141303956119745)) (node (lf 15503646887) (lf 44535120453641) (lf 7315677221) (lf 3326257))) (node (node (node (lf 10268778631) (lf 116558433779736) (lf 10268778631) (lf 10268778631)) (lf 8855301943827497320592) (lf 123709085556937) (lf 17248952557)) (node (node (lf 12147925139) (lf 123159664394326) (lf 12147925139) (lf 12147925139)) (lf 68723839311931) (lf 123709622509769) (lf 68727664902236)) (node (lf 14832378005) (lf 141300197630113) (lf 16980353229) (lf 3350935)) (node (lf 12483674284) (lf 1695949) (lf 60480052314150) (lf 3342661)))) (node (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 14832738445) (lf 8389500973)) (node (node (lf 1216014781417381894) (lf 100067638165556) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 32988906012708) (lf 14430150867) (lf 2056403)) (node (lf 47832446984199) (lf 16980123837) (lf 9150593986187843141784) (lf 69826371108926)) (node (lf 12953329809) (lf 117111747289221) (lf 1144037465621479630) (lf 3244315))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 14027448463) (lf 61029808201775)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 34088551858214) (lf 9003002018649834406084) (lf 17114783959)) (node (lf 13745439023113) (lf 11732696719070832541742) (lf 1810525) (lf 141304359002305)) (node (lf 98967590576260) (lf 127007486189767) (lf 123709890896033) (lf 3309863))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 46730922074131) (lf 126457259802696) (lf 46730922074131) (lf 46730922074131)) (lf 4228341787) (lf 122610110881943) (lf 13946306041455445753914)) (node (lf 972865490711134344) (lf 35738221944865) (lf 139103053766869) (lf 9482770506746634698944)) (node (lf 1368229) (lf 40136872591368) (lf 7248560164) (lf 3326259))) (node (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 123709085556881) (lf 1007715)) (node (node (lf 12147957909) (lf 138552827412566) (lf 12147957909) (lf 12147957909)) (lf 68723839311917) (lf 119311441666201) (lf 68726725247036)) (node (lf 990879889287708812) (lf 9445602264933595480224) (lf 53332690001999) (lf 3293449)) (node (lf 3288702989) (lf 1679437) (lf 16175128777) (lf 3260743)))) (node (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 6376005711) (lf 132507057627309)) (node (node (lf 113261375774854) (lf 117659824472116) (lf 113261375774854) (lf 113261375774854)) (lf 103915996881045) (lf 14430134419) (lf 1728691)) (node (lf 100615582834835) (lf 16980091053) (lf 6241869907) (lf 141304358756543)) (node (lf 123705863905425) (lf 47834058006599) (lf 53332690051105) (lf 3277089))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 16040845519) (lf 140203907735783)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 105015642742935) (lf 9003002017000365523092) (lf 16577650871)) (node (lf 13745371906056) (lf 140200686117047) (lf 53332555767885) (lf 141304358904001)) (node (lf 56628540137479) (lf 127007486173319) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 136349106503696) (lf 13745036271621) (lf 13745036271621)) (lf 11879686289) (lf 62128917192721) (lf 62129789829200)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 12685107355) (lf 9076798002144061571222) (lf 17114816731)) (node (lf 155037179789339) (lf 35738289045536) (lf 139103322218709) (lf 3187075)) (node (lf 96768164659336) (lf 14027399367) (lf 1892455) (lf 3326269))) (node (node (node (lf 110511187435657) (lf 1474612) (lf 110511187435657) (lf 110511187435657)) (lf 12282405043) (lf 132505178546321) (lf 811059)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 11658900734477227950124) (lf 123709622493337) (lf 9445872513900345000124)) (node (lf 1318945) (lf 46734412161093) (lf 69825364418639) (lf 3293455)) (node (lf 7315234853) (lf 6241755205) (lf 16712081609) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x133248bc3a50999 0xb2248cc3ab0aee 0xaaa160c2c10d26 0xc64150c2a10d1a) (w 0xb120dac101036a 0x6cc15042c984fe 0x1b2c38a491b8202 0x247e24484ce923b)) (q (w 0x2486106820f02e9 0x248e37786790955 0x182c492c3850bb9 0xcec1a081ee924f) (w 0x24ae33c87149253 0x1c02496c7410b89 0xa62380c7050d0e 0x24be139870581be))) (q (q (w 0x24c635b859309b5 0xb2a499c0df0279 0x7bc1a287270472 0x24d6380830b063e) (w 0x1c4a49bc1130279 0x6bc31149398c52 0x1a7c25a84110552 0x1a4434b8724896b)) (q (w 0x12ec01783989277 0x24f624c86a9096e 0x5dc0be82df02cd 0x250633d82b8927f) (w 0x3a4a1c681099d 0x1a2c25c494581e2 0x1a5c25d44b98982 0xae2260c6a90df6)))) (q (q (q (w 0x1b6437d494784e6 0xd224a5c6a91293 0x12b21a4c289050e 0x1adc26f494d8912) (w 0x3ac07d800e929f 0x137434884e292a3 0x138e2c583b509bb 0x1ed24a9c6850549)) (q (w 0x1cc44a447b59076 0x1d0c46249498d46 0x1d3c46649558e8a 0x17a24aac95511fe) (w 0x143446849578b92 0x140c474450d8a0a 0x21ba286c50d11b6 0x143443c886d0a02))) (q (q (w 0x1b6439b86fe8a1b 0x256e07f84ba92b3 0x257639d87311199 0x257448a8745119d) (w 0x257e42287fe92bb 0x1bfa4b0c1a11115 0x1aac4ac49638db2 0x1d042df49658622)) (q (w 0x1b6418d86fe92cf 0x13dc47749698e6a 0x1424469496b91aa 0x220a4b5c96b09e6) (w 0x19f4266496d8342 0x244c39b88ca92df 0x22b24b8c95d1222 0x25d645c89738c0a))))) (q (q (q (q (w 0x22124bbc67d0bb5 0x25ee44889798c0a 0x25f645f85031181 0x1c424bfc3b909c1) (w 0x1a8c36349818d96 0x261633c87109307 0xe4c25b4987899a 0x262e24484ae9313)) (q (w 0x263645f85091189 0x263e46f85091201 0x264644285091115 0x1bf24c9c6cb0e25) (w 0x1ab44ad49958db2 0x265e195871492b7 0x1cd44b149998d96 0x1e5642287949337))) (q (q (w 0x55c4cec1931105 0x268612e81ee933f 0xada4d1c2730535 0x12e2111c2270446) (w 0x9a41bd49a58726 0x26a620c8702934f 0x1c0a4d5c47b0b89 0x26be29b89ad8c12)) (q (w 0x23a23b5c76b0f21 0x22723c8c6a30d52 0x3fc47649b18d52 0x1aac4d849b39152) (w 0x1f0c41588049363 0x7ba4dac1e707da 0x1ac436349b78c8a 0x26ee0e682c69373)))) (q (q (q (w 0xa924dec6b30d8d 0x270607989bf8506 0x261a4e1c0f3001d 0xdca213c427085a) (w 0xeec007442d84d2 0x27160d782a0930f 0x1bfa4e3c3230589 0x272e35589c98622)) (q (w 0x1f160f3876f0f89 0xb124e6c4970975 0x73416049cf8d72 0x274e33f85da93a3) (w 0x275618e86ab0dfd 0x1e324ebc6dd03dd 0x3e444e478d9082 0x18a438b489d81ee))) (q (q (w 0x15b435484ba93b3 0x15642b583f493b7 0x277e13f82a493bb 0x7ba3c9c76f0f25) (w 0x186c38049e1840e 0x12e24f2c56f13c7 0x279e1c9856b01e2 0xa924f4c287001d)) (q (w 0x71c16049eb863a 0x27be1a181ee93db 0x27c6154869f097d 0x27ce0ca81931189) (w 0x1c024fac1951115 0x1d241bd49f78c12 0x1b4438a49f984d2 0x1a4434f82c693f7)))))) (q (q (q (q (q (w 0x27fe36d853493fb 0xb1a500c5630b75 0x156c1fa4a038d72 0x281e34084ae940b) (w 0x1b1a3e1c7c303cd 0x159c4ea4a098d5e 0x283620783f49417 0x24d649a868d0df5)) (q (w 0x58e25081630a69 0x3a250c92b099d 0x28460928a0f8242 0x27aa509c6bf058d) (w 0x3a4f5c27f0d56 0x285e0918a15823e 0x22f250cc5790b55 0xc5c1bd4a1b942e))) (q (q (w 0xedc4694a1d8326 0x41c4e143b7877a 0x287e30586f69387 0x1bca510c56b1349) (w 0xcac15b4a238d96 0x289e074800e944b 0x3d40ac4a2981ea 0x1b8e37186a09457)) (q (w 0x28b61f6895f1069 0x19ec4cb4a2f8c72 0x28ce36c87249463 0x7ba51ac8410ec5) (w 0x14dc25f4a378636 0x28de1848a369473 0xfb40038a351001 0x28ee1398296946b)))) (q (q (q (w 0xa9a51ec6770bad 0x15e42664a3f84fe 0x290e195835e9483 0x7bc14486dd0d41) (w 0x291633f82b68513 0x7ba523c273056d 0x2812524c30b063e 0x8dc04f4a4b8ade)) (q (w 0x1db63b7876c949b 0x17523b7c28301a1 0x29462558a4f8cfa 0x404529c0ef001d) (w 0x295e14286a094ab 0x27aa4dfc0ef137d 0xa140f74a5981de 0x297608089ea94b7))) (q (q (w 0x1bba52fc4890999 0xcac5234a618d96 0x299619c837494c7 0x22fa533c6a710fd) (w 0x6142d34a69870a 0x29b6175837694d7 0x16b2537c60b116d 0x1b840f74a7188b2)) (q (w 0x15e408984d28dc3 0x29d630986f094e7 0x50253bc6590de1 0x117c2d54a798212) (w 0x29f61c284aa94f7 0x24ba53fc6090ddd 0xbd43794a8185ea 0x2a1636585411507))))) (q (q (q (q (w 0x1d943dfc7bf03cd 0x1a543c0070ec6 0x12b23b1c7650ec6 0x15043b2c6ef0cf2) (w 0x60c22f85ac9513 0xa6c34084ac9517 0x2a3e30588d8951b 0x226a371c49d0dc5)) (q (w 0x1f1441f4a91870a 0x2a561c288ac9527 0xb1254bc4010ddd 0xa8a54cc1d314b6) (w 0xa0c0074a9b84fe 0x72e0e581ee953b 0x268a54fc3230e25 0x182c3774aa181be))) (q (q (w 0x2a9613383709547 0x37c553c67b0531 0xa62541ca8305ea 0x2aae17a8aa984e6) (w 0xf4a556c3850965 0xc8c3974aaf88b2 0x2ace3058a889563 0xfb255ac6770ba9)) (q (w 0xc040f748019002 0xc6418381ee956f 0x2aee33c86f29573 0x6144414abd8956) (w 0x2b060c28a70957f 0xd1a561c38507a5 0xb41524ac583d6 0x83610682a4958f)))) (q (q (q (w 0x2ba564c0df0535 0x117c42a40af813e 0x19ec38a4acb88b2 0x1d7c3ae8006959b) (w 0x1d7e08984d08ebb 0x134a567c2eb06e1 0x1b2c5514ad18212 0x150406f894c95a7)) (q (w 0x2b5e244875e95ab 0x1c9a56cc0d30279 0xc9c5494adb8db2 0x1c4438a82290c72) (w 0x2b7e13982ba95bb 0x2b862b4855707e9 0xaea571c49b001d 0x44c572c4d10d02))) (q (q (w 0x2ba606d814295cf 0x1bca575c08f0161 0x169a576c2990cf6 0x73c4554aef8af2) (w 0x2cc048848295e3 0x2b2579c1910156 0x5841a54af580e6 0x2bde2b684ba82c3)) (q (w 0x2be617a8a231129 0x137a57dca930c71 0xbe43784afd892e 0x257c4114aff8c26) (w 0x2c062c2895f87da 0x2bd2581c2370155 0xb7c1904af58112 0x2c1603c800e8643))))))) (q (q (q (q (q (q (w 0x1342583c08302b1 0x9344264b098212 0x2c36305888e9617 0x2c3e4428459111d) (w 0x2252588c4590b49 0xc3455b4b138af2 0x2c5617a8360956f 0x17a258bc4970979)) (q (w 0x2c6e2688b198cfa 0xdd41bd82631251 0x26e627889b8963b 0x1bf434c82070545) (w 0x11741ec4b1f8416 0x2c8e31487109643 0x2c9635284fd0d8d 0x2c9e0f481eb0695))) (q (q (w 0x2ca60058009025d 0x26e2595c64b03dd 0x162c26d4b2d8e9e 0x9fc5638a9a965f) (w 0x12742c384da958f 0x4a424f84e09663 0x4a40074b338d7e 0xdec10382a0966b)) (q (w 0xcfc2c68728840f 0xc4c0f74b378d7e 0x17242f54b398606 0x2cf60cd837a9677) (w 0x2cfe0298055058d 0x26d25a0c1a50541 0x17b25a1c6330c6a 0x18a459d4b458cfa)))) (q (q (q (w 0x56401282a6968f 0x9641bc4b4981f6 0xdec19e8b389697 0x2ce45324b4d86f2) (w 0x2d34132825903de 0x2d3e33b85e894cb 0x158c5a8c46f0b89 0x2d5630486fc96a7)) (q (w 0x2d5e235858b0b85 0x2d662c385550b7d 0x1bc25adc07b1455 0xe742f94b5d8c16) (w 0x24725b0c62716bf 0x182c2ee4b638646 0x2d9e07b82a096cb 0xde25b4c0530be5))) (q (q (w 0x1a641524b6b845a 0x34c5b7c6ff16db 0x2dc625584af0a6e 0x69434c8b550bb9) (w 0xdea5aac2ab054a 0x7ba5b9c6230416 0xdec19c833d04ca 0x74c1614b7586ea)) (q (w 0x2dde5a284d083a7 0x7ba5bcc3a509a5 0xcfc1614b7b8672 0x139c57e4b7d8d72) (w 0x8c01282a096ff 0x2e0e0698b409703 0x239259bc741166d 0x23625c2c8e70c52))))) (q (q (q (q (w 0x13425c3c8f3074a 0x8bc4f04b89874a 0xa94155828113c3 0x3fc25e42ab86f6) (w 0x1a2434e82a29717 0x2e3e22e83da971b 0x2e4635684971715 0x17125c9c2330e4d)) (q (w 0x1db40034b95881a 0x2e5e2c384dc8edb 0xb1a5ccc259156d 0xcf455b4b9b83aa) (w 0xd2a5cec37b06f2 0xd144f74b9f85ba 0x8e611c82c293df 0x1ae436c83450e4e))) (q (q (w 0xb2411a82c69743 0x1b740f78ba384fe 0x1af40e94ba58d1e 0xb245d18b9e83a7) (w 0x83610682a6973f 0x4c24a7c58d129d 0xb025d3c00b0012 0x1c5c5d4c1b90646)) (q (w 0x2eb631486609757 0xb0a5a0c2eb1681 0x8b41604baf8646 0x2ec622e8664845b) (w 0x17b25d9c9ef0591 0x2ede1d28bb58b92 0x2e7e13f8b9f0549 0x28da5d9c6b91765)))) (q (q (q (w 0xb0a5d0c27f1742 0x157c25d4bb980a2 0x2ef611986e09777 0x2efe18a830503dd) (w 0x2f065df823315b5 0xde25e1c6990e4d 0x12f2116c33d045a 0x17c43924bc5804e)) (q (w 0x1ca432286e0978f 0x2e645ba4bc98e5a 0x9941bd4b99973a 0xaac1ba4b9d861a) (w 0x1a3c39642ab8622 0xe1446e472b8e56 0x29360268a4c8e5b 0x2a6a271c4ef09c5))) (q (q (w 0x1acc1644bcb8d4e 0x28fe3538a3e979b 0x254a5c8c4ed1721 0x1aac4b449538d26) (w 0x2bd60c88af492d3 0x2c7a5c5c6ad1715 0x1af454c4b1f8636 0x109e2bf84269533)) (q (w 0x24d21b6c36d1781 0x1aac5b849358db2 0x2d563558b5496e3 0x1a3b4c769000d) (w 0x1d9c00347618ec2 0x1d9e3dd81e6800f 0x79a3ddc7bd03cd 0x1f4c13e41e78f82)))))) (q (q (q (q (q (w 0x1f063e8827c8f7b 0x9f23e8c7d504f9 0x1ff41f6427d8fae 0x1f563ff83ec8fa7) (w 0xfb23ebc80307d9 0x201c1f647fd900a 0x1ffe409849487db 0x1b5a24ac8150929)) (q (w 0x211c36b48039092 0x1ebe42187ae8daf 0x1d9a3f8c8430fe1 0x210c3e947679086) (w 0x1e0e42287828fa7 0x20623d3c8450f4d 0x21143b04805908a 0x1eee42287ba8ec3))) (q (q (w 0x1f523e0c8450f81 0x21043ba47d5908a 0x1e1642087848eeb 0x1eca3d4c8410f51) (w 0x21043fa47b39082 0x1ef642087bc8feb 0x1fda403c83b1071 0x20ec40647f79076)) (q (w 0x1e41d8006901b 0x1f5a0f3c83b03cd 0x20ac3bb47d79076 0x1dfe415877e8eef) (w 0x1e823ccc82b0f31 0x20ac3fc47a19056 0x203e415880e8ff3 0x20a2409c82b103d)))) (q (q (q (w 0x20ac3b448159056 0x1ff641587fc8ed3 0x1eb23f4c7eb0fd1 0x1fac3cd47ad8fd6) (w 0x1ee63f587b88f37 0x1e223bcc7eb0ef1 0x1fac3ef47898fd6 0x1e8e3f587a28fbf)) (q (w 0x9f23e7c7eb0f9d 0x1a9c563427d8fd6 0x20663558b1e8fd7 0x24f240fca990581) (w 0x1a2c25a482987e2 0xd8e1b1836c896b 0xa6a1b6c6b91269 0x163c1fa482b8cfe))) (q (q (w 0x20ee1ca800e9073 0x210613b8275150d 0x2cea41cc5891071 0x1bfa421c6291756) (w 0x211e31188458426 0x12ec25c84110d2e 0x157c424c4c10d52 0x9be117826e926b)) (q (w 0x2ec249ec9ef139d 0x26d24e7c24d0c16 0x175c2ed81f90802 0x226c1d288a29533) (w 0x1ca411e8346958f 0x1d8a58fc6d91466 0x133c2698491074e 0x229431488a29757))))) (q (q (q (q (w 0x2f061c288de9147 0x3a5e7c24d06bd 0x6cc1534bd18246 0x1aac5eac27f17a7) (w 0x2f660e6800e97af 0x16ea423c8470df5 0x211a5edc58f08d6 0x2ef25eec4b70822)) (q (w 0xd041bc4bbd8412 0xd8e5df836317bf 0xdd412b826316f5 0xcf41bc4b7b86f6) (w 0x2dec5df825717c3 0x2f8e1be84be96f7 0x1c4a1b1c36306e9 0x1b242f98be58c4e))) (q (q (w 0xb41514be78d2a 0x2fae3f6839097d3 0x2fb62eb86770ddd 0x2fbe246848b1469) (w 0x176a5f8c45907b5 0x34c33e82a1034a 0x188a5f9c4b30956 0xa8c5fac4150422)) (q (w 0x1a3c34986fd0dfe 0x2fe6503829897ef 0x1c0437f820b13ad 0x1a9427586c693af) (w 0x1b643944bfb8d62 0x98c12b81ee97fb 0x2ffe085876284af 0x27ea600c32306e1)))) (q (q (q (w 0x11541f649fb8aea 0x18341f64c03889a 0x301e3858682980b 0x197a604c0c102b9) (w 0x26bc3324c0b8c1a 0x15c439249af8b5a 0x9e45434c0d8c4e 0x304638785aa981f)) (q (w 0x474609c0070f1d 0x305e13d82b8982b 0x14e42554c198216 0x14e42ba85a69837) (w 0x307e35b8bfc983b 0x2252610c5d10d05 0x188a611c881067e 0x16441fa4c25882a))) (q (q (w 0x30a634082b8984f 0x1f6a615c5cd0d05 0x30be17f8c2d83ce 0x12ea3c3c0070f0d) (w 0x30c6355856d020a 0x24c2619c4150dfd 0x15a44c44c35876a 0x172431485e8986f)) (q (w 0x30ee2e986649873 0x2d261ec67b056d 0x2ff203bc08900ee 0x1b4c1994c3f8e6e) (w 0x11542d64c418fd2 0x129625286829887 0x197a5ffc10f17fd 0x65c4264c458c52)))))))) (q (q (q (q (q (q (q (w 0x31262a085ac988f 0xbea625c6cb16b9 0x2fb2626c7670fb2 0x1f92627c60b0a82) (w 0xb34628c33503ce 0x104c015839898a7 0x4140be84bf18ab 0x13a425d4c578d5a)) (q (w 0x1bca62dc10518b3 0x1adc3974c5d8d9e 0x31860958b3498bf 0x318e10e821f0e25) (w 0x319610e821f0e2d 0x1862633c7371329 0x7e4417c7d3105e 0x86c61e8c6298d3))) (q (q (w 0x1f4c4044c3d843a 0x136a636c46318d7 0x1862637c6bb0772 0x1db43f74c7183f2) (w 0x137a639c01d0722 0x28ca63ac49709d2 0x18fc5194c778e66 0xdcc1868bc898f3)) (q (w 0xfb263dc73f067e 0x86c15e4c7d8f9e 0xb3c3414c7f843a 0x320e2e486829903) (w 0x2942642c1f50ded 0x3172643c6150716 0x2ad43774c8985de 0x39a645c61507f2)))) (q (q (q (w 0xfc2f640e78f0e 0x87c10d8b3a8f0f 0x323e2e485d6991b 0x12b4259838b17dd) (w 0x324e21485e89923 0xc444ef4c958846 0xf43c34c978d56 0x32663b187ca8f0f)) (q (w 0x2a6a64dc5c90ba9 0x118a64ec6ab0622 0x22da64fc3eb07d2 0x328645d88ab0e92) (w 0x328e1ff84030bb9 0x1d8c40e80d70a99 0x3162652c8010fae 0x1a6437f4c59892e))) (q (q (w 0x1aac18882a98552 0x31a62018c68994f 0x20ce63887c51065 0x31c619386d30e29) (w 0x32a639987371191 0xaa2655c4030ba9 0x1ab447542a98d56 0x32be2e48786995b)) (q (w 0x1bea658c497097d 0x10843884cb38c12 0xd6a65ac57b0b56 0x125c62d4cb7864e) (w 0x173c3414c5b8d5a 0x2ad43784cb98dce 0x32f6018800e9977 0xf6a65fc79502b9))))) (q (q (q (q (w 0x7e46424cc188b6 0x1cbc31f875a990b 0x13a44bf4cc38e52 0x1aac6564cc5892e) (w 0x125c08284be995b 0x33261918714998f 0x1772665c57109b9 0xff45284ccd834a)) (q (w 0xe746654ccf87f2 0x29604c80a49997 0x1c4a668c57b0e29 0x190c5194cd38da6) (w 0xc6c30e899499ab 0x9c41524cd78d56 0x2a7e3138a9e99b3 0x1aac66dc73312c5))) (q (q (w 0xfe41fe892299bb 0x337e17b8a869247 0xd7a65bc2ef196d 0x9945e44ce1865a) (w 0x1cfc35c833f18f6 0x338e3f2833698f7 0x1afc1dd812b09c1 0x339e4f7872899cb)) (q (w 0x33a636c873319ae 0x26d2675c49709c9 0x122c2554ced98e2 0x33c636e870299df) (w 0x2f22518ca310571 0xf5a679c73f1252 0x4144ef4cf58712 0xfb267bc6ad061e)))) (q (q (q (w 0x9e415c4cf98702 0x13a424b8c6e99f7 0x33f6313871098df 0xe6267fc39d09b9) (w 0x340625d84bd081e 0xf5a681c00b01e6 0x283425e4d0586fa 0x15d43fe4a0d8976)) (q (w 0x15d44004d078af6 0x14742c24d098af6 0x306e2458c1a8b0b 0x342e24b84eb0975) (w 0x1992686c7311329 0x10ec3974d0f8c16 0x344e2a085a69a23 0x7ba68ac4570b59))) (q (q (w 0x24a268bc26504b2 0x1a641534cd799ae 0x346e0cb837a9a33 0x3476084839d09c9) (w 0x2af268fc5411175 0x2942690cbf305d6 0xa82691c5410c16 0xed41fa4d25861e)) (q (w 0x96e12d80b09a4f 0x28c2694c6cd0ddd 0x2fa41524a318656 0x34ae11e865097d3) (w 0x343260fcc1f1466 0x1141f24d2d9866 0x34c6314888c9a5f 0x5f2699c49f001d)))))) (q (q (q (q (q (w 0x15a44a54d358122 0x2ae41524d378c36 0x1fec1d94d39820a 0x34f663e82509a77) (w 0x16aa660c0651981 0x34fe22483d30846 0x324a6a0cc8d06bd 0x18542ea4c938742)) (q (w 0x10441cc4d438702 0x351e2e48c929a8b 0xeba64acc950b55 0x6ec15b4d498082) (w 0x6fc15d4d4b8652 0x1efc3b48bff1a9b 0x10742f44d4f8f86 0x325664a8d518842))) (q (q (w 0x1d60368075001d 0x18ea6a9c2710d05 0x840584d55906a 0x9241b04d578166) (w 0x356e0e382c29ab3 0x6b26aec59109b5 0x3742594d5f83fe 0xbd43784d61871e)) (q (w 0x359621d83c49ac7 0x15441fa4d678be2 0x12dc6b5c55d1ad3 0x35be06781669adb) (w 0x35c635884f90d8d 0x35ce003878f0231 0x35d60c1845b0b55 0xd6a6bbc1170385)))) (q (q (q (w 0x4241604d798656 0x3dc1524d7b8372 0x35fe23385c29afb 0x260a6c0c6291301) (w 0x1ce450449838e86 0x361635284bc9b07 0x5626c3c60b0cc1 0x81a6c4c07b01f6)) (q (w 0x81e3a08929061a 0x1d2c155c6ab0555 0x363635c8ada9b17 0x12e26c7c7470df5) (w 0x1ae41b14d918abe 0x345c5f04363867e 0x2dd65ba8305177e 0x2e6a68bc3851a41))) (q (q (w 0x182c65d4b9b8d7a 0x364e1c283d69a43 0x13842c580490789 0x1cec5044d9589be) (w 0xb1c02381549413 0x365e17a8d20808f 0x17526ccc2f5143d 0x49c26f4d9b8c12)) (q (w 0xdcc3358c669b3b 0x19ae56d8645177e 0x2b6a1b1c73706c5 0x1d245ba4d9f8e6e) (w 0x368622c85aa96eb 0x368e35187450d8d 0x369609389fd09c1 0xf126d3c071001d))))) (q (q (q (q (w 0x138426f8da98872 0x17a26d5c6b1093e 0xdd26d6c62b0742 0x36c65ce8daf9252) (w 0x36ce0a9804502b1 0xdc26dac6ad0549 0x2d1448b4db78626 0x42416081b9168b)) (q (w 0x24746dccb790646 0x122448b4dbb874a 0x3d4039814e9b7b 0x8e611e82389b7f) (w 0x2f326e0c49709c1 0x2f3613f86b31772 0x2562335ccd70cd5 0x2fea66bc3170ada))) (q (q (w 0x18bc3884dc38e8a 0x371e0ff882e9b8b 0x372608681110ed9 0x372e40083ed1756) (w 0x10ba6e6c20b06e5 0x18bc1cf842f884e 0x65c12b837a9b9f 0x1ca411c86e09ba3)) (q (w 0x176a6e9c9ef0e56 0x1cec3944dd5870a 0x376627389cc9baf 0x1c026edc065171d) (w 0x1945904ddd8abe 0x2dee0d18b7a9643 0x169a6efc12b1b81 0x29c26f0c53b0ae6)))) (q (q (q (w 0x32141b04de38a86 0x6ec6074c8585ee 0x303e15e82b91832 0x3796277847b0b85) (w 0x379e28e85250959 0xdec1ba82e313c1 0x12dc01784ba9bd3 0x28aa6f6c6a51bd7)) (q (w 0xa0c65e4def80f2 0x4f26f8c2a1054a 0x37c425f4df3830a 0x37de082830f1beb) (w 0x272253bca770e25 0x13fc4ad4df98e8a 0x11ec27785ba9bf7 0x40c1ca84b89bfb))) (q (q (w 0x380624085c09bff 0x18fc3924e038e8e 0x163c3954e058d6a 0x1382704c6431c0f) (w 0xc5c3804e0b8d76 0x383e1348a1c9c1b 0x17ca708c08302a9 0x1aec4bf4e138c92)) (q (w 0x37a66f482a092ff 0x3856354856d0e05 0x2eea70bc6d91415 0x840a84e198d52) (w 0x170a010c0f502fa 0x10e42704e1b88da 0x13ac26f4e1d89be 0x1f40a74e1f8d62))))))) (q (q (q (q (q (q (w 0x12ec20784bc9c43 0x38961de89309c47 0xd6a713c5931c3d 0x1a9c1524e2985ea) (w 0x38b631385e89c57 0xb9e17382e30e51 0x137a717c19b0b81 0x59a718c4db00a6)) (q (w 0x104431145338a66 0x125c2758e309c67 0x186c1cc4e358d62 0x38e603281409c6f) (w 0x34ae3928d2b0e51 0x15e44cc4e3b8d5e 0x38fe06982989c7b 0x125c27486a9186d))) (q (q (w 0x29ee0c18a7a986f 0x2bde35480f915ed 0x24fa720c49709da 0x1a5c7184e438122) (w 0x2e543804e458d1e 0x391e3148992972b 0x12ea724c58d0b75 0x8bc33a4e4b8936)) (q (w 0x27fe2c389fe9c9b 0xd624e4c74b1391 0x1aa466b4e4f8656 0x162436f853499af) (w 0x12dc34b86fa9ca3 0x394e3548409081a 0xae253ac2f714e9 0x395e1398e558656)))) (q (q (q (w 0x1b2c3414e598226 0x93422e86629cb7 0x397e24e8e309cbb 0x398635884f50d8d) (w 0x398e23c80910169 0xf92732c08902e9 0x49426e80710866 0x39a61e284da9ccf)) (q (w 0x39ae0c980f702f1 0x2732736c5410955 0x137a4e6c0ff09da 0x1c40ab4e6f893a) (w 0x48c02340718246 0x39c63048664808f 0x1afc1654e738e06 0x39de112863a9ceb))) (q (q (w 0x39e635187310d8d 0x39ee35285050d8d 0x39f62ea85371965 0x12da73fc33f0581) (w 0x252a740c55f0d52 0xb1a741c55f0e6a 0x1ab41534e85839e 0xbc0aa4e8781fe)) (q (w 0xb743804e89804e 0x3a361f885969d17 0x265257ec6bf15f9 0x20c0ab4dcd9b9a) (w 0x19a748c5091d1f 0x163c66a4e938eee 0x3a563da81c099ab 0x34ca74bc9430575))))) (q (q (q (q (w 0x1aec26e84df0782 0xc9405c8a869a67 0x3a6615b8d4b0576 0xb0a4d0c2531341) (w 0x12242684e9b8d7a 0x100c28e83ec9d3b 0x331635d8cc49d3f 0x26d252bc6bd14ad)) (q (w 0x702750c32f0662 0x3a8e2f485ed044a 0xbf2752c60b0ba9 0x4e42d547db8fb6) (w 0x61c4264ea787b2 0x3aae0c288649d53 0x3ab618b87490e01 0x33c60f78a4919e1))) (q (q (w 0x3abe06c80e10ed9 0x27fa758c5411579 0xfd24ffc553093a 0x3632759c46708de) (w 0x250c15c4d8d93de 0xb740f74eb58226 0x3ade37f86fb0426 0x1bc400d876d1d3d)) (q (w 0x3ae614b86f30532 0x3572420c8410531 0x1bca6aec6b7093a 0x140c0ac4ebb85f2) (w 0x1fc2874ebd8106 0x35ca03fc14f02a6 0xa741398277003e 0x137275fc4a90532)))) (q (q (q (w 0x2622760c12709e6 0x7fc37b49898aba 0x8fc22186509d87 0xbe476182969d8b) (w 0xaec02084d09d87 0x10741d84ec7822e 0xcac2bc84a09d93 0x3b363fe86d69d97)) (q (w 0x360a767c4891711 0xcf46ad45078a0e 0x3b4e2858d829da3 0x2f4a5c5c5051715) (w 0x26ea5e9c6ad020e 0x163476049bb8256 0x3b5e07d8bd69dab 0x4ba76cc33d13d9))) (q (q (w 0xb0c17481cd019e 0x3b763fa88369db7 0xa9a4c2c985099d 0x188c37e4edf8d3e) (w 0x1ad456d4ee18ac6 0xbac3814ee38c7e 0x19941b085370c12 0x93422f81870b5a)) (q (w 0x3b9e20083d29dcb 0xe623ffc7d70ffd 0x13c46c14ee98012 0x1b2c2bc87109dd7) (w 0x3bbe2a0894c9ddb 0x2d2a778c45b0b59 0x36c45ce8ab71252 0x2e76516863a9697)))))) (q (q (q (q (q (w 0x36c6091806f029d 0x26aa779c2850585 0x85431149ab8a12 0x14245834ef58832) (w 0x53c041850e960f 0x3be60848ef782a6 0x12fa77dc53f1885 0x15b437f4efd8d2e)) (q (w 0x3c063228bbe9dff 0x1712781c08302a1 0x1b4434144338866 0x3c1e1fd854c9e0b) (w 0x1712535c57914d5 0x2902784c47b09f6 0x3c2e65a841d0cf2 0x1a742698b611309))) (q (q (w 0x1af416082c30212 0x1a8c6b84b618af2 0x3c3e03c81589e1b 0x1c0277fc6a91dfd) (w 0x13dc4bf4f118c3a 0x2e562b18b9492ff 0x125c35484e71775 0x3c4e18b89e49777)) (q (w 0x12e2209c4130731 0x3c5e0be8f1598aa 0x342a686c6a31a19 0x125c70f4d0b8d4a) (w 0x3b8e3998ee29c3f 0x273273cc6af1cf1 0x1d2478949cd8d5a 0x2f6e39e8bda9e27)))) (q (q (q (w 0x389a663c6ad198d 0x102c7294e27892e 0x375e3578dd69ca7 0x37e26efc6bf1bbd) (w 0x1aac4e44df98d4e 0x26ee35f89ba9393 0x20a2735c30f1cd5 0x1ab468148298aae)) (q (w 0x321e2a28c869a07 0x36aa6d2c6bf1b49 0x1b646964dab801a 0x2fde3428bf69a5b) (w 0x34e2674c6b919d1 0x1adc60f4d398d5a 0x2d2e39f8b4a983f 0x2dea6fac6ad1be9))) (q (q (w 0x1ab46fb4b7b8e96 0x2f9e3478be69bef 0x374a6e7c57f1b9d 0x1ad46614dd38d72) (w 0x19ae39f866a9987 0x34b2681c49b1a05 0xfec6674d2d8e62 0x322e1fd8c8a999f)) (q (w 0x245a491c5451245 0x112c6e74f198af2 0x19ae355866a9b9f 0xfb278dc1af1939) (w 0x2dba78ec5390a7e 0x1aa42b68105063a 0x3c7e20c862296df 0x1c0477acef502f9))))) (q (q (q (q (w 0x3c8e2448a7c9e43 0x28ca792c1ab0535 0x1cf47004f278e6a 0x3ca620887009c03) (w 0x29f42578eaf1e39 0x124408684d09e57 0x1452797c3a51e5b 0x3cc62df85c108f6)) (q (w 0x1c443b486310f85 0xa6c33d827704ea 0xada799c60f0ba6 0x17aa79ac2cd059e) (w 0x291610f821d148a 0x3cde71180310731 0x17a279cc06f001d 0x3cf62e48f3b874a))) (q (q (w 0xf4c79fc48717c5 0x44c09f4f41899a 0x3d1635c86a09e87 0x154c7a3c56307e9) (w 0x11ec27d85ba9e93 0x3d3633e84ac9e97 0x133a7a7c0390381 0xeac51a4f51821a)) (q (w 0x247c266810d1ea7 0x1f5441185829eab 0x3d6630685d49eaf 0xaea7adc67d0702) (w 0x12aa7aec11504f6 0x337a7afc545152e 0x12b425586f3003a 0x1d743c080e299bf)))) (q (q (q (w 0x297c20f83d89ec3 0x3ac0a94f63873e 0x6840ac4f658242 0x6cc6924f6789fe) (w 0xe941e94f6981fe 0x3db61cc84be9ed7 0x22227b7c91d1129 0x3dbc4494f719626)) (q (w 0xfc42968f6c9edf 0x3684447452d8b2a 0xa0c0e4800e9edb 0x3dce35680ff054a) (w 0x3dc47bac64b0e5d 0x169c7b889290ae2 0x4c411e8b689eef 0x1d4a5b4c14f06e2))) (q (q (w 0xfbc381852d1eea 0x14dc25f83990822 0x2da40bf83691eee 0x94c7b981db0c0e) (w 0x141427685031ed2 0x1a7434c869313be 0x1ab415282830d3e 0x3fc18782a1035e)) (q (w 0x6bc152828103de 0x1ab407f830f0542 0x2da64d0837a8a5b 0x169c29b89cb1edd) (w 0xdcc19189291ee2 0x1a645b4817f1342 0xa840d782a50502 0x13b435680ff061e))))))))) (q (q (q (q (q (q (q (q (w 0x1d247b7452d8a5a 0xc8c276873f1ee2 0x14b40c9826906e2 0x3dc42d34b69861e) (w 0x2da40c989a69edf 0x14b6445830f0a5a 0x2d725b4c1c903bd 0x2da40f74a3d947a)) (q (w 0xa0c007806f1342 0xa84153830d0602 0xc067b480ff0d5a 0x6944498b0d17d9) (w 0xe64301895b0a6e 0x14b434f84bd1c46 0x3fc1808f69054a 0x319c7b7430d8d5a))) (q (q (w 0x5543118125061a 0x36cc037860302fe 0x256c00783990a6e 0x1a7c1418e23097a) (w 0x3da407f86ad054a 0xc040d7888b0a5a 0x15c43948f708603 0xc02186c6970d22)) (q (w 0x2cac2f94301861e 0x116c46c452d8d6a 0x7fc30c495b88be 0x186633e85db0baa) (w 0x3d82219c4330b7d 0x2cae0898115022e 0x12b4259838717dd 0x13925b4c6ed0c22)))) (q (q (q (w 0x17027b4c6b70b1a 0x16927b7c4750aca 0x198a7b9c51f0a4a 0x37127bac21b044a) (w 0x139c7404dc58cf2 0x3dde2c483f49d03 0x46a5bec1cf16f9 0x46e15c82b7007a)) (q (w 0x3de6022804909b9 0x3dee35d83b91661 0x3df6368857d0e21 0xec27bfc9410e25) (w 0xe342574f818ff6 0x15f42bf89b49f07 0x1c1613a87049f0b 0x11b623b846d07e9))) (q (q (w 0x3e1e2d583fb0b4d 0x21427c4c4491369 0x4242674f8b80fa 0x1da43db81c29f1b) (w 0x3e463eb881c9f1f 0x1edc0e04f939e0e 0x9244da4f958ed2 0x3e5e2d58f8718da)) (q (w 0xb1a7ccc0cb0a69 0x33c43478699038e 0x1d743b84cf18e06 0x1da43d54f9b80d2) (w 0x3e7e03e81569f3b 0x3e863df87b30381 0x260a7d1c57f0e2d 0x11643314fa589e2))))) (q (q (q (q (w 0x32442908ecc9f4f 0x15e438b4ecd8d06 0x3c03781569f53 0x3eb66f78a171f57) (w 0xf4a7d7c5c91ba9 0x2cf27d8c449073e 0x65c1bb4b3d9672 0x3ed633f85ea9f67)) (q (w 0x127c35f812909bd 0x1504381887a9f6f 0x103c7944fb98a6e 0x3c067808d9e9e53) (w 0x3eee10a821302f9 0x3de60928f7902a1 0x151a57ec12715f9 0x148c7dec7d3102e))) (q (q (w 0x95c04580aa8a47 0x8945234fbf80e6 0x14f475089b51326 0x3f0617c82f10a8a) (w 0x18bc388841f0cbd 0x12bc14a85dc9f87 0xe7c2664fc5870a 0x6a414b4fc78afe)) (q (w 0x3d8605c8f609f93 0x3f2e2bb85731001 0x296a7e6c21f0c71 0x296e160893d038e) (w 0x28d27e7c9ef0e5d 0x1af47424fd186fe 0x3f428184b89d0b 0x8c1f24fd3872a)))) (q (q (q (w 0xae21cac3950972 0x17ca7eac2730226 0x34c4d14fd7839e 0x20043fa83b09fb3) (w 0x3f7611281c29fb7 0x5627efc127058d 0x361a7f0c1570192 0x37c09f4d878c52)) (q (w 0x33fe67f85ee9fc7 0x30e2309c6131369 0x1c3c15e4fe5873a 0x3fa607e81589fcf) (w 0x3a5a7f5c0ff160d 0x1db47c04fed8226 0xb2c1ce8ad09f03 0x1d7a568c6bd0be6))) (q (q (w 0x53a7f7c2bb0d02 0x4542674ff181ea 0x3fd635a8d9e9fe7 0x5527fbc0ed001d) (w 0x55a7fcc12101da 0x32c0074ffb824e 0x44c518402f805e 0x2b3415b40cb8af2)) (q (w 0x44c614875e9ffb 0x3a0624b8e809fff 0x157c35484971bd5 0x400e4fe84dea003) (w 0x40163d881fb0f75 0xb0a803c2950965 0x20c0a7500984fe 0x403600d81aca017)))))) (q (q (q (q (q (w 0x403e0fd82030bad 0x1f12808c1270581 0x3c74809c2ed05e6 0x405e4958916a02b) (w 0x2a0a80cc68d0585 0xe945a24a838a82 0xeb408b8b76968b 0x406e0c2835e96ef)) (q (w 0x40760d687a90f7d 0x407e366853d0ddd 0x26d202ac0550789 0x1b2c37850218c5a) (w 0x40963058c8ea047 0x11641d28ea709a5 0x409e2bc8da09d4f 0x391a814c38f1ea9))) (q (q (w 0x1da43db502b8656 0x14ec5a1502d9d46 0x245c33e8f3aa05f 0x40ce2bc85a4a063) (w 0x37c5fc503588b2 0x1a7c5e98398a06f 0x40ee07c8152a073 0x40f6307860d1369)) (q (w 0xf1281fc4530cc9 0xe14257404f809e 0x3f52821c0df2083 0x18c5ff50458646) (w 0x412606a8d4ea08f 0xbac14c504b81b6 0x413e085813ca09b 0x36ea828c5411a2d)))) (q (q (q (w 0x2b3c14c4dbb8af2 0x414e3b68494959f 0x175282ac0db1e49 0x28d282bc5db1abe) (w 0x9d414b505981aa 0x15ec3198710a0b7 0x37c1c28bf8a0bb 0x41866578768a0bf)) (q (w 0x33ba831c57d1469 0x1332832c3850a7a 0x419e1d2848f0afa 0x1192834c2771829) (w 0x44c7514c6b98d6 0x41ae2e48caf0996 0x16b2836c3ad1769 0x41be22883db07fe))) (q (q (w 0x16b262cc6a918b1 0x41c622883811956 0x944031805d1931 0x41ce1938cd29933) (w 0x16f283ac2250f89 0x1474377447d88fa 0x4d44a650778d9a 0x14ec6015079923e)) (q (w 0x1bc283dc5a70b56 0x26d283ec6cf05e2 0xe14752507f83ea 0x92c1ac50818b92) (w 0x198c0fc865ea107 0x421e0c28e28a10b 0x16b2844c38107a5 0x9144da508b8a7e))))) (q (q (q (q (w 0xe47f7508d85da 0x57a7f7c1130076 0x1eec3d842d785ae 0x42461fd8664a11f) (w 0x197a849c32306b5 0x425630886ef07f6 0x425e20f842307a5 0x70a84cc60b0cbd)) (q (w 0x184432f508fa11e 0xc9c3e1509b9806 0x2d3c49c509d865a 0x427e6578e9c969f) (w 0x24e2850c4891ebd 0x10941f650a38da6 0x1d2c2b38e0ca14b 0x429e0f982969c1b))) (q (q (w 0x17aa854c0f71ded 0x18a459190ab8cee 0x247c07b8ef8a15b 0x3af607c8ebc9df3) (w 0x26d2339c6730165 0x150c68a50af8ae6 0x42c611486629a2b 0x1d8a859c57307d9)) (q (w 0x6fc5bb50b5822e 0x88411485ea96ef 0x42e607e8154a16f 0x3412609cc130235) (w 0x80c3324d0580ae 0x42f627b8e8ea177 0x2fca85fc1932075 0xe144bb50c1870a)))) (q (q (q (w 0x430e070876292ef 0x4316214841f0cc5 0x3d82863c181179d 0x3f6c26850c9807e) (w 0x433639a8bfca197 0x37243b683ad09a1 0x434628e8ceea19f 0x1f4416a82cf06b1)) (q (w 0x1a0c3748c8ea1a7 0x1f7486982ff035a 0x1da4166900f0f56 0x4d4657835f06c2) (w 0x32ac25542ff8b92 0x148434146e98716 0x43562128980a1a7 0x427a86bc57f099a))) (q (q (w 0x604034509f875a 0x1f5c40e854aa1b3 0x379c410854a903b 0xffc26884cd1b92) (w 0x436e24484ad095e 0x437631f86b51465 0x152a63cc6bd18f1 0x14e440050df87d6)) (q (w 0x13347c385a7083a 0x16b2870c4890b56 0x15dc7e58f1d199e 0x4446e4876321c2) (w 0x41941d850e3830a 0x43963b687fb07da 0x12aa873c6170de1 0x1f42874c3ed0716))))))) (q (q (q (q (q (q (w 0x15941fa50eb85aa 0x1f4a876c5550acb 0x152c86d88170846 0x12b425783ff1bce) (w 0x372478e50db8912 0x12b42cf8577027a 0xb5c06350ef8912 0x1e6c3b68c1904f6)) (q (w 0xffc1c78fef07da 0x12b42578f431bce 0x247c244875f0846 0x3cc479050f18226) (w 0x3cc60cd874b0ace 0x15f4750900f21cd 0x1c0c3648710a1e7 0x43de36786f0a1eb))) (q (q (w 0x1a0a87cc19b1115 0xcac38950fb8bca 0x43fe36b8682a1fb 0x167c880c0170285) (w 0x122425784ad21de 0x3dfc2f382bca1df 0x4416376829ca207 0xb1c35e86b91211)) (q (w 0x30b661682fca20f 0xb34884c2290665 0x442e5118981123a 0x3cc2886c7690fa1) (w 0x42841f64f31862e 0x443e2be857f0d96 0xa72888c1850b59 0x4292889c2f30352)))) (q (q (q (w 0x427438a87170a42 0xe3c8898dc90ed2 0x44408683ff01be 0x4f401d90d8a14b) (w 0x1de46e484d1027e 0x172472d90daa1b3 0xec3b683b104ee 0x37243fa84d1027e)) (q (w 0xffc2bf83ed1002 0xe141c78de7095a 0x396e24480df095e 0xec2873c2f721cd) (w 0x1fd40618c839906 0x10941f688010eda 0x445601f89810d96 0x21ec70bc7351c2d))) (q (q (w 0x445e433887310fa 0x1a0a88cc2291675 0x14847be83b10bc2 0x3dc4f5511b87d6) (w 0x447e17790f6a23b 0x44861c3839f1469 0x448e188874b06f5 0x3ee44ea866f0eb1)) (q (w 0xc74355859b0a6e 0x1a0a7dcc54110f6 0x3324162512585a6 0x7ba893c68f0d92) (w 0xb14894c339067a 0xaa43048ccca257 0x1cd450542a98e02 0x2132666c6d91166))))) (q (q (q (q (w 0x1ccc4ea512d833e 0x197a897c6d910ee 0xfb2898c41d084a 0x1c5421291338da2) (w 0x109440e51358e2e 0x44de38a87170da2 0x1ff289cc6310e2d 0x2b3438890eb084a)) (q (w 0xb3438a50eb8cf6 0x10742d5513b8da6 0x26ae0ca89aaa27b 0x22aa89fc6b90595) (w 0x14f44005141862e 0x159c46a51438a8a 0x416e178905aa28b 0x200a86fc3e721bd))) (q (q (w 0x224a401c52105a6 0x89c04c51478ace 0xadc16c86828133 0x133400e90c8844f) (w 0x4326244891f0956 0x24544548c971179 0x1cd439988fca293 0xdfc1d39120a297)) (q (w 0x453e36d83f4a29b 0x22324d5c5671355 0x31e6399888118f2 0x2312068c16101a1) (w 0x19920b0c7470e92 0x100c84851518802 0x4246862851d103a 0x4546601915107d9)))) (q (q (q (w 0x30fe35c833f187d 0x16fa8a9c74b1201 0x1cd446251558ace 0x454c46751578e6e) (w 0x4540635153a2ae 0x456608a84d0a2af 0x456e651851d0a95 0x457635c833f0e51)) (q (w 0x1e3c211811909a1 0x1224757800707da 0x45728afc0d901c2 0x22a444b88990db2) (w 0x22cc3a388b6a2c3 0x226439b9160a2c7 0x192c79351619152 0x45460b51658d6a))) (q (q (w 0x748a68f80982f 0x45a600983daa2cf 0x81e0d0820706e9 0x1a0a8b5c64907e9) (w 0x9e4113516d84f2 0x199410f863c844f 0x9e4892516f8cbe 0x45c605c8d72a24b)) (q (w 0x21928b6c6cf22d9 0x31ec47e517392c2 0x1d445cc51759166 0x45de12183709733) (w 0x1bda8bcc3290f85 0x45ee5f68b419682 0x9f6530827d1855 0x228446291751201)))))) (q (q (q (q (q (w 0x45f631f88b6a2eb 0x223a8bfd00f05f5 0x196c1ed51818e7e 0x30ae3738c2aa307) (w 0x3f3a8c2c30f06e9 0x458445351878472 0x10647dd8622a2c3 0x5f466e84198e06)) (q (w 0x11ec2378622a313 0x1b644b485bb0df6 0x28da8c5c6ab0e6a 0x8341528fcf0472) (w 0x240413f86b90db2 0x339a8c6c6ab1166 0x1cd436c89690d72 0x106620c817c92d3))) (q (q (w 0xc7436c86ab2311 0x4556284915499cf 0xe2c8c4d0cf07d9 0x358425684ab01ae) (w 0x31ec481518f8912 0x2df28c8c8b5118e 0x7ec0d6519384fe 0x46563058c4f0dee)) (q (w 0xe2c06b91891119 0x39b47779193071e 0x219444188931102 0x3dc42b985770912) (w 0x20bc2eb51898986 0x8a437981ad0cc6 0x16848bf81e1043a 0x19ec33f8279066a)))) (q (q (q (w 0x5043d487e90fbe 0x20041f68ec7057a 0xe2c7ed80410076 0x29f4255918f0ebe) (w 0x219408990ef01ba 0x12242bb85732312 0x10a44ab5189851a 0x43e48c251978846)) (q (w 0x45d444187411846 0x46664499099051a 0x308c8c9917d0e55 0x107c2149198a2fb) (w 0x1224255838b1eae 0x7940e051938ae2 0xeb43b4910d0f6e 0x46662e489570bd6))) (q (q (w 0x794112906d2219 0x433c41f91990c76 0x1a0c6b084ad017a 0x1a0a836c5c90912) (w 0x41b28ccc5c92332 0x2a8c47f506d851a 0x466e611872b0e82 0x189c8cd8aa31199)) (q (w 0x358425680bd2332 0x41b42e484890d06 0x1d048be506d851a 0xa348ba91911106) (w 0x45f65518892a2eb 0xfac293906d22ea 0x219444a85712326 0xabc88c43eba312))))) (q (q (q (q (w 0x1bd430b8c0f0f86 0x1da413c87d922fe 0x17241d686830eba 0x1cfc47e46f58226) (w 0x5fc19191850e82 0x3fbc0208141057a 0xa3444986f521ca 0x35c3af8d610226)) (q (w 0x1224255838b095a 0x149c44a917d1106 0x1d7c1c584231eae 0x46241f588650956) (w 0x66c4d343eb8912 0xa5437b46f5861e 0x41b606f887e981f 0x1224872c865095a))) (q (q (w 0x37c25643eb87d6 0x45d644c886b2233 0x22128bec2531671 0x462644791858c06) (w 0x224a8c8c89320a2 0xe2c7e587a9232a 0x12248c884ab071e 0x2d2c4475191851a)) (q (w 0x45ea8c9c13322e6 0x464c449917b8c16 0x4666069894ca327 0x46461f591912326) (w 0x308c8c9c2731d8d 0x64c7e583790ec6 0x38406c8e6d0716 0x223c134887f1126)))) (q (q (q (w 0x4652736c4892302 0x224c3058c4f181e 0xe3c1c58fcb0f52 0xfac2448e6d0956) (w 0x2212736c94d2322 0x222c583918194fa 0x1224069813322e6 0x220c4a683eb1cda)) (q (w 0x39b68c98eae87d7 0x24a21f5c3eb1129 0x303c5f651918626 0x303e836886497db) (w 0xdd41bd825d1251 0x16e02d83d8a0db 0xf628cac2470311 0x46543df519b806e))) (q (q (w 0x27bc5e451958f3a 0xfa42c1519d8d72 0xc4466c519f87ce 0x459c43f8ec70d56) (w 0x44c25584d1231e 0x1b648ae84891102 0x219406b80d30e6e 0x464c75790e8a2cf)) (q (w 0x12248b380df10d2 0x253439b86d922ba 0x15c41f585770ae6 0x43e4155887ea1d3) (w 0x21ca155c0d30e6e 0x34c15580df1e62 0x15c436184c30946 0xaae1f590e9129a)))))))) (q (q (q (q (q (q (q (w 0x43a625180d31e61 0xaac5898901129a 0xfac2b886c30986 0x24a44d083788557) (w 0x41b418a830522bb 0x46860c991678e6e 0x26828d1c3eb0556 0x28741ba817905c6)) (q (w 0x454c06983170ace 0x3b828d2c9010342 0x20644d089d70dba 0xc4489189a704a6) (w 0xce44d048198d56 0x2f82770c37b06ea 0x3b841828bbf1342 0x2c4c8d284ac97c3))) (q (q (w 0xfac24482ab2346 0xfae2f191248557 0x277a155c2ab1105 0x2c7a891c6ab1742) (w 0x3c828d1c6930502 0x1c043428f270cd2 0x46962e086d90dfe 0x19a40a38e850ca1)) (q (w 0x17042df8701086a 0x19a606f8868828f 0xa1476d51a7912e 0x3b6e35c8a5b03de) (w 0x3a8a736c4891cd9 0x174c14b51a98f0e 0x46b6379867b2357 0x46c617a91af8dee)))) (q (q (q (w 0x13428d9c2f50ded 0x37240a0876d0076 0x46d6244818501ae 0x46228dbc603111d) (w 0x12244498a7d22f6 0xa5a8dcc94d01a6 0x46c444951bb8cf6 0x122425591b910fe)) (q (w 0xfe41f651b18556 0x12ac00e9111236a 0x22da888c94d0912 0xbd48d551b98c06) (w 0x122425582732366 0x46f62848f02a357 0xca48dfc5e50385 0x470626582b90576))) (q (q (w 0x470e17682f30f85 0x22828e2c60310ed 0x246a8e3c87301be 0x47260e3800f1572) (w 0x192c3248f471d6d 0x1b6435a8f2717fa 0x15cc88851cb8e6a 0x336476351118aee)) (q (w 0x336434151cd9f02 0x122418e91cd0b92 0x108c7ab85270d56 0x29f48d88ccd0ebe) (w 0x12b406b80d31ac2 0x444424484ab0716 0x333644a82ab10ca 0x333425680d313d5))))) (q (q (q (q (w 0x43fa666d1b10912 0x305c26891c1064a 0x38c5958005017a 0x46c414686e519b3) (w 0x15dc3fe894d003a 0x3f2c3d987850ae6 0x122415584ab0716 0x35864408ccd0266)) (q (w 0xf9287fc3a709a1 0x462c0418b070b6e 0x34c4458991110a 0x384444245b7873a) (w 0x16dc26881091322 0x15c444a80d30912 0xe141be8d612362 0x176a2dbc94d199a))) (q (q (w 0x16dc2554d618b92 0x1ae48c345b78912 0x83451b8f710db2 0x130c4a680d3054a) (w 0x461e13f86ab0ae2 0xab48c687352245 0x263c7085123a332 0x12242558a7d1782)) (q (w 0x3b5c8918a1b2332 0x33342db82ad230e 0x22922dbd1b10ae2 0x43924c7c87701be) (w 0x188a50dc4890b6e 0x5f4381808f0122 0x11a623480b29783 0x1e143d98e6d19b1)))) (q (q (q (w 0x12247e587fd07da 0x1b941c585730aee 0x122425684ab003a 0x46c450d88810266) (w 0x6548aa4ccd8556 0x22864508a910e6a 0x46f447e90dd11f5 0x13444ab8a918212)) (q (w 0x452c2b884230852 0x172454884d09daf 0x3d5c29386832382 0x2a462b8914b1dae) (w 0x17340e182270f7d 0x197c4ab82450496 0x108c20f8429218a 0x291c11286609daf))) (q (q (w 0xbcc3df8329048a 0x17342e8829705da 0x3b5c7ab85270d06 0x255c0e14ed784e6) (w 0x79411384230852 0x1a0c29386d71eae 0x45148d242278f6e 0x3b5c8a58a9111aa)) (q (w 0x89c2e8829705d6 0x46c4372857114fa 0x20b48cf876301a6 0x464c3b487b71cda) (w 0x12b406c84ab003a 0x220413989f50912 0x228450d8ccd0556 0x12242db84ab0ae2)))))) (q (q (q (q (q (w 0x89e66691b11436 0x43fa450c6270e55 0x89c44a4a1b822e 0x2a4663c888e844f) (w 0x117c63cc1911099 0x3b5e0bf85ad199b 0x221486ec5fd1119 0x457c2448a7d213e)) (q (w 0x25348888573055a 0x1224255887f0716 0x27bc5248f10a1cb 0x12b48e3898f0ace) (w 0x12248a58bfd068a 0x6644274f118d72 0x219c52490c7234a 0x212a87fc7350ace))) (q (q (w 0x46940bf8199179e 0xd1487f80df1492 0x159c39a8bfd0646 0x3c444a680d3238e) (w 0x29248d24f118d72 0x1b944fa914721ff 0x1ae439a8bfd068a 0x3c444a680d31116)) (q (w 0x46c4155857121ca 0x89e44a82270b6e 0x3740a08fef1949 0x22ec43d82ab8226) (w 0x22ac155886a8b6f 0x3c4606e91b48557 0x16dc4b282ab10ca 0x167c2a0851d0a6e)))) (q (q (q (w 0x89c2bb8f1d0a7e 0x16de4b288828557 0x33744268ee5111d 0x1aac36c831d0322) (w 0x34c67385b719bb 0x150429b82ab1126 0x43bc43d42ab844e 0x4446877886aa1cb)) (q (w 0x18f41ad83eb056d 0x1f1432f8279064a 0x1c0c122824b0c12 0x21a4897831d135e) (w 0x1aac4b2911121de 0x14dc24490e50db2 0x3c742cf859d0a82 0x14742bb87fd107a))) (q (q (w 0x339a1f5c2270a7e 0x224c2db80f719ba 0x150429b82ab07d6 0x73416142ab844e) (w 0x2a6c0d789ef001e 0x9fc18e8a5914ba 0x224c1f5c6ab0d72 0x224a52cc2270a82)) (q (w 0x296415550e5a23a 0x219456b88808557 0x151428e8f570846 0x1bb43304a59844e) (w 0x296652c8892a223 0x37406b90cf0c79 0x42442578807043e 0xffc413882d0cbe))))) (q (q (q (q (w 0x108c40e858307f6 0x1c0c8a58ad70c12 0x122418e89d5222e 0xaac113851d0a6e) (w 0x220435586d90dca 0x224a52cc2ab14b2 0x2c1c46e45b78b6e 0xf6c673911791fe)) (q (w 0x12bc0698cd90026 0x20543c187b50b6e 0xfec1ff8823104e 0x12247ab85830a8a) (w 0x4cc113851d0a6e 0x296415589f51102 0x15c7b188848b6f 0x3dc77b8b07029e))) (q (q (w 0x27d436184c30946 0x16dc2118e9d0212 0xd6a2dbca590556 0xaac445478385de) (w 0x6e42f7888c94b3 0x3a7408482c71d0a 0x14747ab84230852 0x9fc35c82270a8a)) (q (w 0x3a764f78d5a99b3 0xd144f78ab91389 0x16dc1558cd8938b 0xb0c08f91c88557) (w 0x1ae413f89c50592 0x3dc0ca8db101ee 0x280e0e68a0299b3 0x5524b4c9691125)))) (q (q (q (w 0x25a27b1c0830a12 0x89c29b8a590556 0x3d5a155c5b70ae2 0x89c28e85410a8a) (w 0x21fa2dbcad70846 0xc4c8ae42ab8556 0x25a63a0906d0606 0x50252cc73521fd)) (q (w 0x51c52c405980b2 0x3adc3468f271492 0x1cd436c8729068a 0x150444541478d72) (w 0x48c4e850ff844e 0x305c16b915693a3 0xa6c257801f0ec6 0x12248c982731cda))) (q (q (w 0xa3460742d78f36 0x448c8778864a247 0x220a877c88b0556 0xd8e4ce889306c6) (w 0xcda84fd09f1521 0xd8433182cd0452 0x427c19bc24d179e 0x44be0c88893109a)) (q (w 0x1a3432f8a491359 0x1cbc16186270c96 0x42328a3c6d90d72 0x27bc1af835b03e2) (w 0x73c8a3908d8646 0x4248058884a28f 0x22341d684d107a6 0x44bc449909f228e))))))) (q (q (q (q (q (q (w 0x167c2ce848906c6 0x3abc44084a90fd2 0x14fc40082d701a6 0x43bc28e85771e3a) (w 0x89c29b82ab21fe 0xbb4766500b8ae2 0x17243b182770532 0x2202766c4af071e)) (q (w 0x3c7429f880105ae 0xaac113851d0aee 0x2a467668a90a297 0x644897884d066e) (w 0x1fa42cf859d0912 0x452c44983632016 0x3c7429f880105ae 0x89c28e82ab0aee))) (q (q (w 0x44be2b890ff21de 0x2a448a38ecd1119 0xd8c44984892016 0x14fc40082d721fe) (w 0x15dc78e851d0556 0x89c29b859d0b3e 0x45562b890ef2296 0x223403f83ad1611)) (q (w 0x427c19b9147109a 0x130c251912f22aa 0x167429b86c30912 0x224c1b187e90b3e) (w 0x14fc40082d72296 0x147415585771e3a 0x15c487f90ef044e 0x27448468a9080ff)))) (q (q (q (w 0x3a407a800f006a 0x167c244889300fe 0xb5c8a583632016 0x15dc78e853f1002) (w 0x43fc87782270a3a 0x1fe44582ab0ae2 0xffc4168eaf095d 0xcde28e8f570b06)) (q (w 0x437c41082d71035 0x12248c9851d066e 0x2a460cd888286c7 0x2a44584c9691105) (w 0x174c378500b80fe 0x423614c829d0cf6 0x219484fc0df206e 0x402e155900b05ea))) (q (q (w 0x9d405381f505f9 0xa743ef87a3031e 0x6441081430536 0x10ac86f8017003e) (w 0x419b84af083e 0x89c24480df21b6 0x1e8e03f859b0556 0x1ebc3b381c50455)) (q (w 0x17a41ab835305e6 0x10ac214881704ea 0xa6c415829d0846 0x440e854b0286) (w 0x436c1ff8017003e 0x219406f84af0f46 0x89c28e84892016 0x10ae03f859b0556))))) (q (q (q (q (w 0x220a3d1c19b12d1 0x27d458447af987e 0x3a3c45f4b098b36 0x2c24215498d931a) (w 0x166c4fa4b0980fe 0x46f484b88ac9d1f 0x12ba805c0d30952 0x424805908da11a)) (q (w 0x12247ab842309a2 0x10ac747859b0a3a 0xbd4113854500fe 0xcda805cb090556) (w 0x425c1ed83d30076 0x29648b288b4866f 0x12bc1e980d3074a 0x142422388ad152a))) (q (q (w 0x22ec39a85bf0b82 0x14dc2b884892016 0x89c03f842b1d1e 0x46f484b888494b3) (w 0x2232805c0d30952 0x9c433f8e850bd2 0x1344084900b0532 0x12247ab84230852)) (q (w 0x10ac747859b0a3a 0x89c2a28a5900fe 0x2c2658482ab05ea 0x296458481471125) (w 0x10ac74785370ae2 0x22ea0a3c22700fe 0xcda215c8ab22ce 0x14747ab841f070a)))) (q (q (q (w 0x42474888850a8a 0x14747ab842309a2 0x6542a284890b36 0xaac0a385b710ca) (w 0x32ea19bc07f044e 0x7cc05345b79972 0x46fc34141fd83fa 0x89c19b836294b3)) (q (w 0xaac0a3807f0b36 0x1724751407f912a 0x89e0cd8be0828f 0xc7415286991781) (w 0x42448f42ab8d56 0xd8e8b38882866f 0x7401f90791ae5 0x2e425584cd0b4e))) (q (q (w 0x2c26244891f129a 0x224c4b283eb1155 0x19425e0c5410a6e 0x1a34129826916fa) (w 0x367c4ac8373087e 0x1ae419f8737062e 0x458444b8899114e 0x2c242a085371782)) (q (w 0xfae1f58868912f 0x3c446e49101095d 0xfac43d4bc18912 0x107478e43eb90ce) (w 0x6146cfcbc10b56 0x225c48f84cd07d6 0x1fc2448b090a82 0x225e12e8db687d7)))))) (q (q (q (q (q (w 0x42419f8b0994b6 0x344c48f91a702fe 0x3b6a6dbc28d1dde 0xcfc1b9825304ba) (w 0xc5419b8a5a9d1f 0xcfc36c87371d1e 0x4464261886910f6 0xa3424491751b6e)) (q (w 0x1cdc18b8e8e9b6f 0x21a4435887b0db2 0x1fec76485aa9d1f 0x50c00b8dc91eaa) (w 0x1334088912102fe 0x2c2276dc10d0912 0x3b6c21588831846 0x37c48f8109095e))) (q (q (w 0x14e424484c31d1e 0xfac6db853f0a82 0x3d54463442b80fe 0x22fc24485fd071e) (w 0x36de07091709613 0x133401f8eef1506 0x2532747c91f0912 0x1224266803f1b6e)) (q (w 0x3b347ed4edb923e 0x3abc4c583cb1e23 0x16ac870841d1e3a 0x14fc29c8489099a) (w 0x133401f8edb1d56 0x10ac747891f0912 0x44624c5c07f07d6 0x13344c581851b3e)))) (q (q (q (w 0x12241f5842b123e 0x44c48f43eb80fe 0x12b24c5c8650857 0x3a3e2448d9fa192) (w 0xfae03f898b07d5 0xcfc1348f0106e5 0x1ec40a3500b8d72 0x432621d8724a0f3)) (q (w 0x34c2d3817f1ded 0x1b0c26184a3129a 0x27bc52d50db8b36 0x247c08490da94b7) (w 0x296c0c98896a1b7 0x4248d088bb067e 0x18741b64897923e 0x32a665488c921df))) (q (q (w 0x6442d5845f10a5 0x82c0ef485382fe 0xb1c34687030422 0x3d4074800f039a) (w 0x54a105c31f029e 0x20c007850f01d2 0x214c105807900de 0x247c0848a5b1952)) (q (w 0x166c36184c30946 0x233445586b90db2 0x436c29b8541112e 0x174440186828417) (w 0x12bc00f88038eda 0x34c429c9a31552 0x225e1398083029e 0x32a61cf83851e55))))) (q (q (q (q (w 0x42a4453889711ba 0x45c8d08193099a 0x128c48f8109022a 0x166c36184890986) (w 0xfac10590db0a82 0x191433a420b80fe 0x32a62448ca8912f 0x220a429c27310a5)) (q (w 0x3c94401420b8416 0x200e257829b0532 0x183c0d4824b0409 0x1a0c36a87bf05e6) (w 0x118c6a585c9010e 0x3e041f682730ef6 0xf2c76d87631022 0x7475783f9083a))) (q (q (w 0x12ac74781870172 0xfc2d3894d0b4a 0x21e48f8489099a 0x42a2102c73321dd) (w 0x21fc2cd86c319ba 0x150425188930986 0x42409980870a6e 0xfac105807f123e)) (q (w 0xd540e18a468dab 0x224a1aac663048a 0x1fc10580870a82 0x36da3bdc3eb0266) (w 0x3a3e2668cdd807e 0x46e44564edb8912 0x296c102888e9e57 0x2922795c1091e56)))) (q (q (q (w 0x24405a817d04aa 0x17dc44650db88e6 0x1f40a850ef911e 0x61c877850f10aa) (w 0x3c74870891902fe 0x34c0708eaf0ec6 0x128c795811510a6 0x4242cd86c30986)) (q (w 0xfc65485410a6e 0x1b5424484cd123e 0x4cc03f820b010e 0x20023bdc77b07d6) (w 0x198c2128fdb1d9a 0xfc2d18ebf06ae 0x12bc29f85410a72 0x107478890e09d9b))) (q (q (w 0x3b3424484cd0b56 0x14fc2a085391db6 0x133448f803f1952 0x4cc04386d50912) (w 0x1fc105877b07d6 0x246421283549953 0x3c7460190e10f62 0x38475787630ec2)) (q (w 0x1dec654811510a6 0x247c01f85410a72 0x21c36a8489099a 0xfac099807f0416) (w 0x6d452989c48417 0x296c16482c7039a 0x42444086b904fe 0x262c43f807f123e)))))))))) (q (q (q (q (q (q (w 0x4cc6cf435580fe 0x27d485443eb8912 0x1b5636184c30946 0xe943bdc5f91169) (w 0x3e2a429cf63115a 0x65445b814f08ba 0x3364456885307b6 0x12a47b080131ec6)) (q (w 0x42401f813301a6 0x3d8c66c8a9490a7 0x280e13f8a0294a7 0x214c25780f714a5) (w 0x2232429c1090912 0x22141d28a538bf2 0x2d940848f63111e 0x4cc2548f610036))) (q (q (w 0x44844424ca9807e 0x12247b18ca9095e 0x14f42a2803f0212 0x1b5407b8853022a) (w 0x247c24484cd0212 0x24321f5c87f07d6 0x77a36ac7350e7a 0x32a633288538486)) (q (w 0xfac4458e171125 0x21fc03f820b06aa 0xfae17a909e86ab 0x3bda66cc20b1115) (w 0x4cc6db4d9f9452 0x3b36244908c9c2f 0x46ac14b8ebf0b6d 0xbd47668e1704e6)))) (q (q (q (w 0x16de01f81330912 0x3f22401c8030959 0x1140ef4e1785e6 0x220c87c89689db7) (w 0x3b324b4ccd90416 0xfc17a83eb1b6e 0xfc06f8db69d9b 0x247c2448f11899a)) (q (w 0x2232795c35500fe 0x189c0dc81cf0bd6 0x1ae44f78d8d0596 0x19827b0c67f04e2) (w 0x1da43e182450c5a 0x223c898838f1f02 0x9d47b0861d03e2 0xe1430484af1006))) (q (q (w 0x424449873506da 0x12bc2668ecd007e 0x43424484ad0a6e 0x3cac4328881123e) (w 0x1fc1aa8cd912d2 0x3a121b6c07f1316 0x158c8b54803850e 0x62e053818a9d9b)) (q (w 0xfd266ec13319b9 0xb8c7714f2b88ee 0x29240f781791e42 0x1f0c1928a469ec3) (w 0x18747904f8b8386 0x8645248f610e02 0x9cc4468e171f16 0x22141d285670e6a))))) (q (q (q (q (w 0x1d843d887691126 0x46f406c803f01c2 0x27d406981090b6e 0x336424484cd19ba) (w 0xd5403f8969123e 0x22121aac36d0416 0x23722dbc1091d22 0xe142db49699d22)) (q (w 0x247c4fa8489095e 0x82c66c836d00fe 0x2efa03fc89506aa 0x3c72105cee1045a) (w 0x8b60c285a71782 0xd7a1aac27f1d09 0x70a1b6c329048a 0x3d7460b85b78442))) (q (q (w 0x372420e83ec9783 0x3742d58c1d1f0e 0x219466cc579026a 0x1fc5208579123e) (w 0x40a445a4cdd8912 0x3d8624488690bfa 0x17240d286090bad 0x1aac64e8f1b19e2)) (q (w 0xc3c1aa887b10ea 0x10340ed83e499e3 0x272c38187490c46 0x224c3558c9d1e36) (w 0xc3c7b0827f224e 0xdf448f810900fe 0x3274584886a993b 0x130c2cd8513110a)))) (q (q (q (w 0xfc1ce84a30d86 0x3bbc2bc891f1482 0x14e429b84af07fe 0x1fc2448cdd095a) (w 0x21ac67888688a27 0x144c7e383871b96 0x3bbc2bc891f0212 0x14e429b84af07fe)) (q (w 0x1fc2448cdd095a 0x1a644d4451390fe 0xa9415581af012a 0x246c35582a102fa) (w 0x15e44c585128557 0x320417d451380fe 0x298451186170b9a 0x3a17dc6cb0956))) (q (q (w 0x254c0d7912b019e 0xc3c48d81790542 0x220417d853704fe 0x20043ee8763006a) (w 0x15fc2be84890ffa 0x37406b80d32142 0x144c365886521f2 0x372488742fb80fe)) (q (w 0xbee17d88829353 0x10433f90f30579 0x35c06e876d1d8e 0x122443281130ebe) (w 0x42842bf82fb221e 0x3f6a17dc07f0d96 0xe1401a888f204a 0x33c445800f1732)))))) (q (q (q (q (w 0x6bc440827f2256 0x254c48d8179034a 0x15fc2be830f0542 0x2c2603f86cb2142) (w 0x172472382cd22fd 0x220413f912a9903 0x254c26881af0212 0x14dc1878b090542)) (q (w 0x43e424484af095a 0x32044d490ca9613 0xe3c01a888f16ba 0x222c0078b99070a) (w 0x122407781011102 0x42842bf87fd0fba 0x1fc87c857d0d96 0x122425788651612))) (q (q (w 0x2192584c2fb0a26 0x220c17d8b0921e2 0x2c26064800e85f7 0x206217dc2fb10fd) (w 0x21cc43d88198e96 0x22cc64b88fe9733 0x32766c588929903 0x222c66ec8191125)) (q (w 0x144c17d8cf1a1f2 0x296217dc87f1106 0xae415d870d0662 0x1f8c8a1910a94b3) (w 0x2e443280dd0ec6 0x1c44212891f007e 0x122403f84cd0d96 0x43e464e4d8b9316)))) (q (q (w 0x2e62640c0d31902 0x362c640842b22e6 0x30aa5ccc2fb0a26 0xb5689d90f705aa) (w 0x453434185e11fb5 0x1ff43f391089857 0x12242668711084a 0x4541588c2a9903)) (w 0xfc21282d51902 0x14f425784cd0e22 0x24744a6891f0a8a 0xac603f84890d96)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,66498889919009148279898245),(23,108312298430598),(35,74356907723996135383269511),(39,1035941177416278159),(42,1035941177416278183),(44,144128933447737351),(45,360328107061813255),(56,7969898763983680381063),(58,9799082121),(59,7674750854956036792453),(63,69277353435221),(67,29319919527919615061008408),(76,1216014784571498502),(82,5476443726140886613743508215889926),(87,515045322516465967765447049350),(101,4685909891719199383577),(104,5152252032179510946872818144542867),(115,3099287203109908037636),(141,84023517582450822507331602),(163,1324114919993819142),(176,1157564208629153856),(177,1126021967399051411),(197,5841571674519511303465231395684360),(218,12148121733),(229,127006076666023),(233,1040435979809603759),(243,220455974060076),(254,2951681734118866010120),(258,77078356138422375678320790),(259,633902377437019264621860823188),(261,9445872482560169476246),(262,1098977826827509908),(273,30239925592079),(275,1153060607928836279),(278,240188780588241034795139932183),(284,1108016912255041711),(299,106115355779217),(301,72845455265533976401526924),(311,8855301951524280041616),(318,556723056312691697399927069420759676256274),(324,626472017819337755739647475859),(336,103366241058964),(340,77380587498732848476749892),(341,76473413518675960147476628),(344,37783396398409198854471700),(352,104465886920854),(356,1107989974220185750),(362,314474552378756312693436047419),(363,123627312175762159421546549),(371,9445881518899099820187),(381,45943645685311545411108916),(383,140209961076873779814015655934408681209860),(384,1008923427472842905),(390,9445696852070775922783),(400,9298023808193998979227),(411,83019436843093),(420,9371810785588281720979),(426,127005875413142),(433,140204712394816),(438,508942495712141344),(458,66498890031625530464845957),(475,1040445326731427912),(501,562996687028002841),(502,224306412503116),(521,109964384379012),(524,626473226745220426262102933652),(531,69824827482127),(533,423386199433338905),(534,1153054008711561404),(535,38387453479846891496267846),(537,9445746396616225054880),(564,62569327548896196110172296),(566,123709689569425),(574,68010268698602296885641361),(586,15052948535398095282194),(592,572008835561537558),(594,4501446957881608413234),(602,72544293892951421138469045),(604,990910679573102740),(608,77380587570808037050065044),(622,999917878962077846),(625,1013428127551529110),(643,1148554810553540809),(646,977347095474798616),(649,45943645694318744665849908),(657,3542193743102302847003),(662,77077544414117043620905126),(665,122608030015634),(690,123709890969806),(706,12913288357382778961998),(731,1324114369768120326),(777,309519165997544756920166334510),(780,13429788193592569331780),(820,6715299436706505596949),(821,9408979023553701093557),(825,77682376033604957558128776),(874,1157565307067269232),(875,14905536733288342437946),(880,140204578291884),(881,74357940935341591244529842),(884,53881774686285),(890,1153054010859069621),(896,1153060608667254972),(898,382838957635182617),(917,1153061708313116862),(918,1135017065582338117),(942,213856219611140),(943,391858252256043033),(944,216055242866692),(945,218254266122244),(946,563009333223923732),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,7748447747163028619411),(954,3252489),(955,3318025),(956,3350793),(957,132503365795894),(959,3318031),(961,562985691710447648),(962,3252501),(963,56631425687559),(964,3350805),(966,3252503),(968,139104663568468),(969,3350807),(970,3219739),(972,3318043),(973,3350811),(976,3318049),(977,17114603713),(979,3219749),(980,3252517),(982,3350821),(983,1148557008100057152),(985,3252519),(986,3285287),(988,3350823),(989,216057927548972),(990,14646976032994075500562),(991,217707194990636),(992,14499402080404399087634),(993,222105241501740),(994,224854020571180),(999,3350833),(1000,14905230450026009223186),(1001,213861052039244),(1002,216060075294796),(1003,220458121805900),(1005,14757953740509901439020),(1007,3350845),(1012,3350847),(1013,1121499673590669445),(1016,3187015),(1018,3252551),(1019,3285319),(1020,3318087),(1022,222657145061452),(1023,27204004159657838140555282),(1024,217709342736460),(1025,127005875159187),(1026,3219805),(1027,3285359),(1030,3285329),(1031,3318097),(1033,3318109),(1034,3318111),(1036,1139534413736353952),(1038,4575224926977527496780),(1039,1040435979809554582),(1044,1139531116745236680),(1045,54429382639636),(1047,37480832969667857997201452),(1049,307042983687456031321362907180),(1052,140202833862860),(1053,959377234770149510),(1056,18135842856281024290144260),(1057,6752183940748373975134),(1058,77380587633871627382128813),(1059,77380587633871627583455436),(1060,77380587588822435559547028),(1065,91270472073265),(1099,77380661380311125580972207),(1102,84122639433780),(1104,1153061707239112815),(1105,8855473082259450224692),(1163,463922444504809545),(1164,463924093772251215),(1165,12617949317),(1166,69827377741886),(1167,51682885672982),(1168,779213455983067284),(1169,68725181653069),(1170,59379332751396),(1171,563012081533132836),(1172,140200686117036),(1173,69825297276990),(1174,77077323026176458423279776),(1175,382838957366747161),(1176,9408812373322977894598),(1177,382835107532316694),(1178,77380587588825184338616468),(1179,391843406298685460),(1180,572024230469492798),(1181,1153061708313116883),(1182,1148518522240204950),(1183,8117549265121833009292),(1184,67624126308374),(1185,51682885394454),(1186,117107988676740),(1187,34088551882774),(1188,1148557009912430812),(1189,9445881522748330311893),(1190,50583374045204),(1191,9408852906269715611798),(1192,99516071190662),(1193,135802303979668),(1194,1157562001754161216),(1195,7382818886),(1196,9408979022452780179644),(1197,1080973868241920017),(1198,1157562001888608320),(1199,192970331111500),(1200,106113677860960),(1201,9445881522748867182780),(1202,1148557007965921461),(1203,77077323035185857238147232),(1204,76170628391214870390865992),(1205,977365238222078024),(1206,123705863905344),(1207,54432134520902),(1208,1157494381789249600),(1209,136901412061238),(1210,100063611781174),(1211,46734814814244),(1212,2039880),(1213,983112),(1214,8006751703236677795904),(1215,8523364151435908554902),(1216,69827377872990),(1217,1139547611433017560),(1218,572017632124526614),(1219,968384434159108228),(1220,73752777004220180550230217),(1221,684598826245988407),(1222,58034342988739000245223488),(1223,8855247886883912065045),(1224,119307280056392),(1225,69827377872958),(1226,9445881522748867313852),(1227,572024229194113079),(1228,572025878461554743),(1229,9408979022453115945148),(1230,10805780544),(1231,972861642218995776),(1232,12953534641),(1233,30240126828564),(1234,8117540287063462060180),(1235,1153054008711544992),(1236,314474552415622780889405251588),(1237,9445872508951267451033),(1238,9335178535359059820653),(1239,5132068673494926788620288161873952),(1240,139104663273524),(1241,9371635122109512581172),(1242,3320765255823988736044),(1243,1148550412171165868),(1244,1153058410180911319),(1245,118209782366343),(1246,1153058410180837559),(1247,134153036538003),(1248,1098995419684708499),(1249,117110136283270),(1250,1148522920622334100),(1251,1107986125593690175),(1252,9335178524913699397813),(1253,9445872513898734166197),(1254,990910129817165977),(1255,563012080727760913),(1256,104465886814343),(1257,4563820580),(1258,1153060609606779061),(1259,77380587606836832189685934),(1260,572019281996005438),(1261,1139529467276443796),(1262,14832804046),(1263,1098981675453816980),(1264,105015844151461),(1265,9445872508950931939516),(1266,1153060609002676412),(1267,972894631259349139),(1268,100617327526020),(1269,139100503318676),(1270,104465886994582),(1271,140200551833772),(1272,604181237950540163048856125588),(1273,88520954478656),(1274,10805780576),(1275,1153060607593250925),(1276,1139543209829433504),(1277,69825498669118),(1278,116010759012502),(1279,1139534415481462938),(1280,77380587521269540660576461),(1281,1148518522441351303),(1282,139103053660364),(1283,46733808001044),(1284,1148554810553467073),(1285,1153060609606820021),(1286,73752518749803148616515732),(1287,968358042658717828),(1288,118207768879236),(1289,968374537145335958),(1290,824242854582861956),(1291,100615582834820),(1292,572010484829126688),(1293,391858252457369607),(1294,1153060605781213337),(1295,68727060791356),(1296,972894631259349140),(1297,69827377725500),(1298,571992890495352870),(1299,84122639843460),(1300,10268876934),(1301,972865490711019653),(1302,201766424133708),(1303,33854018585810625662386222),(1304,572008834085085206),(1305,9445881522749001547998),(1306,3320765255821304053764),(1307,139100905971886),(1308,9002970490152766570589),(1309,32989040255012),(1310,563012083076530212),(1311,1121496924677243028),(1312,572010484829143110),(1313,571992890495336480),(1314,463901001477644326),(1315,34088551882790),(1316,16980091054),(1317,16980353230),(1318,13825794191),(1319,7248437316),(1320,59379802611780),(1321,1974374),(1322,12147925126),(1323,75566866777478066511241399),(1324,5963342888958583392891660990070790),(1325,140200014872726),(1326,139100503318661),(1327,51682885673030),(1328,69827377856604),(1329,571992890495377446),(1330,1153054008711504032),(1331,16712114228),(1332,900825484295184448),(1333,4685909894469454929945),(1334,9445602264932790042685),(1335,1080963974516547638),(1336,508960090381426720),(1337,4685909891719534927897),(1338,563017031214440493),(1339,38388007008284184792236081),(1340,83015275585544),(1341,508960090515251217),(1342,50583239802953),(1343,130300517498972),(1344,4612068860133533720601),(1345,4612122914324849532953),(1346,4686035998007666155573),(1347,2140029502323630850052),(1348,563009333559468052),(1349,508960090381033489),(1350,414377898519330836),(1351,1080973870121197640),(1352,15100813376),(1353,201764276387884),(1354,900819986737045558),(1355,563017029805252677),(1356,29622003345804342560407588),(1357,1098981675453816996),(1358,99517815898244),(1359,131404458352762),(1360,382836208453320729),(1361,68727664943196),(1362,869299194304921745),(1363,67623992074260),(1364,32989040254996),(1365,562985691240636436),(1366,50583239729172),(1367,508960089106333764),(1368,9408965512754617892927),(1369,563012082338537492),(1370,8255275076),(1371,106115557138606),(1372,12685058222),(1373,68725651431484),(1374,563000536661000252),(1375,105559626096665),(1376,4169401060404647960601),(1377,46734613487686),(1378,864796144030826669),(1379,8486403092793753395252),(1380,382835108740366361),(1381,900799097895395409),(1382,69825297104947),(1383,58337681351875366213795860),(1384,4827785482278566801817606686490711),(1385,69827377897564),(1386,4612122915425703338009),(1387,391859901523484697),(1388,81915763957782),(1389,9445881522749001547966),(1390,314473646348514927369418973228),(1391,30240126844950),(1392,139103053717710),(1393,117112149426308),(1394,391851654179504150),(1395,391851654179504153),(1396,238708374114467845),(1397,7674638263316085088398),(1398,563000534983155732),(1399,572010485164728352),(1400,1040437078246555702),(1401,4868332964281059952611038222991496),(1402,936832844864536709),(1403,1139529467276443801),(1404,1143983031003390005),(1405,33854018585804027250196524),(1406,8191327264458348617881),(1407,563017031214342189),(1408,4649007398023202455628),(1409,53199193175658590463164552),(1410,84122438541446),(1411,1013420427815624852),(1412,83023128215684),(1413,79172421034033),(1414,16107151469),(1415,131954817900625),(1416,508960090515800137),(1417,139644487065687),(1418,562985691106377760),(1419,9002984003701568995476),(1420,60480052420678),(1421,495452589698629654),(1422,9445881489759759761553),(1423,633902378470275642222282490038),(1424,508946894765105169),(1425,572024230469492830),(1426,1153058410315129045),(1427,139650863194285),(1428,117657945956485),(1429,3209981195393813356548),(1430,1121530462735098049),(1431,74357239914028594649227462),(1432,9076811514592278274246),(1433,972895730301067411),(1434,968374535333134468),(1435,9408965501208202059959),(1436,12953559214),(1437,7382818854),(1438,1153045212618424494),(1439,1107994922022486151),(1440,6678387956154433765413),(1441,38387490413869084560539692),(1442,463922444504735782),(1443,69826572509222),(1444,73752444805181622010978437),(1445,1148550409084117152),(1446,1153027619761291424),(1447,4685981961960171290686),(1448,77379554481080115515695264),(1449,77380587521266241387438240),(1450,9445872479811256090692),(1451,77380144799408473029337248),(1452,9445746396066469306528),(1453,972888031169290373),(1454,68727664943164),(1455,9076870067985174544455),(1456,69822476669742844266422359),(1457,105011884302430),(1458,68727060594724),(1459,103366241058969),(1460,2535581007851702181247616450461702),(1461,9445602264932722991264),(1462,1130537659506532500),(1463,140754468642997),(1464,77380587354613805667205188),(1465,77380107959956922592362656),(1466,1139543209829392544),(1467,56630687752199),(1468,463922444504735766),(1469,1139534413736370321),(1470,1148544911525994674),(1471,9076811516241478590614),(1472,103366240837765),(1473,103366240018453),(1474,8855473099851636269140),(1475,8855401035659521876039),(1476,463918595878494230),(1477,9187437930889862357145),(1478,124807187701924),(1479,508946894630821896),(1480,968391031027835033),(1481,77380661420849018577494191),(1482,77380587521266241387331744),(1483,8302021240249378193558),(1484,3914953233742639348762980452302869),(1485,1040432131183132807),(1486,38085295888482371839295534),(1487,628947897897755379059177734292),(1488,9445881522745175892149),(1489,1107986125795221654),(1490,9335183005420965167254),(1491,117659959222405),(1492,100615380787239),(1493,14647138180724011745284),(1494,572019282331623472),(1495,1107986125593821247),(1496,508966136420106257),(1497,1148518522441531542),(1498,6912786470),(1499,56630687899686),(1500,9076653868811560345735),(1501,1139534415213011092),(1502,1148555909729329329),(1503,139101174472878),(1504,10847144930335655092230),(1505,9445881518900173586611),(1506,73752444949314401467441285),(1507,77380661420849021329326279),(1508,77380661402831873436532908),(1509,1121499673590669476),(1510,1121500773102297223),(1511,508942496181780497),(1512,824242854582960260),(1513,117110136520837),(1514,1098978926540259461),(1515,1139511323186593925),(1516,100616522317956),(1517,9408924968811891458255),(1518,42540427933790804778730343865813475538),(1519,9445881489758954578080),(1520,1153060605781270688),(1521,9003002017000365129797),(1522,131400163344446),(1523,9261305965378909757502),(1524,1098981675319574661),(1525,14315051745353585434628),(1526,563009333223661589),(1527,3136320334185749331972),(1528,508960089106317320),(1529,846776241922678852),(1530,131957301944485),(1531,9445872512250808860853),(1532,382843355748802580),(1533,140754200223957),(1534,9445881522749001416894),(1535,1787959290313760772),(1536,869298093987987519),(1537,1837530776884428881),(1538,1837530777689735246),(1539,4685972948162437439538),(1540,155037179535383),(1541,62129789599821),(1542,9445881521099733065823),(1543,98966247743509),(1544,4685972947612547407904),(1545,212944427136656475319624056836),(1546,3173083187703512612868),(1547,47832917008403),(1548,34088551653395),(1549,53332421550148),(1550,572010485097603104),(1551,633902378470248625024578281678),(1552,549484239146860581),(1553,106115690905654),(1554,131957301944492),(1555,1148540514956067020),(1556,45633893752854),(1558,4575080794195117850668),(1559,4575067281746565644332),(1560,1139529467276443829),(1561,77380587633871627382005948),(1562,9408812373322977894601),(1563,1139528917520589001),(1564,69826572509254),(1565,508950742988881957),(1566,69822679752751),(1567,1148557008100139191),(1568,123617351082568498106777646),(1569,508960090381459488),(1570,572019282331623504),(1571,12953329680),(1572,563003285440167968),(1573,69827377897532),(1574,2361457992901419450412),(1575,563012082338537508),(1576,4648867771589467684908),(1577,4648867771589669011500),(1578,13423386765),(1579,66498779337645890406359200),(1580,9335043411426850447508),(1581,990910129817329845),(1582,68725651243067),(1583,9408965508355497582782),(1584,118209782145156),(1585,69827176046639),(1586,69825296998447),(1587,9408979022453853921468),(1588,37480832969669508069965873),(1589,33853465129440271045066768),(1590,33853243727977340482420752),(1591,1040453574143418569),(1592,69825297129531),(1593,25390246441303524251942918),(1594,9076798001594171465878),(1595,9408979023553701462238),(1596,10805780496),(1597,9408924967160811806901),(1598,167681563672652),(1599,30239858483222),(1601,807173780877183533870542635014),(1602,563000535318634528),(1603,8389304397),(1604,68725651284027),(1605,8389271629),(1606,6912614447),(1607,7248601124),(1608,3394583758413179699204),(1609,463924644064911433),(1610,463924644199129120),(1611,1139516820879220884),(1612,2271810629665761341908344792809481),(1613,7248601156),(1615,12396716470724299653136),(1616,9482446177196128600118),(1617,6241755172),(1618,2515249074903823188992562502352900),(1619,77380587498735597255950484),(1620,6125057697584834773072),(1621,53882311516228),(1622,134702322122836),(1623,6912401415),(1624,9003002018100078477460),(1625,9445872513900345000045),(1626,572024229395554336),(1627,572025876515348512),(1628,4612176961919565316133),(1629,68726725050428),(1630,108312969494662),(1631,216060074876946),(1632,436889300592959505),(1633,5172638446277990141194655717916862),(1634,1040449725718405270),(1635,990910129817288885),(1636,105011884277854),(1637,972895727079120967),(1638,725163660230271057),(1639,5704917069),(1640,572024229395554366),(1641,69826370846779),(1642,77380661434359820882550991),(1643,140204712829121),(1644,314466089639728558409993347093),(1645,9408979022454189686972),(1646,1013416031178457212),(1647,20771662115917615945649282286008549382),(1648,571992890025566240),(1649,14757962747159199006766),(1650,7969961829224622252167),(1651,9408979009256023130260),(1652,9408979020803646873781),(1653,9076798001594171441302),(1654,314465183056012789434441646124),(1655,50583642480708),(1656,106115019800672),(1657,9408947495606255362220),(1658,40136872099845),(1659,117110941868213),(1660,1837518131225501765),(1661,34088820334614),(1662,131400163344478),(1663,67103352950408152362049574),(1664,73752444949314404957192324),(1665,972894630923640979),(1666,108311089848390),(1667,1824027674583752780),(1668,1783495277937418316),(1669,1121517267924459668),(1670,1148557009912430780),(1671,68727060693040),(1672,77078245480477032680317118),(1673,563003286044188704),(1674,563003284902903825),(1675,815220258205507657),(1676,1130537659036631188),(1677,1153027620096835729),(1678,9076798001593969074199),(1679,9297978721614351212598),(1680,68727060594748),(1681,563012082338537540),(1682,106115020128404),(1683,981902929958609095),(1684,68726725247067),(1685,633902378359595187678180262094),(1686,9408979025203169960124),(1687,65289669010057028514799751),(1688,126452360945775),(1689,8523395679932774531204),(1690,8117490733720645304465),(1691,9445881522748665798861),(1692,117110136520878),(1693,15053002578593220976646),(1694,277325772508900886745327173648),(1695,436892599463739424),(1696,463906499908198432),(1697,68726054035529),(1698,130305551278212),(1699,56631224819785),(1700,12027664488512367419431),(1701,463906499438460975),(1702,463901001544548359),(1703,2089231806845254059076751080964100),(1704,56631426162767),(1705,98414478770258),(1706,14462814868921438027822),(1707,7674638256168252850309),(1708,292766964148076561),(1709,1107989974220161199),(1710,1148538315999994054),(1711,1315111018065862660),(1712,6912770084),(1713,563017030878896181),(1714,1076486768202145926),(1715,131405062922374),(1716,1013431426489106636),(1717,123709890928846),(1718,73752777004220180550238404),(1719,119859250946199),(1720,1153058410180829337),(1721,1992356458997280194564),(1722,436900845800595473),(1723,88859811269309688327757847),(1724,571992890830938144),(1725,104465885880343),(1726,1098981675319574681),(1727,77379554490087314904653984),(1728,572025879736934494),(1729,1148554810553540824),(1730,9187451443338951557268),(1731,572025879736934448),(1732,7969898762884168753285),(1734,9445881522748464226476),(1735,76473782561672966145056988),(1736,9335065929974743072916),(1737,46734143701000),(1738,4990042282926429514369593045598345),(1739,563012080392216629),(1740,563012082002829365),(1741,15905603652),(1742,74357129233564152391721113),(1743,614085967227608350223638904966),(1744,508960090515644448),(1745,1139547611432943809),(1746,7969961822626344386713),(1747,905307647540011140),(1748,1035950523265114246),(1749,75264118746180302954217619),(1750,508963389319012425),(1751,9445881489759759859872),(1752,824246703007891591),(1753,972865490711117959),(1754,959370086871089300),(1755,25691666153874806527926278),(1756,55312156700034667538595903),(1757,55313042283370591749333065),(1758,463922444504834121),(1759,720660063086321797),(1760,9076770979996407218326),(1761,1139547609352544449),(1762,572019281391935567),(1763,37480832969667857997201445),(1764,1842020078028251140),(1765,232759931426677612220204130308),(1766,633902378470266619079974944941),(1767,572019280922140745),(1768,1153027620096917649),(1769,9445881505702342967468),(1770,53881774612516),(1771,9408965514402811355326),(1772,9003024538847128756372),(1773,508946894630887441),(1774,9445872506202488479932),(1775,7969961830873688367239),(1776,563003285842878496),(1777,4612194978516762697760),(1778,77380144799411771564171424),(1779,52232909922324),(1780,77378373745324965554774164),(1781,9003002018649834406021),(1782,9187469459386929922181),(1783,118757994471557),(1784,9002898420463094104198),(1785,436884899660742676),(1786,66498779337639292866560134),(1787,8117526774614507036806),(1788,9335178538107838931125),(1789,8302025742199402438809),(1790,77380144799411771899830473),(1791,990910679573143685),(1792,77077913344508114605703313),(1793,76473450434700800018350225),(1794,9445881521099398504670),(1795,9445881514501254799550),(1796,9445881516150522241214),(1797,8523368657784919343254),(1798,139104060448961),(1799,1153060609002578073),(1800,972888030699503764),(1801,77078097838972647616594086),(1802,1139548160517644476),(1803,35737685082157),(1804,9335065929974743187604),(1805,77379554490087314904318097),(1806,9076770979996205965462),(1807,1121518367436087446),(1808,720660063086346385),(1809,9002984002601856114836),(1810,9408879927867479834831),(1811,9408960992110882447510),(1812,562985691710398496),(1813,1121499673456427156),(1814,131398552535110),(1815,9445746397716005126337),(1816,9076798002144061571207),(1817,131957301747884),(1818,1121518367436087431),(1819,9335137999112780685444),(1820,328780366661992465),(1821,633902378359608698477062373582),(1822,4686035998007800373303),(1823,81917643235378),(1824,139102651064473),(1825,66498963782546636447826065),(1826,1130525566757953671),(1827,572025879736934462),(1828,77380661308244735987212496),(1829,9003002018649833898131),(1830,77380144857966262831538351),(1831,571992890830938160),(1832,9408852908469007302810),(1833,9445872495206566863053),(1834,571992890495352854),(1835,571992890495377430),(1836,4685864843627626668057),(1837,38386936975516427591524377),(1838,508967235931873297),(1839,9076798003793396162695),(1840,1153058410180829385),(1841,8892253978219376681096),(1842,6936696432327499325573),(1843,534855084371945943980223701127),(1844,4990042282019735149658621567631494),(1845,990898033041555609),(1846,15089828512194930057237),(1847,9076798003793396162710),(1848,130299711848496),(1849,626473226745130336672335659056),(1850,7932955736241568268438),(1851,13503584177088541343783),(1852,140204713124056),(1853,1153058410315030681),(1854,77380587633871618052956228),(1855,1148524020133838998),(1856,1139534415213011140),(1857,1148557009039925461),(1858,127005875388566),(1859,959366238378950809),(1860,972885831676248197),(1861,9445872506202152755387),(1862,1144037465621381325),(1863,1906761930002791852081350944415765),(1864,1013420427815624854),(1865,14941970794892490752004),(1866,1805973140476846086),(1867,423386197419933718),(1868,2089249138005804045390101610545156),(1869,1040435979809603750),(1870,9408947463717465219244),(1871,1837528577726980174),(1872,38386715538020300621275180),(1873,10847149439983603335174),(1874,68727060840516),(1875,34155954870293305093595161),(1876,79171347292193),(1877,83569393803297),(1878,1139543212715376833),(1879,1842018980395655174),(1880,563003285440069692),(1881,123709689569481),(1882,423386197889835033),(1883,77380587633871626241040558),(1884,2535603286540910613948541442342918),(1885,563017029805056045),(1886,117111478550681),(1887,230282539526668469289428901894),(1888,8302034750497363517593),(1889,563000534513369133),(1890,131957436235919),(1891,391858251249369095),(1892,12027736547755672788998),(1893,4685909891719199383574),(1894,77078356129421226556498138),(1895,463918596079820822),(1896,1107991623487602863),(1897,1148554810553540761),(1898,9408852905718818726041),(1899,725163660230271068),(1900,106115154436246),(1901,792724804889403527),(1902,3006791),(1903,1098994319703179412),(1904,1153027620096893088),(1905,1148557009375518910),(1906,76473782561602588071436305),(1907,490936345016475718),(1908,112163609419911),(1909,1148554810553540823),(1910,572025879535558743),(1911,563003285574426644),(1912,436899746289025041),(1913,1107989974488637606),(1914,8855504629451168415892),(1915,614085967227608350223638904980),(1916,41210611658986026595217330798248779861),(1917,508960089911697440),(1918,9261364524271848161428),(1919,1153060609606721724),(1920,77078356160951919358492861),(1921,7969898751338826875028),(1922,572011034853392434),(1923,12839492372788973043793),(1924,77380144799410671918325920),(1925,4685909891720273322016),(1926,1153060609539629209),(1927,972865490711117957),(1928,232759024658543927256024277013),(1929,139104395829441),(1930,8117540287063126081677),(1931,66498890031621131545608340),(1932,4685936918815998361673),(1933,1139516820879220909),(1934,1837521980522930254),(1935,131957301543053),(1936,77380587588822433680064660),(1937,50583374045257),(1938,29140413743109),(1939,9408979023553500029150),(1940,1153060606586691772),(1941,1013429776953229457),(1942,47833453633555),(1943,463918595274121235),(1944,5132063715993626837453504102203540),(1945,2576145827059337522945443210772484),(1946,33539064520742),(1947,604180029024783605412608123028),(1948,84122438541444),(1949,495452590436966473),(1950,60480052453449),(1951,9003002016996203847749),(1952,4949452701289053704875105606770758),(1953,391843405828882440),(1954,77078245471472032650027186),(1955,1139534415615705294),(1956,139103322218702),(1957,77380144799411771899814089),(1958,54432000286740),(1959,1324087980348203017),(1960,423386199231766547),(1961,255042852133805447216663412740),(1962,17115717215089039464917264092310323204),(1963,4649011904371877331020),(1964,62128984268868),(1965,62127977635913),(1966,47832447107091),(1967,563017029335531597),(1969,1013420427345838228),(1970,7969961813278951940243),(1971,8301994206003069091976),(1972,9408852905719624155286),(1973,463918595744276548),(1974,1080917243191697440),(1975,9445818456959444689056),(1976,139652338819167),(1977,53332421533776),(1978,62127776063527),(1979,1148541615004565708),(1980,67103352950413652806238343),(1981,8523409192380991725769),(1982,69826371084375),(1983,572017629976780822),(1984,30830486416546749686530052),(1985,382851053470777349),(1986,38386900045993434027507756),(1987,53332622811168),(1988,240187571441019956135555612716),(1990,83019436843090),(1991,3763342978061292322820),(1992,191870819483724),(1993,37480131907821365780660300),(1994,1992455546985175367684),(1995,152462619176798679263589277488309508358176),(1996,75566055071195379098886291),(1997,2656412220204165152772),(1998,161079661477892),(1999,972865490711134353),(2000,2140065532221906542598),(2001,572017631654699070),(2002,1139547611433017559),(2003,508967237542551600),(2004,572017632325853246),(2005,7969714099905612628100),(2006,972878135564640402),(2007,56630553681956),(2008,436896997912944708),(2009,9445602264933595480209),(2010,60480052158502),(2011,999917878961954963),(2012,42208060082648286485597934685847724056),(2013,1067474069577007252),(2014,3542193746401240399948),(2015,477901076598062975933941399685),(2016,314474552341826793549437788213),(2017,572024230469533775),(2018,3984879570974465826869),(2019,572004986935435337),(2020,32988906012717),(2021,1783478785128718412),(2022,13503521126143398363185),(2023,77078245480485829779841196),(2024,222854899623056136557652131844),(2025,990909029500002437),(2026,391847256133115929),(2027,9076870067985174806711),(2028,81917307691044),(2029,30830929165428868883472390),(2030,1324119320187691014),(2031,9076766458802244731033),(2032,972865490711109768),(2033,382835107062530056),(2034,109409930715239),(2035,4685972946511357853718),(2036,7969952794534355206277),(2037,8301994210402994749593),(2038,423386197419933721),(2039,391843405828792327),(2040,720660063086248069),(2041,423386199232012307),(2042,9408979019154983493822),(2043,959350843269759108),(2044,7969961830870668173448),(2045,7969961814378463568008),(2046,572008833883758630),(2047,391851654649405465),(2048,9335065929974877429893),(2049,74357129233564150579642518),(2050,1328595429071634469),(2051,3394583752918373408805),(2052,1107989974220185766),(2053,9445881522748665634999),(2054,1315079681447600149),(2055,6577168429),(2056,968378385771577497),(2057,1842007985816510510),(2058,240188478282967622498522669102),(2059,4685936917166730846270),(2060,1108020211259728038),(2061,436884902143983641),(2062,2140056525022651785220),(2063,68726725238869),(2064,279808000370424894123485380652),(2065,69827377856572),(2066,68727060881444),(2067,4685981954812271992864),(2069,4686036006804967137335),(2070,31133455732196810258694148),(2071,2576175538225075449395465706487852),(2072,495452590168531017),(2073,572010485164728400),(2074,4685981954812607651913),(2075,382843355748802585),(2076,7859263347085253583029),(2077,972894628239057046),(2078,4169455102501000265774),(2079,508966136688746544),(2080,46734747705364),(2081,382851053202612249),(2082,860235361274994713),(2083,14647043587536429703177),(2084,17114986961677228093904426061900455940),(2085,2089231806845364757556692634509333),(2086,103907406004244),(2087,247715573369307155),(2088,815220258541051977),(2089,27204004159657834113449988),(2090,29140413784069),(2091,1315104971825774596),(2092,222852783928994738480156295172),(2093,68723436593188),(2094,572024229798355023),(2095,382846104527872025),(2096,1824014475477532676),(2097,314465485176787228646323568644),(2098,68725584339017),(2099,572013783632502857),(2100,25993897608793307228454916),(2101,10847149438335476506647),(2102,1153061705292939424),(2103,436891499951816712),(2104,441406094964236320),(2105,69826370871355),(2106,1842033274382549031),(2107,68726725271643),(2108,1765467683476127750),(2109,15053106176229332729888),(2110,68726724976693),(2111,27203708975711765798461486),(2112,563012082741190729),(2113,508942496182009901),(2114,62129789599789),(2115,4612122903329531928601),(2116,43985633091654),(2117,436895898468458528),(2119,3763397025106856566790),(2120,4575301489820795904048),(2121,105007723020320),(2122,563017031214809165),(2123,52232104517700),(2124,68727060938832),(2125,123315045795677840750624845),(2126,1819524072808636460),(2128,563017029469773901),(2129,572019281995743291),(2130,172879062711266732599635341156672054960151),(2131,270245118056210477),(2133,67627347927078),(2134,572019281996005414),(2135,240189082819664412155060797484),(2136,508950742586228783),(2137,15052980065543490486348),(2138,14647106637931078631428),(2139,56631426015279),(2140,7969952790685863182469),(2141,508950742452011053),(2142,968384431541919894),(2143,972894630453649558),(2144,846776241922678857),(2145,14647097629632178044934),(2146,62128782958640),(2147,508942496181723153),(2148,77380661420849020725223623),(2150,9408979023552627589310),(2151,123616465476733266517180420),(2152,52232909922372),(2153,441403896880578610),(2154,572025878461669447),(2155,572025877991931983),(2156,1012661249297608006049376403460),(2157,626464158362551605420446851208),(2158,1646694),(2159,1567320846489067599),(2160,14610258207224705490976),(2161,240186664894179631766821814276),(2162,100617461899388),(2163,68727664549933),(2164,5132063715993626837443055989727253),(2165,2576098779594782961546606078746642),(2166,15101305038),(2170,626471413061253009550160543838),(2172,12953329760),(2173,4501469469831491633191),(2174,572024230267854903),(2177,4685936904520669257750),(2178,4612176961917619044372),(2179,6752310062980900307046),(2182,17531416866987303042596868),(2183,15053115190025522962517),(2184,4612194985664661921840),(2185,35737685041172),(2186,21104029967045927183352092573057605636),(2187,76168230282957340233433160),(2188,414377900465627161),(2189,54168616924539339162553746534389137414),(2190,139100503318681),(2191,68726725025851),(2193,83568588398613),(2194,441397847553171511),(2195,9261089781600605954142),(2196,106115691372716),(2197,9076667379610442629270),(2198,123705863905296),(2200,62129655373895),(2201,1837538475210555468),(2202,15053115172981817532478),(2203,314474250221092894978391728190),(2204,572019281391763503),(2205,69825297096763),(2206,436900846203625504),(2207,9408695262138332397718),(2208,1139514621787897910),(2209,1783494178157273166),(2210,1139532215182164040),(2212,76773910655343426886090804),(2215,139105066926284),(2216,123314603001751481291939888),(2217,1157564200911634496),(2220,391858252256043027),(2221,12839492374438576103460),(2223,15786408082237463954542165518253727750),(2225,9482765964655509372982),(2226,9408979015306290380975),(2227,140204712665248),(2228,360328106927628293),(2230,563003834994483255),(2231,110621361583211282659147854),(2232,1992356458997481521156),(2233,106113677393944),(2235,869299194304921649),(2236,14905261980171605827628),(2237,815232904804048988),(2238,12953559217),(2240,109957337489490),(2241,4169464100353735008264),(2242,1974344),(2244,917576),(2247,31133234461358064730226713),(2248,140200686117053),(2249,391858251249393671),(2250,980482665629869768148489871384),(2251,6912991311),(2253,360328107061862407),(2254,9445881516150320717996),(2257,633902378470167539337880051891),(2259,6715425574331791884309),(2260,10847149439983603335191),(2262,4612176961368937168949),(2263,563000535587192885),(2265,563009333223759925),(2267,1646704),(2269,67623992074276),(2270,8301940144665598804116),(2273,1819489987679658030),(2274,110511120056344),(2275,8264952076524132671509),(2277,77078356151939224693358810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e64158851319e1 0x2db44e542fb85f6 0x77a289c6ab0622 0xbec4414b6d80ae) (w 0x89e3a5822685f7 0x1bd217dc2fb10fd 0x2d9444786f58ea2 0x222c5838885070a)) (q (w 0xc3c4b082a1034a 0x2e6607b807f0af2 0x30ae03f85791115 0x1fc2bc896119b9) (w 0x2e6617d8c2b1732 0x220a640c6090bb9 0xbea5ccc87f1732 0x166c77c4c9d8326))) (q (q (w 0x33c636184c30946 0xc3c15081d906e1 0x247c1918109029e 0x2e6464e807f123a) (w 0xcdc77b41d985f6 0x337436184c30946 0xbec5cc8c9d03b2 0xcde678888a83b3)) (q (w 0x1bc0ab85090e59 0x247c2578109001e 0xcde19b88190912 0x26840e4806f03bd) (w 0x3ec15883368393 0x32740ec80d301d6 0x21fc4418b9905f6 0xac60db81de83b3)))) (q (q (q (w 0x1c217dc6bd1745 0x92c84840718a12 0x443c1c686390956 0x1f543b087bb107e) (w 0x1040e187b10f72 0xaf42f3822504f2 0x12242688f7f0572 0x12bc00983d6866f)) (q (w 0xe1c7e84b99870e 0x12bc2299168993b 0x20fc1c683b10c72 0x1ee43ea87610ff2) (w 0x8940e187b10f6e 0x3ff436884250bce 0xcac4cb81150e2e 0x247c24484cd007e))) (q (q (w 0xe3c86c438d80fe 0x1db266ec4890952 0x2532678c0d701ba 0x337603f910f19ba) (w 0x35c2548c8904f9 0x764244910f19ba 0x1f4213ec07f0d96 0x29842e68683017a)) (q (w 0x1ff436584a91912 0x175400d8d5e8fa3 0x357e43a85c90bb6 0x43726c5ccf12081) (w 0x9f42578cf1075a 0x1224268910f110a 0xe9c6c5427d80fe 0x1344887886504fa))))) (q (q (q (q (w 0x2dc213ec48900fe 0xc742b382ab0e8e 0x362e4f5890696e3 0x27ac4494ef986aa) (w 0x9f613e88811ec3 0x26a4678838f095d 0x44403f8489221e 0x458c0f990909f17)) (q (w 0x22ec8ad82a9035a 0xfb43d2838b0956 0x159c18e875d1042 0x22ec43480dd19e2) (w 0x40a61ff881c9fa3 0x3f44846c94d095e 0x21a408681111f16 0x15fc2be85790912))) (q (q (w 0x30ae13e8c2b00fe 0x443c3e887ad1abd 0x42842bf857d0912 0x357e03f86cb03b2) (w 0x1fc6af80dd1351 0x30ac13e810906aa 0x21d465781469abf 0x3f441c789a89fa3)) (q (w 0x357c257910f0f72 0xd54265807f0912 0x26a6615827d0212 0x1a0c1ad82cf0f81) (w 0x17243d8870f0e12 0x4d46c5906b12ae 0x423408684cb0912 0x30ac1aa89a910ca)))) (q (q (q (w 0x764244827d0212 0x1fc2bf857d0af2 0x15f42bc833684fb 0x1fc1958c170afe) (w 0xcdc0898864866f 0x4fa13ec27d03b2 0x12bc2688cdd079a 0x34c4328f8b0912)) (q (w 0x25341ff8579103a 0x34c257857f0afa 0x76413e807f0912 0x1f06318871284fb) (w 0x1b2c85084890fa1 0x22cc58388ac8fa3 0x1405e8c829353 0x6c6b083b09857))) (q (q (w 0x4cc61580e30002 0xb0c54f85f29857 0x171c44686bd039e 0x2f613f80bd0d06) (w 0x444468a1506a9 0x22046d880bd01c6 0x13441ce8c2b1712 0x15fc3ea87f30d96)) (q (w 0x15e44fa857d0266 0x46400080e2817b 0x12243e880bd0172 0x1b2c850857f0afa) (w 0x4cc88787930f12 0x2f603f81d904fa 0x38e47d8b0711ad 0x3c442899116b5)))))) (q (q (q (q (q (w 0x36c40718355023e 0x2c1c44240e393ea 0x27d41c2888b0f13 0x15e424480bd095e) (w 0x22ea05ec27d00fe 0x56428790e516e2 0x128c1e483db00ae 0x1f4636184890986)) (q (w 0x285688b911d1351 0x27d440e83fb0fa2 0x134401b83d68fa3 0x12a43e84a9f874e) (w 0x1fc2bf857d0af2 0x122453e80bd04fa 0x1fc2bc89f5142a 0x3d8a50ac0bd04fa))) (q (q (w 0x2f5c4458885142e 0xe1444988811857 0x122405e8a15095e 0x3dc13e807f0af2) (w 0x1e2477b40bd84fa 0x2cac2574a1593ea 0x305c2448c9d1732 0x45c0ec807f0656)) (q (w 0x5fc5e7912c9657 0x20c0ab8c83911e 0x222c44289910c06 0xcdc08484cb1656) (w 0x15fc13e80bd0656 0x1fc0ec85790afa 0x1e348a18cde817b 0x1b2c48e8119065a)))) (q (q (q (w 0x1224266803f18e2 0x177213ec07f123e 0x44d411486390cae 0xf6c40383e91efa) (w 0x1e3c3c984ab0fa2 0x4641c380130036 0x13341d2803f1ae6 0x3f1c48f80b904fa)) (q (w 0x2f4099807f0912 0x1e4c08c433783b2 0x2e419b80871e3a 0x2f448f84cd007e) (w 0x7642448fc70266 0x3dc244904100fe 0x445c1d5827c810f 0x3bdc4d48b7101c6))) (q (q (w 0x128c6b9801d13ea 0xfc08486c30986 0x2e40998489099a 0x76405e8087123e) (w 0x43843c6811881c7 0x38c2cd8ef702fe 0x1b0c26184a30172 0x1224266803f0212)) (q (w 0x38e09980bd123e 0x2a5219bc53d2229 0x224a3c9c8b31ec6 0xe3c19b87931856) (w 0xffc24484cd0212 0x3e5c807835c866f 0x172438b86351686 0x1e4e0e08b3a86bb))))) (q (q (q (q (w 0xd723e8c32d0e16 0x172434187d113b2 0x14e41ff81190186 0x10743c687b31fb6) (w 0x3bdc0bf85ab21c2 0xffc19b859b0a72 0x128c071894d095e 0x42463886c30986)) (q (w 0x247c24484cd007e 0x4cc03f81d9017a 0x3722043c0f7010e 0x9f429e83ed01ba) (w 0x2e425586cb2142 0x1fc48f8489095e 0x34c77c888081c7 0x38c2448109095e))) (q (q (w 0x3f1c266891f074a 0x2f41c2807f0912 0x1094071427d83b2 0x1fc24484cd1302) (w 0x446c63485d481c7 0xeac17f88430b92 0x33c46c5910d0ff6 0x31c4432835501ba)) (q (w 0x12ac266803f0212 0x122425780b901a6 0x172437442ff923e 0x437c2a58f81066f) (w 0x44343fd88212236 0x122443480dd19e2 0x133401f8c7105fe 0x2e4255827d010e)))) (q (q (q (w 0x1fc48f8489095e 0xbfe0ec80bd01c6 0x336443489eb10f5 0x12bc06980e305fe) (w 0x122405e84cd123e 0x38e043807f03b2 0xbfe05c84a919bd 0x178434180c321d5)) (q (w 0xbfc4a6853d1fb6 0x2604850832d084a 0xfc63886cb123a 0x76448f8489099a) (w 0x3c148c742ff80fe 0x122477c83ab0b92 0xfc08491711102 0x133400e84a901a6))) (q (q (w 0x443403f891f0912 0xfc63880b9003a 0x76448f8489099a 0x9f407182ff00fe) (w 0x446c2a5435d817a 0x1db488687fb1042 0x1224266803f18e2 0xd744a683ff071e)) (q (w 0x2f448f827d05fe 0x9f6071807f03b2 0xeac59186d11039 0x9f4086886485ff) (w 0x9f605e8087123e 0x50a374d0e31ae5 0x449c7dc47d1830a 0xd3c383886904fe))))))) (q (q (q (q (q (q (w 0x201e361891f0212 0x201c086838f0dd1 0x38c1ae894d04fa 0x1224266803f010e) (w 0x1fc0ec80bd123e 0x21fc0ec80bd071a 0x8b40c2913c810f 0x223a05ec489099a)) (q (w 0x77c2fc82432122 0x22340e78ca3034a 0xfec5c483db00ae 0x3abc8af8db7221e) (w 0x21c2448a9f095e 0x4cc03f857d0af2 0x122460784ae81c7 0x22020ecc087051a))) (q (q (w 0x122425581d901c6 0x34c4fa878881c7 0x38c2bc8489095e 0x27d40a740e380fe) (w 0x38c445422d81a6 0xa5a071c07f0af2 0x3f341ac427d83fe 0x38c0ec435d8e26)) (q (w 0x1d1c23585c081c7 0x1ba63a88a6483b3 0x2332403c32313a1 0x2c224a6c7510e8e) (w 0x1e24748807116b6 0x27d41c288851322 0xd623c4c07f0af2 0x1e24071499198c6)))) (q (q (q (w 0x220403f85791116 0x1bc42e9829c81c7 0x18c4330478985ea 0x15e472d88649353) (w 0x38e043807f01c6 0x15fc2be85792051 0x1d8c8a149eb80fe 0x12bc25580d901c2)) (q (w 0xb543c483329657 0x12a429e87d50fc2 0x2cac11486cb2142 0x133401f8981084a) (w 0x38454342d58912 0x12b475d913b01b2 0xfc11482d51446 0x247448f84cd1302))) (q (q (w 0x21c03f84890d96 0x89c48342d581c6 0x2dc60e78789918e 0x2632607c1a10415) (w 0x82e2cd89690416 0x122448f8f11095d 0x446a615c0e3010e 0x1fe43fe811904ee)) (q (w 0x235c84e83ab0ed6 0x3afc0e78e9105e6 0xe1419182c113ea 0x4cc2cd83ff226e) (w 0x1224266803f0212 0x220c3a58c0e98d3 0x303e08483c90e5a 0x25a4105874b1319))))) (q (q (q (q (w 0x210c463420b8b36 0x22fc30185fd1192 0x31a4607820b0342 0x21c03f891f0212) (w 0x82e61582d501c6 0x21c03f90a510c9 0x38c48f8489099a 0x2a444a68a6492d3)) (q (w 0x26364418227121a 0xe3c79991311f01 0x21c03f886b021a 0x247c24484cd007e) (w 0x1b4c0f887c494cb 0x1c5489a81ef0c62 0xc8c19c833d0e2e 0xbfc5b88a650582))) (q (q (w 0xffc254807f131a 0x133448f81090b36 0x88462042ff8912 0xeac8568b2307da) (w 0x12a403f8a6513b2 0x12242668c2b07fe 0x1f84199433981c6 0xe1417f498d8f76)) (q (w 0x30ac16a80e312d2 0x16ac47d420b8416 0x2dd42fc817f05ff 0x29961c28c2a92d3) (w 0x2dc684e8b430e2d 0x1ff45b882f31d7d 0x27446cf4b7187fe 0x14e489b832313ea)))) (q (q (q (w 0x274636184c30946 0x2dc601f83ab16e1 0xb041a981cf05fd 0x1c5c33d83230532) (w 0x3f6c20e84250e22 0x12a463889d116e2 0xfc084813307fe 0x27463a48e0e85ff)) (q (w 0x46dc45f88dd11b2 0x55c1438f38981f 0xc5c0c98e850042 0x143c45f88dd11ae) (w 0x1c5c403800e8043 0x3bdc21280f501d2 0x23ec29c81931fb6 0x128c01085fd118e))) (q (q (w 0x17f447d40218a6e 0x210c010450f91aa 0xfc53282ff181e 0x130c48f8109099a) (w 0x21c03f86c30912 0x30ac1ff82d501c6 0x429443940218416 0x1c5c1a98ebe85ff)) (q (w 0x3f6c20e84250b56 0xbfc29c80bd16e2 0x133401f83ff18e2 0x25a205ec91f0912) (w 0x231c4838903083a 0x42dc19942ff9fb6 0x2b2433f8275159a 0x1fa48e28f55003e)))))) (q (q (q (q (q (w 0x17f417f83ab1e3a 0x222c29c8885007e 0x2f448f8489099a 0x82c03f838505aa) (w 0x38c61583ff0042 0x2efc3a942d5810e 0x90c4f6837906e2 0x1c5c331817f0646)) (q (w 0x3f6c20e84250b56 0xb5432a83391086 0x1b0c05e888b0a72 0xfc08483ff0e0e) (w 0xe1448f8489099a 0x30ac1058021010e 0x86440807f01c6 0x44640718e8f123d))) (q (q (w 0x21c0108489095a 0x2f64fa8ef68043 0x12247e383851655 0x3a7c7e28fc881c7) (w 0x1ee4110832f0f76 0x296415d82b90f62 0x15fc13984890996 0xb561fd83d28417)) (q (w 0x4543b68c9d07da 0x464c10584d11732 0x15f404380210912 0xec2105c07f0afe) (w 0x1c343fc86830bca 0x296415d82b90f6e 0xd7a17fc57f0996 0xcac61e82230316)))) (q (q (q (w 0x62c19b81c28317 0x1e743b887b100d6 0x1d743b083fb080a 0x2cac070881d0ec6) (w 0x62e1398a63095e 0x62c4f58fc11d7d 0x134408a857f0afa 0x9cc8c9820b05fe)) (q (w 0x84244808700fe 0x1b2c7e08eb88317 0x46f4442433784e6 0x166c19cc0d313ea) (w 0xffc00f8a34900f 0x201c4b4c4af0536 0xbfc2688109022a 0x9cc2be857f0416))) (q (q (w 0x21c03f84892326 0x6a42ee48078042 0xcbc31c87bf0c1e 0x207489a8f7d0662) (w 0x3f7438b49eb907e 0x7d48534a59948e 0xcbc04c87bf0152 0xf6c0338a590662)) (q (w 0x6344f583fb080a 0x1df43ce87710f62 0x39b43b1875d0ec2 0xe3413984af01c2) (w 0x1fc07183a51f8e 0x454244919314be 0xe140108087123e 0x166c19c84ae8133))))) (q (q (q (q (w 0x1efc19891348153 0x7c0fd876d0ec6 0x3afc14d80e3a276 0x26405484a907fe) (w 0x297c48f8109022a 0x464c1398133100e 0x84043807f0912 0x43a44b440a98b36)) (q (w 0x454435833710f6 0xbfc56b84d10316 0x15c42be857f0416 0x9cc03f86c30986) (w 0x21c01084892326 0x84054898b0b36 0x20c11689688153 0x13444398109022a))) (q (q (w 0x82c46a82ff15ae 0x9cc2bc857d0afe 0x21c03f84892326 0x20020c5c0a90042) (w 0x3c7429f853905ae 0x1fc2448fc70132 0x26601080870856 0xa6c14c83ff01c5)) (q (w 0x29a071c273095e 0xa5a053c20103ea 0x1efc0c480a703fa 0x109c198832f0b56) (w 0x14fc78e9135083a 0x29e3ce8a5f04e6 0x1ac05380bd238d 0x39b43b1875d0ee2)))) (q (q (q (w 0x26407180d301c2 0xe3448f8109022a 0x2a40c5842b14be 0xa3436184c30946) (w 0x21c03f84892326 0xe2c1f6406b8042 0x12ac03f857d0afe 0x122403584ad1cda)) (q (w 0x219204cc0870042 0x29e06984a3142a 0x3b241f685c91e09 0x29c2d2841d07f2) (w 0x297c48f83850212 0x12b473687fb0132 0x130c03591190956 0x12248c982730d86))) (q (q (w 0x86010808700fe 0x1ae770917d1699 0x223a03fc1db02b1 0x3b3c493888d0bea) (w 0x18140d28109110a 0x1acc3538a3f173e 0xd3c383889110fe 0x2667b0887e810f)) (q (w 0x3c0f780cf05d1 0xa8448d8687035e 0x71c0e68ab913be 0x1ae44e282c90586) (w 0x2422053c27f1226 0x237c76780a98bf6 0x2e8c1618109068a 0xa943028ab9038e)))))))) (q (q (q (q (q (q (q (w 0x9fc05386b30d4e 0xd1475b40a78042 0x77c10489ee817b 0x2242071c6b90586) (w 0x4443b4418b8042 0x4c00e8bf0831b 0xa94187888283fb 0x2e7a100c27f0d4e)) (q (w 0x82e13f820d2256 0x8b60cd874f00d5 0x2ada16bc2031899 0x285c5d142e99da2) (w 0x35f451f8ab90366 0x1a9c359827f01ee 0xcde2a08aee85ff 0x21e01080870131))) (q (q (w 0xb0c1178edb025d 0x1acc13f8ab9038e 0x3bc2618099853e 0xce62fd888c853f) (w 0x69430288851f5e 0xbfc043829f1796 0x295410540878316 0x1c1c04382c7039a)) (q (w 0x62c35386b304fe 0x2660778098810f 0x2a47d7860511bd 0x6bc0978bcd13de) (w 0x130c04c8bcb034a 0x2f6416340a981de 0x3bc08080a9053f 0x9fc17f8087014e)))) (q (q (q (w 0x4ba043c18b0d66 0x130c4419129179a 0x130c04c8bcb035e 0x40414f80ef01ee) (w 0x62c359820101de 0xba2043c08704fe 0x21c43f409984fe 0x29e3988962810f)) (q (w 0x247a054c1f11369 0x61c77842018af2 0xba61fe83d2853f 0x206217fc31d16cd) (w 0xfc42cc438d8342 0x109e0cb8370880b 0x37bc1538db31539 0x142c353819501ee))) (q (q (w 0x17d61d28c388857 0x22143008927111d 0x62c21581a51126 0x201e55a8aa28857) (w 0x3c8a4b1c54114f9 0x326c47d49698a82 0x180447e860b0bf6 0xbac1c28eb1070a)) (q (w 0x62c44280f70542 0x180449388fc9317 0x694442848912c6 0x10ae215818b1316) (w 0x224a493c0791e71 0x2ae4150442b8856 0x1814215496381ee 0xcac4ec442b8316))))) (q (q (q (q (w 0x1cc46cd86fa9317 0xc241888b1e93d7 0xc2615386930542 0x16ea50aca95095d) (w 0xfc42068a598b32 0x297e42386fb07de 0x22141d28c39111d 0x2a762fd88b494cb)) (q (w 0x2a8e0d28faf1119 0x2b5e69686231a19 0x10ac17f8aa31109 0x62c302818b0bf6) (w 0x29bc64d88b48857 0x22ec54a86010bf6 0x2bbe0898b889547 0x22342e48ea5111d))) (q (q (w 0x2bbc4834b2b870a 0x18042448b2b10f6 0x21c2fd8aa3110a 0x3bb2551c42b0316) (w 0x44c5bc4aef8c52 0x80608982009657 0x3daa5a6c5c91d49 0x318c4d44b6788b2)) (q (w 0x2e660898ece96e3 0x12bc069831d16a9 0x2d561c284890e86 0x22f42bc89171539) (w 0x2d5428888b31cf2 0x2a7624484c30946 0x21f44f585af0611 0x260c30088770bea)))) (q (q (q (w 0x34c15386930d32 0x17243538743070a 0x3ebc0d284af0672 0x10ac19c83850912) (w 0xe943af80870316 0xc260c584890672 0x23ec43a82011211 0x21cc5b388768403)) (q (w 0x8041d2875f070a 0x144473c86010bf6 0x130c2518a9d0612 0x10ac0c580870912) (w 0x3a043c8851546 0x15e448e4201816e 0x18b40dd85ea8613 0x144630886128857))) (q (q (w 0x21fc0c58605010d 0x16be73e84aa810f 0x1c4a309cfe1001d 0x3dd47c749eb844a) (w 0x19942108660953b 0x2d5611e8a489547 0x1aa5b3c601116d 0x2e9c7444c0f8336)) (q (w 0x192435a8f269857 0x31a603283d89883 0x17047008447109e 0x12bc14985da99b3) (w 0xcb44c84cdd8d06 0xe1455a8b5c9323 0x2a9c6b14cdf8c16 0x9144d44d5f85ea)))))) (q (q (q (q (q (w 0x362e02e813e9ae7 0x20926cfc3a71469 0x7c5fc4db78ec6 0x3a407a8faa9bdf) (w 0x396e0c384629c1f 0x17b2736cb3f001d 0x3a3e1eb8e7d8072 0x3a462a2853d1369)) (q (w 0x300275cc5d1095d 0x8846294c0185d6 0x3b267ea8ebf8576 0x3bca56acad51125) (w 0x17521b3c9a106ce 0x9341b046e78dce 0x11d42e2424d8302 0x9261248f849db7))) (q (q (w 0x2f42770c2f520bd 0x22025e8c1571fc2 0x1b9c66e4ef18226 0x17ec4468f230b92) (w 0x62c0438489070a 0x1b9e449818b12f2 0xdea779cb3920d9 0x3bca77bc1931672)) (q (w 0x1ecc7e54ef38326 0xd0412983789df3 0x3f544404ef39de6 0x64c7794f058646) (w 0x3c461d68f529de7 0x2f3a791c1bf150d 0x12242554f33830e 0x1e9e3d387729ea7)))) (q (q (q (w 0x3d5625790290959 0xfd27b0c7692139 0x15bc86d4f63886a 0x3e2e19291789f03) (w 0x3e5e2b38a491335 0x37227d5c25313ad 0x17c5744faf80be 0x3f0623a83f49f73)) (q (w 0x7ec6164fc588d6 0x222a7e8c2cd1f93 0x3f6e0c586e70e86 0x18144428f190671) (w 0x22540c58fdb0912 0x3c660c586e70e62 0x23627edc4531039 0x3e827eec6010c0a))) (q (q (w 0x1b242d74fe18496 0x12241c285c919ba 0x1a8c04383390b5f 0x1b9e78c86e70316) (w 0x25e266eca490dfd 0x3ada373c18b0dce 0x2ff48e591650aa6 0x1a8c2d750298db2)) (q (w 0x17ec44680871e32 0x40140e145af92f2 0x401611789d69e33 0x210a835c45107b5) (w 0x2562846c4cf0212 0x10fc5fe509f862e 0x211a850c6d90e4e 0x2ebc56650a5a29e))))) (q (q (q (q (w 0x16bc0c54baf84e2 0x16be12983728317 0x1942853c64b1fe9 0x44a474d50a98466) (w 0x432e13f81cf1e36 0x2efc18a8929214d 0x436678d9128a14f 0xdda042c0450109)) (q (w 0xcf42d74fab9f56 0x16be2ad86fe867b 0x14d286dc61d03dd 0x4386345868702ca) (w 0x3632871c61b07e9 0x4396524831f0c8a 0x43a630e86671b19 0x43ae6c6864b1491))) (q (q (w 0x43aa877c64b1b19 0x1da48e150eb863e 0x43ce3fe909ca1e3 0x26d287bcb5b17a1) (w 0x103442350ff84ea 0x188438051018df6 0x198a884ca4903de 0x9148e1510b8e1e)) (q (w 0x40863159020a21b 0x34b2887cf770b7d 0x13bc7bd4d2d8d46 0x2f4e13f8bd29ef7) (w 0x2bf27d2c6b11f49 0x139c8004afd89da 0x335639a8cd4a003 0x26aa7fcc4ed1ff1)))) (q (q (q (w 0x7e441949ab8e8e 0x3f3e35c8fce9067 0x1ba2801c6bf2005 0x1a8c56b51158336) (w 0x439639990e495af 0x81a337c66f21d1 0x9fc8d142078e82 0x29160dd8a44a1d3)) (q (w 0x2f02155c31d0555 0xcbc6694bc1800a 0x3e060408f80a22f 0x4466355831d137d) (w 0x12ec20883e30731 0x1a7c25f8df50012 0x15b415286990e06 0xf8e18e81050d56))) (q (q (w 0x1bfc10985ff0c45 0x12dc2088ded0732 0x157c37d84fd0d22 0x1d0c3518b250d1e) (w 0x1d0e0ce8fbe8427 0x436a6facf9d0359 0x3e7637f87010dba 0x1940a14fbf9492)) (q (w 0x297a88dc18121b7 0x1bf252fc6db0aa6 0x80c3304b7396e6 0x3b7676e8638a23b) (w 0x18f24cacc331329 0x10cc8874c339526 0x3d242c78d7ea21f 0x1f44265121a21e))))))) (q (q (q (q (q (q (w 0x92c12287c4a24f 0x44be1a98aa6a25b 0x154c2b18cd507e9 0x44de0848e56a26b) (w 0x444c14e81ab1081 0x451e36d8846a27b 0x452e078849b13b5 0x25628a6c33f2141)) (q (w 0xb425c4959a14e 0x1b64422894aa29f 0x3c2c2d548458d52 0x1d1c39989009e17) (w 0xd6c886835ea2ab 0x5f28abd09d221b 0x19928adc0890206 0xdea8aec1ff03e6))) (q (q (w 0x220a802c375200a 0x79c671515f9d56 0x458611781ee99c7 0x197a8b1c2452279) (w 0x62c443516988a6 0x45d6125909ca2d7 0x3e128bcc6a9110d 0x1f042ed85d70802)) (q (w 0x19ec33f828f159a 0x3e8c7be8c04a2fb 0x1d8c3df86311ae6 0xbb48be8f251b92) (w 0x3016088810d2226 0x444602916306b1 0xa6c13a917c980b 0x21148774fa3853a)))) (q (q (q (w 0x458e2af87351f2e 0x15dc6e48cf907a5 0x368403184cb0a3a 0x4f40a1845914e2) (w 0x222c755888f110a 0x45f68e1913c99f3 0x45f412286310455 0x1edc3be81c5012e)) (q (w 0x39ca04bc7690ec6 0xe741e7835717ce 0x124413b84d10532 0x7166e785df012e) (w 0xcb43bec3532279 0x71413b904ca2ff 0x4fc00a805d012e 0x177c6028fa3027a))) (q (q (w 0x25e6e791132236 0xd4c09e810d0319 0x45fa0c6c2991e4a 0x42409e813f00ba) (w 0x42740c682710596 0x458c44a80970646 0x221c44788852226 0x73c35e818b0ace)) (q (w 0xd8204bc5fd0bf2 0x21fa0e2c35b22ea 0x62c67c9179012e 0x14aa04bc5fd0bf2) (w 0xb2e2be848f0da2 0x3df41f6860d22d1 0x3c941c489d2980b 0x3d6c40049d38356))))) (q (q (q (q (w 0x33e62678bab091e 0x220a8b4c4090731 0x1944264097812e 0x5fc8bac143110a) (w 0x45e63a58b7b17c2 0x7c447e8fa322a5 0xdc419191291ee2 0xa7414d82eb1286)) (q (w 0x459c1b381df034a 0x4fc0bf805717c2 0xd9e1a784c3027a 0x7c4003913b0fb5) (w 0x44a44e98f710532 0x308c4458271067e 0x44474282c1110a 0x130c1b38109021a))) (q (q (w 0xd3c0e786bd0dca 0x17f42fc887f22f2 0x5c2ed4007812e 0x7140f091c2812f) (w 0xd9e3b481c5a2ae 0x57a003c0071101 0x1c43247db8f2a 0xbac1ab8e72800f)) (q (w 0x3a1613a82989ce7 0xc8c2f9869d1d35 0x2614495839d0c4e 0x3e8e35e84cf09a6) (w 0x24ac3138b5f0999 0x12447c751538e2e 0x7ec166908ea2af 0x3d0c55482211fde)))) (q (q (q (w 0x9cc4d18fd50576 0x1c43f91678226 0xcc48ab40078bbe 0x44c75a8e97099e) (w 0xa740f98360a2af 0xbcc554517985e6 0x1e0038864a30f 0x8aa8c5cb5307e9)) (q (w 0x88c61e86311eea 0xbf43ec87670662 0x46362bc913b08b2 0xaec8c7c04109a5) (w 0x35dc5315199822e 0x15b466e4d779cae 0x4ec8c14cdd8d52 0x177414a835b06b2))) (q (q (w 0x460e1be8ddd0c12 0x1024218846d0909 0x46860bf835aa33f 0x72c2e0919f17cd) (w 0x460c175831f2342 0x1b7436d84bf0e26 0x1aa406986970d92 0x17028c1c3c90abe)) (q (w 0x211c175840d2342 0x1aa48c186ff0df6 0x1f1460251838abe 0xcb438783270afe) (w 0x385c44785712306 0xfd432685f2980b 0x1b6c25f8409233e 0x292488086950d2e)))))) (q (q (q (q (q (w 0x1af45488f210b82 0x34c60288ab15e2 0xf242af85710d52 0xdf42ed464d8bf2) (w 0x1aa40698697097e 0x10d42f94af18abe 0x10248cf81cb07ea 0x301679085c1063e)) (q (w 0x664426824906c1 0x5fc548835b065a 0x211c88083f70b82 0x157c2b886a915e2) (w 0x9d414882930bf2 0x12fa124c64d0cfe 0x1a5434b86db180a 0x1aa479091010616))) (q (q (w 0x2212326c55f0b82 0x2212578c93509f6 0x34c1248af11e96 0xfd2124c55f0ae2) (w 0x2c2c4474c058862 0x1a585c19906c2 0x15b442442498492 0x926124888a9093)) (q (w 0x1a643648cfd15a1 0x376c42646958d2a 0x12fc0cc837d111e 0x1aa434786970c9a) (w 0x193649a84fb0abe 0x17040bf8b0b1521 0x193437f910105d6 0x1a52326c55f0d52)))) (q (q (q (w 0x220434ac6c91992 0x211c1f784049523 0xc7c18581cb1522 0x130c32685b31e42) (w 0x24d42af86a90e0e 0x1c0698af101a6 0x17f428b41cb8bf2 0x222a185c4c31092)) (q (w 0x380a0e5c2490396 0x72c8b542498332 0x17e42cd830a8397 0x72c00380d30617) (w 0x10160c2835a8397 0x72e0c581cb110d 0x36c088813506cd 0xe046cf45b381aa))) (q (q (w 0xf5a326c3db07b2 0xe9c2688a919e7e 0x193422983ed0eda 0x50402e83668c9b) (w 0xd9e06a80db0b66 0x34c1b3813b0c99 0x22142d980d501b6 0x15fc44788830bfa)) (q (w 0xd9e35485670afa 0x22142d98dcf19f1 0x17f444180db111e 0x72c383875906ce) (w 0x222a1b3d16b000e 0xd9e0e583670e8e 0x1c1c2cd85f90eb1 0x2f820e5c1cb06ce))))) (q (q (q (q (w 0x66c7904367a1f2 0xd9c45991410ada 0x66c8024367869e 0x1c06983668b67) (w 0x34c18585f90396 0xc2e0c58887000e 0x72c185874b1115 0x44a41b48fba86cf)) (q (w 0x73c34a8b611c2a 0xda62b683170af2 0xda2326c13b07b5 0x121c267436981a6) (w 0x221c1b488808d2b 0xc2c003818b06ce 0x4245d441cb8396 0xd9e1fc83d68617))) (q (q (w 0x22fa0e5c1cb10fd 0x23141be84fb07ae 0x121c53984bf13b6 0x15b47f78ec70082) (w 0xcc44608f8f0d52 0x62c7ea8e570576 0x34c2ef82730226 0x17621b4c0d501b6)) (q (w 0x3e3c81e801d0036 0x1f042be867f04f2 0xe9c15c82bd182e 0x177c7ff8a311b9e) (w 0x1766089832b1282 0x22942ec85fd1135 0x1c1b488990bf2 0xc5c7d543698396)))) (q (q (q (w 0x159c798874b0d52 0x134c0bf85711116 0xe4020814114e6 0x44c15d84c31f1e) (w 0x3f54198832304e6 0x35406d80d30bb3 0xc5c3a585b295a3 0xda42ef8ad08b67)) (q (w 0x455a0e5c0070396 0xda60898e97231e 0x12e20e5c1cb10fd 0x17ec0e5483b9076) (w 0x3d6c1cf88008397 0x133c2698bab091e 0x1aa48b1889495a3 0x2c2e0e588811116))) (q (q (w 0x3e3c8c983a71521 0x35406d80d30276 0xca413981130576 0x1747c74a919faa) (w 0xaec1948a910282 0x35406d88cf1faa 0x3e5a548c2730226 0x3f541918adb0c96)) (q (w 0x15b454886b50e6a 0x3e3a548c5df0d52 0x286c7ea82bb0652 0x145c46289db090e) (w 0x34c2ef84c31522 0x1c06a80db0396 0x286e13981130792 0x335c2b685b31201))))))))) (q (q (q (q (q (q (q (q (w 0x72c5858a1b0d52 0x21222d9c18b110e 0x43bc66e484989f6 0x286e36c856d108a) (w 0x2bc2548c5fd11bd 0x16cc4458a910e6a 0x221c00380d30396 0x186c7bb45b38316)) (q (w 0x1ad47418e0519aa 0x72c44a4a918db2 0x72c2d991551522 0x43944f24a919116) (w 0x3ad41fa88af15e3 0x335419185710b12 0x1b6435a8ee31c0a 0x455454888ed11c6))) (q (q (w 0x16ce0e5818b0b66 0x29c441a8e9f22dd 0x4ec3b0876d099e 0x2fc47d88a9f026e) (w 0x276c25c848706fa 0x130c1e484590a2e 0x166c06a80db01a6 0x16cc2ef888f0ada)) (q (w 0x2212003c0070396 0x221c00381378bfa 0x1ccc50d40078316 0x16ce00381cb112a) (w 0x16cc44a8f051dc5 0x62c44380070396 0xfbc1f88594800f 0x21fc2fd80068397)))) (q (q (q (w 0x16e22e805a800f 0x15f42cac48f099d 0x1efc3d98d768b67 0x1d743c080e49437) (w 0x2a4400d82969523 0x1e0038864953f 0x133a585c4911fe5 0x2d8654891710922)) (q (w 0x3eb25d4c0f9000d 0x1aa425d849b032a 0x5625f0c55f09fe 0x47c4014cfd960a) (w 0x1c5f0888a9007 0x3f40074ba99752 0x2c9c1374be181da 0x126c7448f3884df))) (q (q (w 0x3e470c8d9102aa 0x4c26bbc00709fe 0x3e470c849b0986 0x3d8a6cfc00709fe) (w 0x27d42de4e038812 0x17cc70184cf0ae2 0x12646cf805300a2 0x364434884870d36)) (q (w 0x157c5d480f91c32 0x35dc084800709fe 0x20a47e0469b9116 0x157c30185c50866) (w 0x207a5d4c74709fe 0x2a7c554481fa252 0x10cc1fa4d7784e6 0xbac5ca85671b3f))))) (q (q (q (q (w 0x3e42b68f209c07 0x3a7e35c914c9d13 0x220a763c0d31551 0x11448444ee399ae) (w 0x3c86188887e9e0b 0xd32798c1af0545 0x368a1a6c1e903d6 0x24a47804f3f8a0a)) (q (w 0x191466e4f01862a 0x2b1256dc6d915b6 0x3341454ac583d2 0x2eda66ec6a1097e) (w 0x218a7b1c2c30372 0x104425c4fad80ca 0x1b64354894b108e 0x3eee0d08ba89f63))) (q (q (w 0x2b627f9c697096d 0x3c2470c90ef82fe 0xaa2784c55f09f6 0x1a5c18886a917c6) (w 0x2efc7ce42a99396 0x3e76247891697c7 0xa2c35085f90d81 0xe642ea800b0b8e)) (q (w 0xa6406984bf06fa 0x363c37f860905d6 0x1aa41f886db0932 0x19d2145c1ed0abe) (w 0xa2c1fa861b08ea 0x363a145c2690c06 0x157c35486db0cce 0x21d479e886c8ccf)))) (q (q (q (w 0xcbc6a785d88d83 0x6a43608fd501aa 0xa6414b80d30356 0x186c6ee860305d6) (w 0x189c320866707ea 0x3eec26182730516 0x1aa42af8be30432 0xa2e43f82ad0e0e)) (q (w 0x180c59480850561 0x2dec89481c713da 0x2202042c1e904d2 0x157c5f180850516) (w 0xa2e2618fbb0d52 0x1302158d0e31bb9 0xbac763882921c6 0x157c27f88290562))) (q (q (w 0x2ea2158c60310ca 0xac443384c1832a 0x176669b83f48563 0xfd42cc84750b75) (w 0x157c27f88290bb2 0xfd42c48bfc8b33 0x34dc42286b913de 0x17662af887d10d2)) (q (w 0xac42ec86030b31 0x411439542b18986 0x394416f81ef0c8a 0xb7e1fa84990b12) (w 0x3814563816b19b1 0xfd424c85891ca2 0x266c42282df1136 0x157c35486d91a6e)))))) (q (q (q (q (q (w 0x36c7f7876885bf 0x4394440459981aa 0x22542af86a91336 0x19067c782ba8bb3) (w 0x20da333cb6d0285 0x3ba425f49ed8f66 0x8ec222816d078e 0x1ad439581d91d6e)) (q (w 0x3354321858f0d22 0x157c35486d91336 0x1f0a1e3c46b07de 0x50419483250b32) (w 0x44c7ea8e17027a 0xf1c44a459984e6 0x40e46c843c78986 0x157c27f8dfb01fe))) (q (q (w 0xf1e30183c69653 0x24b627f81a11259 0x171452f8e5307e9 0x157c35484ff0342) (w 0x13fc0d0843294bf 0x1aa4880892c96f7 0x144a496c6d90abe 0x2ff6454881921de)) (q (w 0x3cc5fb8bb9001d 0x436478d8bd3174a 0x452418889cb04fe 0x2fde37288a9117a) (w 0x3ec266cc19b1f55 0x363e2af84ff01f2 0x3ffc58d83231141 0x119c2dd48a18226)))) (q (q (q (w 0x2d4c0b688489ca7 0x2dec52f484989f6 0x188c6ee4a5f8abe 0x211c34c83111e62) (w 0x26f2763c6a90abe 0xbac71f4ee98a0a 0x38fe35486ff0976 0x157c354816d1335)) (q (w 0x163e2c78c409e63 0x134a620c0db13a5 0x228608988a10ae2 0x21fa7d5c32f0f85) (w 0x385c7d0503996de 0x369a8a0c681208b 0x3f4c25d81510936 0x172464a4da78a06))) (q (q (w 0x109476e83b0a293 0xadc52085e7044a 0x45c4958717159a 0x3b2e2bc8ecb0656) (w 0x44f44198293191d 0x3a2443e429386c2 0x3a265858a909067 0x276459182d90665)) (q (w 0x32ce3648cb285b3 0x3b7659186792119 0x245a7c6c4871f19 0x1bfa846cb230cf2) (w 0x2eb27f9c6a91fe6 0x3152659cb231966 0x1a5c57b84bf0a06 0x64c77a817d1c2a))))) (q (q (q (q (w 0xc5c2b686a901f2 0x7043da87e4a29b 0xeb4110811305b2 0x30e459d89d9130a) (w 0x92c7c547b58c52 0x327a8aac36106b6 0x203c3b489171f72 0x61417991c315ba)) (q (w 0x4344fd832d0da2 0x339a7dcc48f099e 0x1532673c56d020a 0x455e6518f919f22) (w 0x140c25d8f8d1b4d 0x15b477a8e149b4f 0x18ac1d589569f1b 0x45be24884d0a2c7))) (q (q (w 0x45c607c81911f19 0x42b44ec822105b1 0x1c44114863885b3 0x463e33c892b2307) (w 0x134a6d3c0f91b4d 0x245c1d2867d2352 0x1a3c5dc8ba4a33f 0x335c44a4ba584fe)) (q (w 0x2aa40d4918c9773 0x45328c6c2731346 0x1ccc44a514d93a2 0xbac54f913ca347) (w 0x15b47df86ff0432 0x62c36c86a91106 0x46648a68b0b0266 0x40e444a873304e6)))) (q (q (q (w 0x89450d4a9fa346 0x298c19582f30e2e 0x18e250dcc711aee 0x245c7e381c313da) (w 0x1c5c4958117044a 0x220c1958a311ffa 0x3f1e54f8655229a 0x2a7c7e38ecb1105)) (q (w 0x46254fc655229a 0xf424887b70ed6 0x2d1448b919f16f2 0x1ec44028f069d97) (w 0x201648b919f091e 0x225444086b915b5 0xd142b68fbe9f8f 0x1ccc35488811f8e))) (q (q (w 0x20028d1c8951f8f 0x19e424787b320ba 0x294a8d2c917233e 0x3b2e54f81331d96) (w 0x327a8d5ca9f2345 0x1eec40691c31ab2 0x1e3e3c5878f0ed6 0x45e434185e115b9)) (q (w 0x1e3c08c80b90186 0x133c266832d007e 0x123c36889fb1efa 0x4cc4418c711f22) (w 0x169c2d58f0b0caa 0xf8c43f40c39f0e 0x62c37280c30233 0x46ac7658a9f229a))))))) (q (q (q (q (q (q (w 0x1e3e6d388848187 0x30c0bf880d8ada 0x3db4061c6a91d96 0x223c666878e953f) (w 0x14dc2d580c30d52 0x5523c7ca9f0b4e 0x2b7607c8a9f942e 0x21fa64fd0ff0531)) (q (w 0x4467c4ccd81fe 0xbac36c84188023 0x1b948c68299119e 0x7f4548441984e6) (w 0x1064155889883fb 0x3e47a083a703fa 0x2c2c0bf81330316 0x223c22c85a50a6e))) (q (q (w 0x4534061878f0d52 0x1b643ac88328833 0x2aa450d82eb1ce6 0x166c36186a90316) (w 0x169429b8b0b02fe 0x20cc155887e9067 0x3d041d283a703fa 0x2c2c0bf81330316)) (q (w 0x223c22c85a50a6e 0x10648a680c30d52 0x420fec0f90f1e 0x200c0a7800f0212) (w 0x2204446807d1b62 0xe941cf817f1d52 0x169429b86a91e82 0x223c44180f908b2)))) (q (q (q (w 0x1e3c061914d03fa 0x1aa43c7817f101a 0x30e180887e8023 0x42d20fec0cf0261) (w 0x41c45ce42ab822a 0x2edc79e85c90376 0x442bc8bb88603 0xc0444644199106)) (q (w 0x3dc436c87331c0a 0x15dc2bc85710986 0xc0600886550ae6 0xbac8c98e9322a9) (w 0x3e340d5906f1eb6 0x31e48ab8f9101f2 0x1b6422c8ee50b5a 0x130c3728f71111e))) (q (q (w 0x15dc09986a90316 0xc0420c80110ae6 0xca4192908e8603 0x355220cc9470576) (w 0x3cf45db87d5044a 0xc0618081188f1f 0x3dc43d7c7af1101 0x200e00885710986)) (q (w 0xf648388ef91e9d 0x3cf45db85c90c5a 0x32a2406c459074a 0x3e44651860d034a) (w 0x1f4406888d039e 0x116477285ad109a 0x62c3728881111e 0x1aa48d185730aee))))) (q (q (q (q (w 0xc0440180110af2 0x442618f710db2 0xe94844878e8603 0x19543998e05111a) (w 0x177c303480d8db2 0x45c54848338792 0x1cbc19182b9182e 0x20cc44686b50c96)) (q (w 0x292455482970036 0x15b407c8f8d1ce6 0x62c406888f06c6 0x15c409986c30d52) (w 0x5fc2b985770af2 0x1b6400883010b42 0xaac8b7436384e6 0xe241c08fcb0ec6))) (q (q (w 0x20ce1d28b7707a6 0x45621b1c3630231 0x19c3b987610922 0x2ddc1e983d9002e) (w 0xd8c5894899874a 0x200e40183638022 0x954327823f15e5 0x1f418f8a491f9e)) (q (w 0x22044068ea922e2 0x15c436c83c90b36 0x16842b985770af2 0xd8c18080111006) (w 0xc0600884c31ee2 0x38fc17590930619 0x1aa4261873319b6 0x2ac41ad430d8db2)))) (q (q (q (w 0x197c17586910c4e 0x183407c8f8d15ee 0x223c7728f9118f2 0x1b942d68537061a) (w 0x15dc2b886a90316 0x9cc77186d90ae6 0x4418088850a06 0xd8e1809184861b)) (q (w 0x1ff48aa82eb22e1 0x223c7728455109a 0x15dc354830d06c6 0x4477186d90ae6) (w 0x3efc04d800e861b 0x1dc059856d2296 0x140c041826b08fe 0x5fc35488851d52))) (q (q (w 0x3b8c18683010e66 0x12c23483f480ef 0x2924007849904aa 0x45c40a88af71fa6) (w 0x15b407c914b1f02 0x221475485030106 0xc3403b86d902fe 0x3dc408c8ee30602)) (q (w 0x3f1a03bc0110986 0xc3600880770af2 0x223c7728c791d79 0x1b643548885061a) (w 0x15c418080770f5e 0x130c0088f710022 0x197c2018f908023 0x36c06a876c80ef)))))) (q (q (q (q (q (w 0x1f5400e906a8603 0x70c03187b11e86 0x1041d2839f1f1e 0x30c425a84b8861b) (w 0x21921b1c1050ada 0x123c78344698022 0x11fe2d585a7099e 0x2c6c31d84591065)) (q (w 0x43ea25ac577074a 0x3b9431d8b1b098a 0x15cc36b84b51f36 0x20d440b847f0aee) (w 0x3e3c3b0875d0ed2 0x35419483251fde 0x3f540a082bb01b6 0x1b9423481131be6))) (q (q (w 0x1b6438386a90316 0x3b8c7558ee304e6 0x2c2c073447f8022 0x1ccc5b744b58026) (w 0x1b5e23f887f111e 0x1eec601824b135d 0xf2403487730ef2 0xc7470a83630a2e)) (q (w 0x166c35484c310fe 0x1dc2d643638caa 0x884192836280ef 0x3b940738f5d1832) (w 0x4c25a85730dae 0x44c6f981411fde 0x1b0c354818b08d2 0x11fc0088ee30db2)))) (q (q (q (w 0x614673886686c7 0x3b8c23f836302fe 0x27b40e143638022 0x261421285e7231e) (w 0x134c02084cf112a 0x1fe43db447f8226 0x2c8c0e183b1096b 0xc3423f88951b8a)) (q (w 0x8840208679091e 0x3a5c58584d3099e 0x11a408983631d6a 0xc361b184c31ee2) (w 0x6e42f28d53227d 0xd841478c8e86c7 0x28da23fc65b0cae 0x1ae413f831b1d3a))) (q (q (w 0x19f426285e88daf 0x124406d8f9a9007 0xeb4267813d0282 0x469444a480d89a6) (w 0x36c6524833861a 0x169c267813d091e 0x20cc8c248679f0e 0x20ce4478ee31f0e)) (q (w 0x18a43f08f7d0fa9 0x20cc226889505b2 0x3b8c18685ab1f0e 0x1f860088007111a) (w 0x2b6a419c30d1101 0x336c17584050646 0x1ae423486a90e66 0x113c01d8866935f))))) (q (q (q (q (w 0x16ac406814109a6 0x123c64a8f9290cf 0x26bc44749ed8cfa 0x1f842d385371066) (w 0x13342478f92935f 0x2ac677884689437 0x406c0f882451f41 0x17ac1b1832313de)) (q (w 0x1484341827508fe 0x132422685c91f26 0x424186818b0dca 0x3e1c50d84690222) (w 0x3b944068ab1089a 0x16ac2d388050d52 0x1b940c5830d08d2 0x21fc3f089af0db2))) (q (q (w 0x1784149868286c7 0x27ec7be8fb9065a 0x132408888df18e2 0x3e1c4338f930a42) (w 0x1b940c583ab0b56 0x6ac04b447f8b4e 0x180c23f409795d2 0x169c2d5830d100a)) (q (w 0x223c372818b08d2 0x1484591889488ff 0x2464266847f1f26 0x3e1c0c586e513da) (w 0xd8c43f85a70b56 0x44003888d0fc2 0x5441591a886c7 0x4f40a184cb1b92)))) (q (q (q (w 0x15cc2bb8f9088ff 0x15cc2bb80768a43 0x11fe3dc847e80ef 0x11fc06d80d5219d) (w 0x15cc601807688ff 0x1eba03bc80308fe 0x45da23fc571061a 0x11fc7b845e1862e)) (q (w 0x223a23fc3630986 0xd8c2bc830d1f8e 0x1ebe1b184c31ee2 0xffc3f0c4031935) (w 0x62c1b185ad0a42 0x470c1b045218dca 0x148422a865b0ffa 0x62c37280770c5a))) (q (q (w 0xd8c2b98577061a 0x21fc3d7846908fe 0x1de0088007111a 0x17540d2837d13e1) (w 0x1aa43818609191e 0x5c2ee43638b92 0xf8c03b447f802a 0x1dc0c28ee280ef)) (q (w 0x27e4447452188d2 0x614441817f062e 0x2a923d7c46900ee 0x3b74402c8631846) (w 0xf474a480d862e 0x42b44c28c650fca 0x15b43148cb305b2 0x195440688cf0eb2)))))))) (q (q (q (q (q (q (w 0x1b0c35485210f5e 0x6140bf830d0b36 0x20cc23480770306 0x233c18b880485b3) (w 0x14860bf85791dc6 0x1c29082d91119 0x60c0c2830d0022 0x461f1846900ee)) (q (w 0x3d2c2b886951e11 0x1de3a381130abe 0x3ec48808f310b89 0x157c35486d90e6a) (w 0x202c863846085b3 0x18343fe87d5213a 0xc3633086630c1e 0x222a1f1c9b310f9))) (q (q (w 0x3eec44144698022 0x297a290c46910ca 0x130c441874b125a 0x3fca290c52108d2) (w 0x1a5676383110726 0x3362290c52110c9 0x1aa47ea8323062e 0x402c44047af8abe)) (q (w 0x1702402c7af112a 0x11ac120844121f2 0x2f8c14581b90c8e 0x44c7ea82bb0646) (w 0x4436186a904e6 0x90614682690abe 0x130c5f180851101 0xa342af81330d52)))) (q (q (q (w 0x2282042c8050482 0x1bd443f4241958e 0x5842348521010a 0x1eba042c8830022) (w 0x1c3c5bc41618e96 0x17d445b428b9e7a 0x22541138441915a 0x17d4452416182c2)) (q (w 0x43bc15446479136 0x44c5fe86471032 0xaa63a58cd70abe 0x1bd63a5855f17ed) (w 0x27240798ba5001d 0x325c86c8bd31e36 0xaa437a84410c8e 0x11a466b855f02c2))) (q (q (w 0x1ec413b876082c3 0x42dc38681c10d06 0x2d4c21990a48553 0x1ed42658c388883) (w 0x1a52323c88f027a 0x1a5627d874b0abe 0x11040bf86471771 0x24d4069855f0d52)) (q (w 0x11a40b0874b09f6 0x21644180850a42 0x405c38484c70d05 0x2e220b0c5c91e7a) (w 0xacc0b044419852 0x3dfa0b0cbb70882 0x3d6c7ab42b38996 0xad45bc8b89091e))))) (q (q (q (q (w 0x1da41558d4c8a43 0x191e1928f8b0f7e 0x237c8b18521176d 0x3e32290c32b121e) (w 0x276c6bb869705d6 0x62c2908c1701f2 0x46f237acb770022 0x225472b810901f2)) (q (w 0x13fc00889f50dea 0x34140aa46f58982 0xe942208d910212 0x13fc0c588df07c6) (w 0x30e415989d887c7 0x58446c86290567 0x586008852107c6 0x218a1f1c32b1129))) (q (q (w 0x3fac0bf819f179e 0xaca384c90f1152 0x3faa159c8a51146 0xf8c38482b31906) (w 0x130416c86f502c2 0x58623484ff010a 0xac63a383c70561 0x37d2159c74716dd)) (q (w 0x326c1ac81f3003e 0x266c30482eb191e 0xf8e2af86a91d06 0xac20b0c16110c9) (w 0x35ec14542b18566 0x22043018885176e 0x3f142dd428b8646 0x20a444290170ae2)))) (q (q (q (w 0x180c27f87470abe 0x11a415888650516 0xb6444a428b82c2 0xb66145846909fe) (w 0x211c31388490d81 0x1cd44cd88451b1a 0xb64434887d0db2 0x584234855f0d52)) (q (w 0x7cc5d642d98516 0x3c4fa80708983 0x20c7e98a9f01da 0x4427f888114ca) (w 0x92c5d640718abe 0x3df41d68fa1207a 0x18a461c91631676 0x2192360c32d064e))) (q (q (w 0x58414582d900e2 0x440c7ff407188d2 0x41120b0c1130656 0x255c38883ad0cf6) (w 0xa2e19683271676 0x134c2668caf2281 0x36c88942d98bce 0x200c1d682a91f42)) (q (w 0x17243878b3b12ae 0x2a1a154c32d064e 0x18d470b8caf021a 0x1c5c6388acd0942) (w 0x237a250cacd20aa 0x353a16fc74705be 0x385c16f8f2f1882 0x1d1c1e3828d04e6)))))) (q (q (q (q (q (w 0x1c4042846900ee 0xacc12088a885bf 0x1dc19282df0483 0x172485b84690e8e) (w 0x11a42ec808500e2 0x1dc7ea82408567 0xacc03884690e8e 0x3d8203bc4690bb2)) (q (w 0x133c4a184911c2e 0x323c20082928483 0x45f40d481350bb6 0x1da4341909d2386) (w 0xeb4120810d0992 0xa2c38582d90bda 0xcb419385c902c2 0x25c06d917e8483))) (q (q (w 0x58415482410002 0x2132120c6550b92 0x131c09e428b8492 0x1b2414782950d06) (w 0xbac17686ff1532 0x17241af835b191a 0xa4c0c0828a8527 0x12842b8857f0afa)) (q (w 0x9043a3855f0d52 0x18c67a42418dca 0x9043a390388517 0x1c4042846900ee) (w 0x35406d876880ef 0xd4c70b82991f16 0x9065bb859904e6 0x2cec4ab83ad1f29)))) (q (q (q (w 0x4441d684d28527 0xace2488f508553 0xb6604b80db0ef9 0x63613b80d50319) (w 0x1edc0c682d90525 0x2cec4ab83ad0382 0xd8a0c6c5c9216e 0xa4e2b6831d020a)) (q (w 0xb661d28f2f2059 0x906042824100e1 0x1a0a16fc2931149 0x2c2c13d8f570a4e) (w 0xe443f6875d0922 0x326c1d283f7003e 0x18244508847191e 0x1aa40c58e830e6a))) (q (q (w 0x2ddc2af85c90022 0xa4c4544363a2c6 0x30c2149c2df06c6 0x1b6429088a909f6) (w 0x4412082930d2e 0x1dc042807108d2 0x189c6c688808483 0x157c39a8845031a)) (q (w 0x90444a808500e2 0x1b5c440418d88d2 0x157c354899b10fe 0x11a4120818d112a) (w 0x363476280b0831b 0x5fc0c08881109a 0x3c7c1ac835b0486 0x266c422910105d6))))) (q (q (w 0x1aa436c8e830e6a 0x3f54120c8950abe 0x214038807708d2 0x2ddc1f14293831a) (w 0x66423e42df9832 0x431c27d886306c7 0x15c416f890f11be 0x157c0898eb50882)) (w 0x11a40c682930482 0x63603b808500e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1139537711398584407),(8,1139527811834060887),(16,8120885333),(23,108312298430598),(35,74356907723996135383269511),(39,1035941177416278159),(42,1035941177416278183),(44,144128933447737351),(45,508946894765039623),(53,140750441865376),(56,76473044552232449690230808),(58,9799082121),(59,76473450457213843708633175),(63,972868239959990420),(66,9335011834545029439552),(67,5839167540),(75,441381902688133125),(76,1107991623890297013),(82,5476443726140886613743508215889926),(83,9408979025203170083004),(84,6382978816356022435886),(87,515045322516465967765447049350),(94,633902378470293668717298966711),(97,1008923427472613428),(101,4685909891719199383577),(104,5152252032179510946872818144542867),(113,77075994693949071583117448),(115,3099287203109908037636),(140,16980287540),(141,84023517582450822507331602),(155,1892424),(163,1324114919993819142),(176,4685936913316963606553),(177,1126021967399051411),(197,16979255381),(198,76473044552235199677390935),(218,12148121733),(226,14905541230836763238432),(228,7121280978200852373639),(229,123160269340877),(233,1040435979809603759),(236,76473450434700800018735264),(243,220455974060076),(254,963870386218524806),(256,8993669139),(258,77078356138422375678320790),(259,77077322904563873509220500),(261,76775866442592144233513108),(262,1098977826827509908),(265,139104932864213),(273,30239925592079),(275,139103321989303),(278,136904298733751),(284,1108016912255041711),(292,9335137992517187502225),(294,508942496047505425),(299,106115355779217),(301,72845455265533976401526924),(311,9372026958920956649616),(318,490925348289396781),(324,626472017819337755739647475859),(325,40136872239109),(335,436899746289295377),(336,103366241058964),(340,463922444504342535),(341,1787976884513071108),(344,76473450434695845907193880),(345,51682885181459),(352,104465886920854),(356,1107989974220185750),(357,572007736318550042),(362,418877101442646084),(363,4021678471983831351342),(364,255045269985431156330751639556),(371,9445881518899099820187),(372,490934695480574020),(381,1040432131384664214),(383,139100368961689),(384,1842001386330562566),(388,572025878663061566),(389,100609542119447),(390,21103786617746578304325508324781326361),(400,9298023808193998979227),(411,4686035998007800537120),(412,2039910),(414,1153027620096893103),(420,9371810785588281720979),(422,139650796011693),(426,127005875413142),(430,7423676388582859890083266424193084),(433,8302034753247350694033),(435,364833905914200072),(436,38387158331941710465277956),(438,508942495712141344),(454,1139534413736353945),(458,66498890031625530464845957),(475,1040445326731427912),(501,562996687028002841),(502,224306412503116),(514,436884902144081945),(521,109964384379012),(524,252559415088166880182555295750),(531,869299194305052817),(533,508963389318815791),(534,1153054008711561404),(535,38387453479846891496267846),(537,9445746396616225054880),(544,3800421132488084480022),(564,1139533865322225751),(566,123709689569425),(575,7247831045),(586,15052948535398095282194),(594,4501446957881608413234),(602,2679079),(604,990910679573102740),(608,4685981960860659458085),(622,999917878962077846),(625,1013428127551529110),(643,1148554810553540809),(646,977347095474798616),(647,123152148201544),(648,37783101318059662709833774),(649,9445872497404247711892),(657,3542193743102302847003),(662,77077544414117043620905126),(665,122608030015634),(690,123709890969806),(706,12913288357382778961998),(711,1148557008704381135),(714,51683154124822),(727,9445872513900344991932),(729,69825095983126),(731,1324114369768120326),(752,1139516821348810801),(762,572019281995948105),(777,7969714099904673005700),(780,13429788193592569331780),(800,252556392589118862280223670276),(803,17115575176317557277088818839498670084),(806,2951807851951936446485),(819,6494001601646006837268),(820,6715299436706505596949),(821,9408979023553701093557),(823,1148557009375568055),(825,77682376033604957558128776),(842,76473413541207703522123957),(845,9335092949921024442455),(864,38387564200843729393147958),(874,1157565307067269232),(875,1148557005885464757),(880,140204578291884),(881,74357940935341591244529842),(883,712789),(884,1085491218207924384),(896,1153060608667254972),(898,382838957635182617),(917,1153061708313116862),(918,1135017065582338117),(929,58337533764408135539343493),(942,213856219611140),(943,391858252256043033),(944,216055242866692),(945,218254266122244),(946,563009333223923732),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,7748447747163028619411),(954,3252489),(955,3318025),(956,3350793),(957,132503365795894),(959,3318031),(961,562985691710447648),(962,3252501),(963,56631425687559),(964,8486515684436188381248),(966,3252503),(967,311994743623299689876092977225),(968,139104663568468),(969,10847180967928700190726),(970,3219739),(972,3318043),(973,3350811),(976,3318049),(977,17114603713),(979,2400521),(980,3252517),(982,3350821),(985,3252519),(988,3350823),(989,216057927548972),(990,14646976032994075500562),(991,217707194990636),(992,572024230469156911),(993,222105241501740),(994,224854020571180),(999,3350833),(1000,436884899660726280),(1001,213861052039244),(1002,216060075294796),(1003,220458121805900),(1005,216060075130907),(1007,3350845),(1008,56631090585668),(1012,3350847),(1013,1121499673590669445),(1016,3187015),(1018,3252551),(1019,3285319),(1020,3318087),(1022,222657145061452),(1023,27204004159657838140555282),(1024,217709342736460),(1027,563012083076792388),(1031,3318097),(1033,3318109),(1034,3318111),(1036,1139534413736353952),(1038,4575224926977527496780),(1039,1040437629076996246),(1044,1139531116745236680),(1047,37480832969667857997201452),(1052,140202833862860),(1053,66498890031621678616952966),(1056,18135842856281024290144260),(1057,6752183940748373975134),(1058,9445881522747256512685),(1059,77380587633871627583455436),(1065,91270472073265),(1099,77380661380311125580972207),(1100,31133049948873632765902864),(1102,84122639433780),(1163,463922444504809545),(1164,463924093772251215),(1165,12617949317),(1166,69827377741886),(1167,51682885672982),(1168,779213455983067284),(1169,68725181653069),(1170,59379332751396),(1171,10268852361),(1172,140200686117036),(1173,69825297276990),(1175,382838957366747161),(1176,9408812373322977894598),(1177,382835107532316694),(1178,77380587588825184338616468),(1179,391843406298685460),(1180,572024230469492798),(1181,1153061708313116883),(1182,1148518522240204950),(1183,8117549265121833009292),(1184,67624126308374),(1186,117107988676740),(1187,34088551882774),(1188,1148557009912430812),(1189,9445881522748330311893),(1190,1157557610485874752),(1191,9408852906269715611798),(1192,99516071190662),(1193,135802303979668),(1194,1157562001754161216),(1195,7382818886),(1196,9408979022453518598337),(1197,1080973868241920017),(1198,1157562001888608320),(1199,192970331111500),(1200,106113677860960),(1201,99517480599705),(1202,1148557007965921461),(1203,77077323035185857238147232),(1204,563003285574426697),(1205,977365238222078024),(1206,123705863905344),(1207,54432134520902),(1208,1157494381789249600),(1209,136901412061238),(1210,100063611781174),(1211,46734814814244),(1212,2039880),(1213,983112),(1214,8006751703236677795904),(1215,8523364151435908554902),(1216,69827377872990),(1217,1139547611433017560),(1218,572017632124526614),(1219,968384434159108228),(1220,73752777004220180550230217),(1221,4685981958111276572727),(1222,2361467000100808409132),(1223,8855247886883912065045),(1224,572024227247915055),(1225,69827377872958),(1226,77380661434362020106969276),(1227,572024229194113079),(1228,572025878461554743),(1229,9408979022453115945148),(1230,10805780544),(1231,972861642218995776),(1232,12953534641),(1233,30240126828564),(1234,8117540287063462060180),(1235,1153054008711544992),(1236,572019282331172911),(1237,1139543211977023641),(1238,9335178535359059820653),(1240,139104663273524),(1242,3320765255823988736044),(1243,1148550412171165868),(1244,1153058410180911319),(1245,118209782366343),(1246,1153058410180837559),(1247,134153036538003),(1248,1098995419684708499),(1249,117110136283270),(1250,1148522920622334100),(1251,1107986125593690175),(1252,9335178524913699397813),(1253,9445872513898734166197),(1254,990910129817165977),(1255,563012080727760913),(1256,139104395731097),(1257,40135731347461),(1258,1153060609606779061),(1259,77380587606836832189685934),(1260,572019281996005438),(1261,1139529467276443796),(1262,14832804046),(1263,1098981675453816980),(1264,105015844151461),(1265,9445872508950931939516),(1266,1153060609002676412),(1267,972894631259349139),(1268,100617327526020),(1269,572024227046481959),(1271,140200551833772),(1273,88520954478656),(1274,10805780576),(1275,1153060607593250925),(1277,69825498669118),(1278,116010759012502),(1279,1139534415481462938),(1280,77380587521269540660576461),(1281,1148518522441351303),(1282,139103053660364),(1283,46733808001044),(1284,1148554810553467073),(1285,1153060609606820021),(1286,73752518749803148616515732),(1287,968358042658717828),(1288,118207768879236),(1289,968374537145335958),(1290,7379517331350749626388),(1291,100615582834820),(1292,572010484829126688),(1294,1153060605781213337),(1295,68727060791356),(1296,972894631259349140),(1297,69827377725500),(1298,571992890495352870),(1299,84122639843460),(1300,10268876934),(1301,972865490711019653),(1302,201766424133708),(1303,33854018585810625662386222),(1304,572008834085085206),(1305,9445881522749001547998),(1306,3320765255821304053764),(1307,139100905971886),(1308,9002970490152766570589),(1309,32989040255012),(1310,563012083076530212),(1311,1121496924677243028),(1312,572010484829143110),(1313,571992890495336480),(1314,56628540219439),(1315,34088551882790),(1316,16980091054),(1317,16980353230),(1318,13825794191),(1319,7248437316),(1320,59379802611780),(1321,1974374),(1322,12147925126),(1323,75566866777478066511241399),(1324,5192925800084979504328948749828302),(1325,140200014872726),(1326,139100503318661),(1328,69827377856604),(1329,571992890495377446),(1331,16712114228),(1332,900825484295184448),(1333,4685909894469454929945),(1334,9445602264932790042685),(1335,1080963974516547638),(1336,508960090381426720),(1337,4685909891719534927897),(1338,563017031214440493),(1339,38388007008284184792236081),(1340,83015275585544),(1341,508960090515251217),(1342,50583239802953),(1343,130300517498972),(1344,4612068860133533720601),(1345,4612122914324849532953),(1346,4686035998007666155573),(1347,2140029502323630850052),(1348,563009333559468052),(1349,508960090381033489),(1350,414377898519330836),(1351,1080973870121197640),(1352,3099161102320341663748),(1353,201764276387884),(1354,900819986737045558),(1355,563017029805252677),(1357,1098981675453816996),(1358,34155917900213722808369156),(1359,7969817682696907849860),(1360,382836208453320729),(1361,62129655373872),(1363,67623992074260),(1364,32989040254996),(1365,562985691240636436),(1366,50583239729172),(1367,508960089106333764),(1369,563012082338537492),(1370,8255275076),(1371,106115557138606),(1372,12685058222),(1373,68725651431484),(1374,563000536661000252),(1375,105559626096665),(1376,4169401060404647960601),(1377,46734613487686),(1378,105565935550637),(1380,382835108740366361),(1381,900799097895395409),(1382,69825297104947),(1383,58337681351875366213795860),(1384,4169387546856986427396),(1385,69827377897564),(1386,9297595910147929448473),(1387,9408979025202901385388),(1388,81915763957782),(1390,7969952807178738925700),(1391,30240126844950),(1392,139103053717710),(1393,117112149426308),(1394,391851654179504150),(1395,391851654179504153),(1396,238708374114467845),(1397,7674638263316085088398),(1398,563000534983155732),(1399,4686036006804967399511),(1400,9445881522748665733303),(1402,936832844864536709),(1404,1143983031003390005),(1405,33854018585804027250196524),(1406,999917329071923353),(1407,563017031214342189),(1408,4649007398023202455628),(1409,53199193175658590463164552),(1410,84122438541446),(1411,1013420427815624852),(1412,83023128215684),(1413,51682885427219),(1414,16107151469),(1415,131954817900625),(1416,508960090515800137),(1418,562985691106377760),(1419,9002984003701568995476),(1420,60480052420678),(1421,495452589698629654),(1422,9445881489759759761553),(1423,633902378470275642222282490038),(1424,508946894765105169),(1425,572024230469492830),(1426,1153058410315129045),(1427,139650863194285),(1428,76472860084837348837597337),(1429,3800452665382795665433),(1430,1121530462735098049),(1431,74357239914028594649227462),(1432,9076811514592278274246),(1433,972895730301067411),(1434,968374535333134468),(1435,9408965501208202059959),(1436,12953559214),(1437,7382818854),(1438,1153045212618424494),(1439,1107994922022486151),(1440,6678387956154433765413),(1441,38387490413869084560539692),(1442,463922444504735782),(1443,69826572509222),(1444,73752444805181622010978437),(1445,1148550409084117152),(1446,68727060881476),(1447,4685981961960171290686),(1448,77379554481080115515695264),(1449,77380587521266241387438240),(1450,139104261497021),(1451,77380144799408473029337248),(1452,9445746396066469306528),(1453,972888031169290373),(1454,68727664943164),(1455,9076870067985174544455),(1456,232759024621524321824216760324),(1457,105011884302430),(1458,68727060594724),(1459,136901412388918),(1460,2535581007851702181247616450461702),(1461,9445602264932722991264),(1462,96768164659209),(1464,572024230469533743),(1465,5192923331761572848947962674905248),(1466,1139543209829392544),(1467,56630687752199),(1468,463922444504735766),(1469,77379554481078466382405785),(1470,1148544911525994674),(1471,9076811516241478590614),(1472,103366240837765),(1473,103366240018453),(1474,8855473099851636269140),(1475,8855401035659521876039),(1476,463918595878494230),(1477,9187437930889862357145),(1478,124807187701924),(1479,508946894630821896),(1480,968391031027835033),(1481,77380661420849018577494191),(1482,77380587521266241387331744),(1483,8302021240249378193558),(1484,3800421139085892444185),(1485,1040432131183132807),(1486,38085295888482371839295534),(1487,628947897897755379059177734292),(1488,9445881522745175892149),(1489,1107986125795221654),(1491,117659959222405),(1492,9335137992516583030937),(1493,14647138180724011745284),(1494,572019282331623472),(1495,9076622334264896897075),(1496,508966136420106257),(1497,1148518522441531542),(1498,6912786470),(1499,56630687899686),(1501,1139534415213011092),(1502,1148555909729329329),(1503,139101174472878),(1504,1324114371378864147),(1505,9445881518900173586611),(1506,73752444949314401467441285),(1507,77380661420849021329326279),(1508,77380661402831873436532908),(1509,1121499673590669476),(1510,1121500773102297223),(1512,7969817686545534091396),(1513,117110270763141),(1514,1098978926540259461),(1515,1139511323186593925),(1516,100616522317956),(1517,9408924968811891458255),(1518,42540427933790804778730343865813475538),(1519,9445881489758954578080),(1520,117108257235078),(1522,131400163344446),(1523,9261305965378909757502),(1524,1098981675319574661),(1525,14315051745353585434628),(1526,563009333223661589),(1527,3136320334185749331972),(1528,508960089106317320),(1529,846776241922678852),(1530,131957301944485),(1532,382843355748802580),(1533,140754200223957),(1535,1787959290313760772),(1536,869291495843684413),(1537,1837530776884428881),(1538,119860794851527),(1539,4685972948162437439538),(1540,155037179535383),(1541,62129789599821),(1542,9445881521099733065823),(1543,140752589430967),(1544,4685972947612547407904),(1545,212944427136656475319624056836),(1546,3173083187703512612868),(1547,47832917008403),(1548,34088551653395),(1549,53332421550148),(1550,572010485097603104),(1551,633902378470248625024578281678),(1552,549484239146860581),(1553,106115690905654),(1554,131957301944492),(1555,1148540514956067020),(1557,7969957318476893986949),(1558,4575080794195117850668),(1559,4575067281746565644332),(1561,38085258954455229361668140),(1562,9408812373322977894601),(1563,1139528917520589001),(1564,69826572509254),(1565,508950742988881957),(1566,69822679752751),(1567,1148557008100139191),(1569,508960090381459488),(1570,572019282331623504),(1571,12953329680),(1572,563003285440167968),(1573,69827377897532),(1574,2361457992901419450412),(1575,563012082338537508),(1576,4648867771589467684908),(1577,4648867771589669011500),(1578,13423386765),(1579,66498779337645890406359200),(1580,9335043411426850447508),(1581,990910129817329845),(1582,68725651243067),(1583,9408965508355497582782),(1584,118209782145156),(1585,69827176046639),(1586,69825296998447),(1587,9408979022453853921468),(1588,360328107061878801),(1589,33853465129440271045066768),(1590,33853243727977340482420752),(1591,1040453574143418569),(1592,69825297129531),(1593,25390246441303524251942918),(1594,9076798001594171465878),(1595,9408979023553701462238),(1596,10805780496),(1597,9408924967160811806901),(1598,167681563672652),(1599,30239858483222),(1600,15905357860),(1602,563000535318634528),(1603,8389304397),(1604,68725651284027),(1605,8389271629),(1606,6912614447),(1607,7248601124),(1608,3394583758413179699204),(1609,463924644064911433),(1610,463924644199129120),(1612,2271810629665761341908344792809481),(1613,7248601156),(1614,27203967239142594794635270),(1615,222852783929026279072388710420),(1616,9482446177196128600118),(1617,6241755172),(1618,2515249074903823188992562502352900),(1619,77380587498735597255950484),(1621,53882311516228),(1622,134702322122836),(1623,6912401415),(1624,9003002018100078477460),(1626,572024229395554336),(1627,572025876515348512),(1628,4612176961919565316133),(1629,68726725050428),(1630,108312969494662),(1631,216060074876946),(1632,436889300592959505),(1633,5172638446277990141194655717916862),(1634,1040449725718405270),(1635,990910129817288885),(1636,105011884277854),(1637,972895727079120967),(1638,117108257234996),(1639,5704917069),(1640,572024229395554366),(1641,69826370846779),(1642,9408979023553701355727),(1643,140204712829121),(1646,340323245631276408314010312469946798882996),(1647,563012081533132860),(1648,571992890025566240),(1649,4648863265240792809516),(1650,7969961829224622252167),(1652,9408979020803646873781),(1653,9076798001594171441302),(1654,314465183056012789434441646124),(1655,50583642480708),(1656,1842018978516606982),(1657,9408947495606255362220),(1659,117110941868213),(1661,34088820334614),(1662,7969714099905478410374),(1663,67103352950408152362049574),(1664,73752444949314404957192324),(1665,972894630923640979),(1667,1824027674583752780),(1668,1783495277937418316),(1669,1121517267924459668),(1670,1148557009912430780),(1671,68727060693040),(1672,77078245480477032680317118),(1673,563003286044188704),(1674,563003284902903825),(1675,815220258205507657),(1676,1130537659036631188),(1677,1153027620096835729),(1678,9076798001593969074199),(1679,9297978721614351212598),(1680,68727060594748),(1681,563012082338537540),(1682,106115020128404),(1683,981902929958609095),(1684,68726725247067),(1685,633902378359595187678180262094),(1686,1148557009912176828),(1687,65289669010057028514799751),(1688,126452360945775),(1689,8523395679932774531204),(1690,8117490733720645304465),(1691,9445881522748665798861),(1692,117110136520878),(1693,15053002578593220976646),(1694,277325772508900886745327173648),(1695,436892599463739424),(1696,463906499908198432),(1697,68726054035529),(1698,130305551278212),(1699,56631224819785),(1700,12027664488512367419431),(1701,463906499438460975),(1702,463901001544548359),(1703,2089231806845254059076751080964100),(1704,56631426162767),(1707,7674638256168252850309),(1708,292766964148076561),(1709,1107989974220161199),(1710,1148538315999994054),(1711,563009331411722260),(1712,6912770084),(1713,563017030878896181),(1714,1076486768202145926),(1715,131405062922374),(1716,1013431426489106636),(1717,123709890928846),(1718,73752777004220180550238404),(1719,119859250946199),(1720,1153058410180829337),(1721,572019282331312175),(1722,436900845800595473),(1723,25389656068923175989297158),(1724,571992890830938144),(1726,1098981675319574681),(1727,77379554490087314904653984),(1728,572025879736934494),(1729,1148554810553540824),(1730,9187451443338951557268),(1731,572025879736934448),(1732,7969898762884168753285),(1733,328776518169952263),(1735,77380661434356521273827481),(1736,9335065929974743072916),(1737,46734143701000),(1738,4990042282926429514369593045598345),(1739,563012080392216629),(1740,563012082002829365),(1741,15905603652),(1742,74357129233564152391721113),(1743,77379554481081215765545120),(1744,508960090515644448),(1745,1139547611432943809),(1746,7969961822626344386713),(1748,1035950523265114246),(1749,75264118746180302954217619),(1750,508963389319012425),(1751,9445881489759759859872),(1753,972865490711117959),(1754,959370086871089300),(1755,192965498683396),(1756,55312156700034667538595903),(1757,55313042283370591749333065),(1758,463922444504834121),(1759,720660063086321797),(1760,9076770979996407218326),(1761,1139547609352544449),(1762,572019281391935567),(1763,37480832969667857997201445),(1764,1842020078028251140),(1765,232759931426677612220204130308),(1766,633902378470266619079974944941),(1767,572019280922140745),(1768,1153027620096917649),(1769,9445881505702342967468),(1770,53881774612516),(1771,9408965514402811355326),(1772,9003024538847128756372),(1773,508946894630887441),(1774,9445872506202488479932),(1775,7969961830873688367239),(1776,563003285842878496),(1777,4612194978516762697760),(1778,77380144799411771564171424),(1779,52232909922324),(1780,77378373745324965554774164),(1781,9003002018649834406021),(1782,9187469459386929922181),(1783,3136216737647807332357),(1784,9002898420463094104198),(1785,436884899660742676),(1787,8117526774614507036806),(1788,9335178538107838931125),(1789,8302025742199402438809),(1790,77380144799411771899830473),(1791,990910679573143685),(1792,77077913344508114605703313),(1793,77380587521267341636927549),(1795,9445881514501254799550),(1796,9445881516150522241214),(1797,8523368657784919343254),(1798,139104060448961),(1799,972865490711134357),(1800,972888030699503764),(1801,77078097838972647616594086),(1803,35737685082157),(1804,9335065929974743187604),(1805,77379554490087314904318097),(1806,9076770979996205965462),(1807,1121518367436087446),(1808,720660063086346385),(1809,9002984002601856114836),(1810,9408879927867479834831),(1811,9408960992110882447510),(1812,562985691710398496),(1813,1121499673456427156),(1814,131398552535110),(1815,9445746397716005126337),(1816,9076798002144061571207),(1817,131957301747884),(1818,1121518367436087431),(1819,9335137999112780685444),(1820,328780366661992465),(1821,633902378359608698477062373582),(1822,4686035998007800373303),(1824,139102651064473),(1825,66498963782546636447826065),(1826,1130525566757953671),(1827,572025879736934462),(1828,77380661308244735987212496),(1829,9003002018649833898131),(1830,77380144857966262831538351),(1831,571992890830938160),(1832,9408852908469007302810),(1833,77379554490089514531938505),(1834,571992890495352854),(1835,571992890495377430),(1836,4685864843627626668057),(1837,6815166954715201037145109479039009),(1838,508967235931873297),(1839,9076798003793396162695),(1840,1153058410180829385),(1841,8892253978219376681096),(1842,6936696432327499325573),(1843,534855084371945943980223701127),(1844,4990042282019735149658621567631494),(1845,990898033041555609),(1846,9076694401208206639236),(1847,9076798003793396162710),(1848,130299711848496),(1850,7932955736241568268438),(1851,13503584177088541343783),(1852,140204713124056),(1853,1153058410315030681),(1854,463924642386616327),(1855,1148524020133838998),(1856,1139534415213011140),(1858,32989308690452),(1859,959366238378950809),(1860,232759024621528825423844130820),(1861,9445872506202152755387),(1862,1144037465621381325),(1863,3800470672084522532871),(1864,37782363340203724858834988),(1867,423386197419933718),(1868,2089249138005804045390101610545156),(1869,1040435979809603750),(1871,9445881522746383933623),(1872,38386715538020300621275180),(1873,10847149439983603335174),(1874,68727060840516),(1875,34155954870293305093595161),(1876,79171347292193),(1877,83569393803297),(1878,1139543212715376833),(1879,1842018980395655174),(1880,563003285440069692),(1881,123709689569481),(1882,423386197889835033),(1883,77380587633871626241040558),(1884,445903097857089556),(1885,563017029805056045),(1886,117111478550681),(1887,311980235037594166445973274646),(1888,8302034750497363517593),(1889,563000534513369133),(1892,20937105661722705870220209271324483606),(1894,77078356129421226556498138),(1895,463918596079820822),(1896,1107991623487602863),(1897,1148554810553540761),(1898,9408852905718818726041),(1899,725163660230271068),(1900,106115154436246),(1901,77380144799410672119685280),(1902,6752080350259691896919),(1903,1098994319703179412),(1904,4612068864532251320345),(1906,76473782561602588071436305),(1907,490936345016475718),(1908,9445854496201219956889),(1909,1148554810553540823),(1910,572025879535558743),(1911,563003285574426644),(1912,100061396803607),(1913,140754602696857),(1914,8855504629451168415892),(1915,1153027619291512985),(1917,508960089911697440),(1918,9261364524271848161428),(1919,1153060609606721724),(1920,9408979023553701093565),(1921,7969898751338826875028),(1922,53331481927750),(1926,1153060609539629209),(1927,972865490711117957),(1928,31133160660864922755940356),(1929,139104395829441),(1930,8117540287063126081677),(1931,66498890031621131545608340),(1932,30829859164184106292781062),(1934,1837521980522930254),(1936,139101174472756),(1937,255033179546521786635035754500),(1938,29140413743109),(1939,9408979023553500029150),(1940,1153060606586691772),(1941,1013429776953229457),(1942,47833453633555),(1943,463918595274121235),(1945,508960088569397265),(1946,33539064520742),(1947,604180029024783605412608123028),(1948,84122438541444),(1949,495452590436966473),(1950,60480052453449),(1951,9335174032858474356889),(1954,77078245471472032650027186),(1955,1139534415615705294),(1956,139103322218702),(1957,77380144799411771899814089),(1958,54432000286740),(1959,1324087980348203017),(1961,50583374045252),(1962,37480242588286357860892692),(1963,4649011904371877331020),(1964,62128984268868),(1965,62127977635913),(1966,47832447107091),(1967,563017029335531597),(1969,74355948493304299130642505),(1970,7969961813278951940243),(1971,8301994206003069091976),(1972,9408852905719624155286),(1973,463918595744276548),(1974,1080917243191697440),(1975,9445818456959444689056),(1976,139652338819167),(1977,53332421533776),(1978,62127776063527),(1979,1148541615004565708),(1980,67103352950413652806238343),(1981,1040455223679312073),(1982,69826371084375),(1983,572017629976780822),(1985,382851053470777349),(1986,38386900045993434027507756),(1987,53332622811168),(1988,240187571441019956135555612716),(1989,1819489987813892140),(1990,76473782543643171251028116),(1991,3763342978061292322820),(1992,4575211414528975290444),(1995,1148557009576796334),(1996,75566055071195379098886291),(1997,2656412220204165152772),(1998,463922444773285961),(1999,972865490711134353),(2000,2140065532221906542598),(2001,69822218338743175975985174),(2002,139104932864215),(2003,508967237542551600),(2004,572017632325853246),(2005,14905541203348301398060),(2006,9371594577064925274121),(2007,15089828479207433445385),(2009,9445602264933595480209),(2010,60480052158502),(2011,999917878961954963),(2014,3542193746401240399948),(2015,9445872510601608790190),(2016,1085491219885859022),(2017,572024230469533775),(2018,132506252427473),(2020,4575080794195117850661),(2021,1783478785128718412),(2022,13503521126143398363185),(2023,9408965508355497320620),(2024,4575080795294830805029),(2025,990909029500002437),(2026,391847256133115929),(2027,9076870067985174806711),(2028,81917307691044),(2029,307043285439372167850207330377),(2030,16711024712),(2031,9076766458802244731033),(2032,279794096063130213722599251974),(2033,382835107062530056),(2034,109409930715239),(2035,4685972946511357853718),(2036,7969952794534355206277),(2038,423386197419933721),(2039,391843405828792327),(2040,720660063086248069),(2042,9408979019154983493822),(2043,959350843269759108),(2044,968391028141875336),(2045,7969961814378463568008),(2046,572008833883758630),(2047,391851654649405465),(2048,1139534415213011077),(2049,8191327264456335212694),(2050,77380587606836832525320352),(2051,3394583752918373408805),(2052,1107989974220185766),(2054,1315079681447600149),(2055,6577168429),(2056,968378385771577497),(2057,1842007985816510510),(2058,240188478282967622498522669102),(2059,4685936917166730846270),(2060,1108020211259728038),(2061,436884902143983641),(2062,2140056525022651785220),(2063,68726725238869),(2064,34156250045217882449068076),(2065,69827377856572),(2066,68727060881444),(2067,4685981954812271992864),(2068,633902378470275654319527960798),(2069,4686036006804967137335),(2071,2576175538225075449395465706487852),(2072,495452590168531017),(2073,572010485164728400),(2074,4685981954812607651913),(2075,382843355748802585),(2076,140754468642868),(2077,972894628239057046),(2078,4169455102501000265774),(2079,508966136688746544),(2080,46734747705364),(2081,382851053202612249),(2083,14647043587536429703177),(2084,17114986961677228093904426061900455940),(2085,2089231806845364757556692634509333),(2086,103907406004244),(2087,247715573369307155),(2088,815220258541051977),(2089,27204004159657834113449988),(2091,1315104971825774596),(2092,222852783928994738480156295172),(2093,68723436593188),(2094,572024229798355023),(2095,382846104527872025),(2096,1824014475477532676),(2097,314465485176787228646323568644),(2098,68725584339017),(2099,572013783632502857),(2100,25993897608793307228454916),(2102,1153061705292939424),(2103,436891499951816712),(2104,441406094964236320),(2105,69826370871355),(2106,1842033274382549031),(2107,68726725271643),(2108,1765467683476127750),(2109,15053106176229332729888),(2110,68726724976693),(2111,27203708975711765798461486),(2112,563012082741190729),(2113,508942496182009901),(2114,62129789599789),(2115,4612122903329531928601),(2117,436895898468458528),(2118,4685981958111276752969),(2119,3763397025106856566790),(2120,4575301489820795904048),(2122,563017031214809165),(2123,52232104517700),(2124,68727060938832),(2125,123315045795677840750624845),(2126,1819524072808636460),(2127,1148557009576755393),(2128,9445881522749001294014),(2129,572019281995743291),(2131,1148557008704118973),(2132,1080995317645164721),(2133,67627347927078),(2135,240189082819664412155060797484),(2136,508950742586228783),(2137,15052980065543490486348),(2139,56631426015279),(2140,7969952790685863182469),(2141,508950742452011053),(2142,968384431541919894),(2143,972894630453649558),(2144,846776241922678857),(2145,14647097629632178044934),(2146,62128782958640),(2147,508942496181723153),(2148,77380661420849020725223623),(2149,1139537712271253685),(2150,9408979023552627589310),(2151,123616465476733266517180420),(2152,52232909922372),(2153,441403896880578610),(2154,572025878461669447),(2155,572025877991931983),(2157,328780366661976081),(2158,1646694),(2159,1567320846489067599),(2160,1103503969262198971),(2161,1139543212782469326),(2162,1148557009375174839),(2163,68727664549933),(2164,77380661434346623454322867),(2165,9445881522747994513591),(2166,15101305038),(2168,19647295310230786880356356),(2169,38386715538020300755558444),(2170,626471413061253009550160543838),(2171,7969898763983680381064),(2172,12953329760),(2174,572024230267854903),(2176,77380587633871627583455441),(2178,4612176961917619044372),(2179,6752310062980900307046),(2180,9445872497405053059246),(2181,4685981953712290521136),(2182,14905478154053499658272),(2183,77380661308244735987122336),(2184,4612194985664661921840),(2185,35737685041172),(2186,132506252222647),(2187,69826370822199),(2188,16980025491),(2189,328798508603834385),(2190,508967235126427693),(2191,68726725025851),(2192,633902378470181063332378255520),(2193,83568588398613),(2194,441397847553171511),(2195,10268778512),(2196,106115691372716),(2197,9076667379610442629270),(2198,1842034374364053553),(2199,4538191810746502094868),(2200,62129655373895),(2201,1837538475210555468),(2202,9408979023553701355741),(2203,680113367083835445),(2204,572019281391763503),(2205,69825297096763),(2206,2398346974700029247494),(2207,9408695262138332397718),(2209,1783494178157273166),(2210,1139532215182164040),(2211,77380587606847829453791436),(2212,56631359037472),(2215,8117540287062857785477),(2216,123314603001751481291939888),(2217,609136323133165828765366542398),(2218,14905478154053365456928),(2221,8117526762517664243845),(2222,62127776047141),(2223,105563317608481),(2224,105015844151468),(2225,62129319895119),(2226,9408979015306290380975),(2227,3763527634444456501268),(2228,114912388489348),(2229,16980279383),(2230,563003834994483255),(2233,106113677393944),(2234,900799092458987540),(2236,292763115857379348),(2237,815232904804048988),(2238,14905261974673242095622),(2240,109957337489490),(2241,906210496653181138927253831743),(2243,292764215905984532),(2244,917576),(2245,633901772974222062692798636192),(2248,140200686117053),(2250,980482665629869768148489871384),(2251,6912991311),(2252,423386197420032007),(2253,360328107061862407),(2254,9445881516150320717996),(2255,10847149437785721086006),(2256,88515048620092),(2259,6715425574331791884309),(2260,10847149439983603335191),(2262,4612176961368937168949),(2263,563000535587192885),(2265,563009333223759925),(2267,1646704),(2269,67623992074276),(2273,1819489987679658030),(2275,8264952076524132671509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9060b086c1111d 0xeb41868c8d1fc1 0x17d47be8b3b19a6 0x223c31491631872) (w 0x5860b080110482 0x90608883ad1635 0x1c403b81610319 0xad42f74071810a)) (q (w 0xe3446440779636 0x1c3c2694085914a 0x5860898fff1636 0x1d841c1806307ad) (w 0x10a42c18f571046 0x1d7c58d84d3091e 0x3cbc1d2811316ee 0x1c6038888c831b))) (q (q (w 0xa4e15887351b1d 0xac603880110d35 0x11a409987070525 0x188c79484be8527) (w 0x272438082110d2e 0x1aa43a58311194e 0x25b46d942df8abe 0x340c6c88397001e)) (q (w 0x11a427f80ff1652 0x45cc40c430d8562 0x11a4008830d10d6 0x17e403840118562) (w 0x5fc7788ad8861b 0x220c865881905be 0x44158846900e2 0x4603885fd061a)))) (q (q (q (w 0xa4e43282931129 0xa946d982eb2341 0x364434f8397001e 0x13fc6fd8b291a06) (w 0x11a4432855f0d52 0x44149832b0562 0xb7e07f88648527 0x2202149c2b10526)) (q (w 0x1a7c1cb800f008e 0x2ca46818d910d22 0x21942af84ff1bf6 0xb7c14982b108d2) (w 0x266c44a40478562 0x11a42af86a9063a 0x92c31c42938562 0x1ee472787bb107e))) (q (q (w 0xa940e182eb0f62 0x1041388279044a 0xaf415c8f7f0afe 0xa4c1958a311ffe) (w 0x1c42ef86a90226 0x4602380110562 0x2202023c6bd2011 0x1aa4008831d13be)) (q (w 0x73c02340118562 0xac40828010808f 0x2a42008c0710bfa 0x423446440718172) (w 0x9c62bc88c7117e 0xa4e12887670f8d 0xac6369832f0e29 0x77a16fc3851a45))))) (q (q (q (q (w 0x6cc4b182551606 0x95603e81910112 0x136a186c12712fd 0x2cdc34b858d09de) (w 0x15416043c78d7e 0x1ee03d90b887c7 0x1942234c5410de5 0xd1421d8d670bfe)) (q (w 0x1ca439284db1c62 0x1ce46c186870d16 0x11f635f84f10b1a 0x34b4108866f0c45) (w 0x12865d08bcb1a1a 0x132624b84e709b5 0x1c5a290c4f91cf1 0x400c19185998ae2))) (q (q (w 0x127c6ca45d98582 0x17fe3a88e2e8bb7 0x26f231cc68b09b5 0x121c272466f8d4e) (w 0x1b0606d87628d37 0x1bd63b191431521 0x1c266a8841f12dd 0x2cea385c1870b55)) (q (w 0x8d45b5470d8376 0x1df639a8c1e846b 0x85410881690065 0x188c1ee83e1001e) (w 0x1c0434284db1c62 0xce067816b0dfe 0x1b6c414847b2201 0x2222108c6a90aa6)))) (q (q (q (w 0xf7c26e42158316 0x16ec23d85bf0066 0xfc410a849d13fe 0xf12019c5530db6) (w 0x19c438043dd9c62 0x154c0ca85be87bf 0x19406f814287c3 0x216443888d3113e)) (q (w 0x27fc0b583de8f5f 0xf7e2a985bb0b7e 0x27541ef818b0f5d 0xf8401985bf02fe) (w 0x154c2dd84810db6 0xf7c0cc848487bf 0x16ec1f883f30066 0x221a019c5530b7e))) (q (q (w 0xcc2a985bb0422 0x50468e83d88067 0x18c13990688423 0x4f40a18299006e) (w 0xf86008888687bf 0x40623d7c1811099 0x62c3c847b58d0a 0x84c443479191ea)) (q (w 0xf823f6c18b1122 0xed426d48038316 0x20362c58e52900b 0x2012414c3851935) (w 0x35fa402c58b09de 0x3c9a415c4ef0b16 0x162c70d48338d6e 0x1d2c1338a1c9093)))))) (q (q (q (q (q (w 0x219e5cb83f490c7 0x227e3a582531439 0x2e52450c5870065 0x6843a584f3177e) (w 0x1d2c450889f07ea 0x2a54259489f89e6 0x251c45748a3928e 0xc8c26e81091146)) (q (w 0x18e634286389147 0x226c0428bb1109d 0x2064113834f1146 0x10cc2af853710c6) (w 0x2d5c1bd824306ea 0x10c431c86fd0c12 0x227c2c581a10b86 0x34c172874b09e6))) (q (q (w 0xdec1ba8f0f1342 0x4840928bbf001e 0x1d2c2e1843109ba 0x13cc44f858b0342) (w 0x94c11a81de810b 0x21403c8f0f005a 0x13740928121001e 0x227c2c585c30862)) (q (w 0x2163a584f30342 0x20ac27988a12315 0x2163a581a1010a 0x165a11ac0090259) (w 0xb9626e84e10a62 0x14c62bd862f0e2d 0x165e0a080130279 0x213e0df83ad15cd)))) (q (q (q (w 0x218e17b82ef1f09 0x226e6428c890f7d 0x227e35b858d2199 0x1c0438186d90eb1) (w 0x22967448b609147 0xfb2454c9c30975 0x5c5f7492d8a76 0x50c25984ad006e)) (q (w 0xec2f64943827a 0x258e65781410072 0x25b635681051bb1 0x2a1a4b7cc7f06bd) (w 0x165c0a082790072 0x30644b782b9057a 0x22c40c588ae92ff 0x26ce01088c2935f))) (q (q (w 0x42324dec4551815 0x6c40ef49c98af2 0x277e810865e93ab 0x27b658d8c0d09a5) (w 0x27c60cd8b3906e9 0x238a4fcc0c9025d 0xa5a50dc18b0022 0x83443f4a1d85ea)) (q (w 0x297e33e90409463 0x170a532c593184d 0x15842de4a9989e6 0x123c28e84cc954b) (w 0xb561ff82d49563 0x1602563c4031f79 0x1634419495f92be 0x12e429b86f69067))))) (q (q (q (q (w 0x2bf46d484e095b3 0x13b424b86bf024e 0xdf42e98ad895b7 0x35441d083d295b3) (w 0x2bde711839895e7 0x9cc06c80e11825 0x2c4e21189b49607 0x17ba594c0d92185)) (q (w 0x12b25b0c1bf0752 0x2dbe06c8b6b891a 0xf125cbc7df05f9 0x15745a84ba18862) (w 0x1d042c68a9896a3 0x1eec3e4824e9533 0xf64050824e974b 0x17ac6a485e89763))) (q (q (w 0x2f3e29d8d289773 0x1bae33d86eb0531 0x2dfa5f1c5610971 0x12a437b4bf78b1a) (w 0x25b62b0896c97fb 0x1b2c1958a771c9d 0x27de4fb85d494ef 0x302e06b80dd0ed1)) (q (w 0x2004606c7f51771 0xdd44f0837a9827 0x307e35684b693c3 0x2fea613c5410b49) (w 0x2ef41ba4c298e76 0x12da5dec72b06f2 0x46ea618c6a50ac2 0x310657f82f90352)))) (q (q (q (w 0x360a641c27f1e89 0xa5465d4c9789fa 0x329e1c290410bba 0x32a624790770999) (w 0x32ce22c85730b49 0x38c25f1c4ff17c5 0x161c7184cd98b16 0x259e0d0896699b7)) (q (w 0xca673c67909a1 0x19e453e40338e6a 0x48c5014cf58dde 0x33e607f8db49407) (w 0x39a682c0d50ec1 0x3502686cc171faa 0x245268ec5c9216e 0x25dc2554d298a82))) (q (q (w 0x1a9457b8b8a92ef 0x17416c4af78a0a 0x150c2d642d980c6 0x12f26a0c4511717) (w 0xc48a74d499e6e 0x2d421b80aa8063 0x35562bb84d29aa7 0x13726b3c67b16b9)) (q (w 0x5026bdc43b087e 0x1b026bfc05d007a 0xef459746c181aa 0x35ac0184b2f8d76) (w 0x35ae2ae8eda8063 0x363610181f906c1 0x363e02e810f0281 0x5d26c8c323128d))))))) (q (q (q (q (q (q (w 0x59a6d3c0c9019e 0x42cc2d3452f8a5e 0x28761398a1c9b53 0xc860bb832102f9) (w 0x27da6d8cebf0571 0x40dc25782eb0cfa 0x37662258fda9b6b 0x16ea6fac5871cdd)) (q (w 0x12ea6fdc46b0e9a 0x3e425d4e058ab2 0x2f8e07c8be29c2b 0x12ea70dc50502a5) (w 0x38be356849b01e6 0x38fe0fa81f30539 0xb601680cd001d 0x56425d802715c5))) (q (q (w 0x6542b08be31b66 0x1a1c5e38638819b 0x1ce4359847d1dd6 0x16b223ec58d09e2) (w 0x1bc2491c5411246 0x361c121837b05d6 0x27a571c6cb0c16 0x3e4066423f847e)) (q (w 0x2c8a5e3c50b0d4a 0x1fd43ea8d090da2 0x32546094d878fe6 0x30343df4c139df6) (w 0x394e7c78f34981b 0x16fc2e285871f89 0x2d5c6b58d689ce7 0x323a5abc4e71ce6)))) (q (q (q (w 0x183c5d68d6b83e6 0x377e1e08dde9ce7 0x3a0e39390a906e5 0x3a260c98bdf1ded) (w 0x397e6ae8e5f0789 0x1d8a11fc443047d 0x136a221c06300ba 0x3672749c49709da)) (q (w 0x1cfc7794d9d8d7e 0x10c449d89309d2b 0x67c7cf4431886a 0x24ee3148b4e833f) (w 0x2c025a7c7871a99 0x43f26a6c5ab0a72 0x1047d049419282 0x1df62c6877c9d3b))) (q (q (w 0x3a32609cc1d1825 0x1adc63b4e8d87de 0x3afe55a871498ef 0x31da762c26d1f65) (w 0x1c5263bc6430b26 0x6141b04ec7a306 0xf6c01d83b29d97 0x11242d24edb87a6)) (q (w 0x42f277bc57b1dc7 0x2fc3ff4ef9824a 0x1adc67940bf8a4a 0x382e1e08e0a8a4b) (w 0xb1a6bcc1851af1 0x3c1e35f82870252 0x2d25e2c0fd1789 0x4072136c19d04da))))) (q (q (q (q (w 0x1aec26f4f09a01e 0x3c6e74683989e17 0x387a78fc1031289 0x1772584ce351612) (w 0x42dc3894e3583f6 0x26d417b83329e4f 0x1c544c082292276 0x3cc63fe87e70d96)) (q (w 0xbe25b802f0a69 0x35e479bc1f506bd 0x3d060c2832b12fe 0x34aa71cc1831c71) (w 0x7d44bf4f438dbe 0x34de3998d369e8b 0x1ca475b823d1465 0x2c246854eb78db2))) (q (q (w 0x3d4624b84eb1bda 0x3ada7b0c1990b79 0x3f3a7c0c6a90e66 0x110c40049b7936e) (w 0x194e11e86529f27 0x17246468963150d 0x182c5279040950f 0x36c6824c8d870a)) (q (w 0x3e56022800e9a0b 0x1ae439786990585 0x1c2620e87089f3f 0x77c16e820922c1) (w 0x36c00a89a28413 0x5c1c84ae995d2 0x133433e91a89f63 0x10e46884fb389a6)))) (q (q (q (w 0xfa42a443c38786 0x15a438145498a9e 0x2e6e0918b9a8a9f 0x9fc106893d173d) (w 0x21bc0c58870841b 0x23a40c588f4973f 0x1af41df8e1291eb 0xe1452843bf83aa)) (q (w 0x10a428e8a2e9a23 0x1c54389821f0cb2 0x1b2c6b1840306b2 0x32ea32cc2f51446) (w 0x140c03d4e1385ea 0x8741fe89b480f7 0x32241b0835b0dee 0xb3416b4fb9990a))) (q (q (w 0xec01c8ae485af 0xec425a85b695cb 0x12d60d188488763 0x1bc41ae84031459) (w 0x1bcc28e86cb1446 0x264c48e84290d96 0x2ed473b895686bb 0x38060cc8e009cef)) (q (w 0xaf42cb80411a19 0x34360898fff126e 0x2fda7ddc13506b5 0x14ec7c44bf78d6e) (w 0x3e267c385a70b56 0x3f1e15c85b70575 0x1b2433b8e2d0e5d 0x171e2e38b5e9c5b)))))) (q (q (q (q (q (w 0x2a4e7e68c3d1525 0x1da4530838305d1 0x18d45a187c305aa 0xd640fc86f085d3) (w 0x178c15b438385ee 0xba4263827922da 0x247460b84410afa 0xba2220cb77074a)) (q (w 0x1c3c5858917091e 0xe945bb8441065e 0x29841fe8ee685d3 0x8a44c0444185aa) (w 0x1a8c3c844c7923a 0x2d7e39b8e9e8f23 0x3c3274fc6a51dd1 0x1ab44e04ee78e8a))) (q (q (w 0xce2c480329383 0x9223a1c1eb0e85 0x13ec4c442498ace 0x2a660d08a989313) (w 0x336a406c4ef1019 0x13f46184cdb893a 0x10c62c984309863 0x44222a7c6a90a9d)) (q (w 0x1cc4250456f8ade 0xec602083b08943 0x355257bc0ff15ed 0xe144bb4d55873e) (w 0x25be194896e92ef 0x54a774c6bd1fad 0x37c6da4fd789ee 0x3f6e07889a49b6b)))) (q (q (q (w 0x2d40568231013d 0x21ec06f88a6815b 0x229e0c588928463 0xb2a7f0c46b0889) (w 0x15f476342cb82b6 0x3fae899883f07da 0xbe481181ff1475 0x14442a38a609fe7)) (q (w 0x1bca40bc7d3102e 0x3ada804c6cd0a3a 0x402e2c687350c72 0x50c0a0810f19e1) (w 0x4076228908aa033 0x1745ff8ca51be5 0x20041f6901900c6 0x14fc29c8541030a))) (q (q (w 0x1db4678904e994b 0x40b680c806300ba 0x25fa822c1f30bad 0x25fe1958a430496) (w 0x413e2b3831d02f9 0x230282ad1290585 0x41a646589b39366 0x3a4d3c751134d)) (q (w 0xb3415c506b824a 0x3ec1505089859e 0x1adc2c68e30a117 0x42963a38ddca127) (w 0x96a725c0f11c95 0x3cac2e2425b8902 0x2392424cb591092 0x22d25acc18b0022))))) (q (q (q (q (w 0x379c4af4f2b8d7e 0x136c23783c49bcf 0x1a3c1f785bb1c8a 0x108c86a50a98d2e) (w 0x108420f8980a15b 0x88411485ee8843 0xf761ee8638a167 0x261285ac5611bfd)) (q (w 0x99c21350b98bce 0x191e6a58646884f 0x430e5e2869f1691 0x3b7a572c03715c9) (w 0x1ab407f8bc5004a 0x15e46dc901681ff 0x1a1c68c4bc5874a 0x122c2468c9c9a33))) (q (q (w 0x284a64ec4b3095a 0x127c4a74a1384fe 0x43c24a7c4f30242 0xedc1fa4db995d2) (w 0xb5437f86db17ce 0x1d644d885ad0a6e 0x3f3432a8efb1806 0x1fe441f83f70766)) (q (w 0x1ec43db87b90faa 0x41cc66881b90386 0x224c61782d31e6a 0x1c1c1a786c30b36) (w 0x7d44fd80cb05d6 0x30f47a0810f1b72 0x35e41958c191486 0x1bba1dbc5df030a)))) (q (q (q (w 0x2a4c4da85110a86 0x1b2c4c982ef19a2 0x27ec61e85df076e 0x61452181f50656) (w 0x26c644683b79af2 0x2fba549c3151b99 0xe1425990410806 0x14f42a28c6a97cf)) (q (w 0x34ee6788d3a9b73 0x350c2a2867d14f9 0xfb46018b8a9b9b 0x2e2e83d85770ae6) (w 0x408a76fc0f902b1 0x131a7a0c617201e 0x41d441f4fcd8af2 0x110c1b383d8a0eb))) (q (q (w 0x18ec41a88370faa 0x18ee39e8f4a86cf 0x312241ac7d317d5 0xf2c2664beb830a) (w 0x28d66548a348797 0x32a61c08c8b07b5 0x1c9283dc3970971 0x1a2c1ee50cb8d0e)) (q (w 0x433660587c287bb 0x408a86ad02d07d9 0xb5c37950d99b1a 0x295a16bc6cb14c2) (w 0x1d6a379c1ef0dc2 0x11242d54a578db2 0x43ee3468702a1df 0x2b827dccfb90b59)))))))) (q (q (q (q (q (q (q (w 0x5527c0cf8118ee 0x1bba87fc0fd00f2 0x44062a185a507fa 0x2842881c3290ecd) (w 0x42f627b90bd16b6 0x2b0c820839d0d35 0x442603183da8d37 0x362a7bbcbdb1eed)) (q (w 0x15847b04d8b821e 0x2b9403186409ec3 0x3cb41ec8c7f0d02 0x44c1cf90c509a2) (w 0x3d0e1f98f428c83 0x2e92899c27b1f8d 0x2e9632f866303f2 0x3f9e0898fe71fd9))) (q (q (w 0x13a8a0cbef095d 0x3ac715404f887a 0x2d4c890443d8506 0x2d2e5a5887ea243) (w 0x21fa55bcab710fd 0x108c2f448199032 0x2a5e1ff8a96a287 0x353a8a5c0111125)) (q (w 0x33641fa514d8216 0xf042964cd999b6 0x1ad436f8728a29f 0x9e419782daa2af) (w 0x1d1c50051598da6 0x1a2c348820c9403 0x45be8cc88a4a2c3 0x26d2170c2e103dd)))) (q (q (q (w 0x37147505171952e 0x382c00751779256 0x38648008ff6a2ff 0x157483d4ff7892e) (w 0x46160928e0aa307 0x1ab40a581492185 0x430e13f8e868293 0x3d0a8c6c5e714e5)) (q (w 0x6947ec518f8b22 0x24748808ea09fb3 0x8aa8c9c6cb1fe6 0x88c31a81bb148a) (w 0x2ba45ff51a18662 0x469661e822aa347 0x46a6008818b11cd 0x1b7c2c88163130d))) (q (q (w 0xcd41788aa882c7 0x1ff478887e701b6 0x19e424783ab2202 0x3f5426782b309a6) (w 0x9cc08982bb0376 0x31761788c5c8fcf 0xae484482211f91 0x46bc25551ab8576)) (q (w 0x11a62a084690cf2 0x268c3b285d30965 0xaec1108f22a35f 0x39ba791c273128e) (w 0x26928d8c6b70b22 0x3be400749a58aba 0x362627b8d891eca 0x46d63568df1162d))))) (q (q (q (q (w 0x319c4b28bf50541 0x16348ce43118622 0xed42c5844497eb 0x2e065c0887e888b) (w 0x23b2546c0df1519 0x221a8dcc8f90042 0x37d469351bd8042 0x1afc27781291666)) (q (w 0x37f62c38dfca37f 0x21fa4d2c4fb1349 0x33dc43f4c7b98f6 0x1ae0cb806a99ef) (w 0x408c8e0c1ff0539 0x339445451c585f2 0x22a6356849709d2 0x300648e8c011445))) (q (q (w 0x23c28e4c02111c5 0x286c4774b5996b2 0x31ce2008c72a397 0x4162817c543205d) (w 0xbb4382505981b6 0x243454188e6a39b 0x16248ab4a8390ee 0x47460848932a39f)) (q (w 0x71267ac60b19e9 0x15c42d551d39a0e 0x293c8d38a14a3ab 0x392c0074a15952a) (w 0x11dc2e24a4f9bfe 0x28e61be8a3888ef 0x74a725c2f70f89 0x31848bf41d3868a)))) (q (q (q (w 0x469e2b68d0aa2ff 0x45fc00781d513f9 0x2a4e19f8a9283ab 0x5d251ec60b1479) (w 0x62c56a452f8a5e 0x3f1e0848fc695ab 0x3bbe0c58eef1125 0x201a2cac5730b29)) (q (w 0x13ac25b48078c16 0x34928ebc6a5092e 0x41ea692c87f020a 0x1e0a83dc3f513ba) (w 0xe9c2694783864a 0x2f0407251d9822e 0x477629d85a4a3b7 0xa6c8efc03d1605))) (q (q (w 0x9cc1958e5714c6 0x478e10a8892a3c3 0x1666195859909b5 0x9cc15c91df056d) (w 0x8d60058234856f 0x201c64684a7194d 0x19247034ca78c16 0x1a9e35386c69c0f)) (q (w 0x21fa835d06b1a65 0x48469951b5a36a 0x2fcc43f506ba0d6 0x477e2a08ad297e7) (w 0x28f224cc4991c09 0x2b663058cbb15b2 0x313a702ce2b10fd 0x2d062a0860b1682)))))) (q (q (q (q (q (w 0x38ae2d5851d1f21 0x22228f2c7311d6d 0x66423b51e78226 0x21260cc884888ef) (w 0x230a8f4c6d112bd 0x2e0a8f5c8c10316 0x337c6468b6505d6 0x164c5194b83870a)) (q (w 0x477c44951ed8c92 0x21728f8c88f23df 0x18bc288495b92b6 0x47d68478a24a3e7) (w 0x25628fbc0df110d 0x3d242e2495995c2 0x12d60d184b508da 0x251a8fccd090561))) (q (q (w 0x37c55651fb97fe 0x50c0328c46a3fb 0x99c68d51ff82fe 0x480622181409a37) (w 0x1bc223bc477221d 0xf7213ec2f904fa 0xf7634386392192 0x86c7d050c98b1a)) (q (w 0xa62887c6610082 0x40825feccbb17fa 0xfee330866507f6 0x2b8a901c1950b85) (w 0x223a902c74f0342 0x359c5fe52078c02 0x9344284bfd8c16 0xc948814d67916e)))) (q (q (q (w 0x48263588b30a207 0x12ea905c6b71e85 0x1b6c2ab86a9005e 0xc3e187887e805f) (w 0x3d0a1f8c3f1228d 0x16262fd86af0b12 0x1a1c61a858d1a55 0x1cec58e4d2b8d16)) (q (w 0x451e1218fa6963b 0xfc26abc2331aad 0x10ec51943f18aae 0x155e35b85931262) (w 0x29fa498c5770b49 0x28ce39286750d92 0x3f6a53fc0f91441 0x42c27edc56b09d2))) (q (q (w 0x2fa443f4c7f98fe 0x1a1c34b84bc97d3 0x18c06d813ea163 0x3bf63438efca41b) (w 0x43360dd81bf2199 0x483e48e8ea11e61 0x2b4a908c57f1f79 0xcc440b52139f7a)) (q (w 0x264c88b90950afe 0x3df63658f7d1302 0x2b22733c3b51ccd 0x37c33f867d1d72) (w 0x18c463286629d73 0x50c823813ca42b 0x2ac0248ba0a08f 0x2bae027808f15d6))))) (q (q (q (q (w 0x1a286cd0d92139 0xcac4a047778eee 0x25b64b6887e9283 0x21fa90bc6a5192d) (w 0x11d45004105820a 0x1914726872688eb 0x39367978f928e4f 0x21fa7c9c57721dd)) (q (w 0x184437b40f781ee 0xfcc2c88e5ea433 0xa0e141887e9cbf 0xd8410e9179193d) (w 0x14ec2d34c9f86b6 0x1fae3f5887ea437 0x487627f80fd2305 0x11042698f2d20c5))) (q (q (w 0x18c46318662a0c7 0x48861788c4aa43f 0x9dc06a815f018d 0x1d8c3cc857d098a) (w 0x48843df87c31756 0x2bfc83183cf243e 0x57e6e7805d0d96 0x5825d5d10b06bd)) (q (w 0x179c5204161874a 0x1dca7d4cfa91256 0x7fc5d647db8fb6 0x358c0f991ba975b) (w 0x418e1798d8d06c2 0x442e54b845307b5 0x46ee54c87410861 0x21fa911c1251989)))) (q (q (q (w 0x6bc43f43198632 0xa8e151887e835f 0x21fa153c2a710fd 0xb2443f41b5836a) (w 0xa96152887e8593 0x21fa150c2a110fd 0x40443f491b9236 0x3be077887e8203)) (q (w 0x21fa075c0eb10fd 0x3ec43f40f381e6 0x41e083887e81f7 0x21fa355c6ab10fd) (w 0x6cc43f46ad8d5a 0x9fe13f887e8367 0x21fa140c28110fd 0xa340db4307860e))) (q (q (w 0xc7618e887e836f 0x21fa18dc31b10fd 0x2f2c43f4a9b9536 0x297652e887e9797) (w 0x21fa55ccab910fd 0x2e4443f4a3f947e 0x28de51b887e9723 0x21fa5d9cbb310fd)) (q (w 0x2d2443f4ba39746 0x2e365c6887e9693 0x21fa5ebcbd710fd 0x33a443f4cad995a) (w 0x331e663887e99d3 0x21fa62bcc5710fd 0x259443f4d039a06 0x34e669c887e92cb))))))) (q (q (q (q (q (q (w 0x21fa4e1c9c310fd 0x19ac43f4a0b9416 0x2f365e6887e8cd7 0x21fa62dcc5b10fd) (w 0x37a443f4df19be2 0x272e4e5887e9bd3 0x21fa6fccdf910fd 0x254443f4df79bee)) (q (w 0x3a1e743887e92a3 0x21fa735ce6b10fd 0x273443f476f8ede 0x254e4a9887e939b) (w 0x21fa6becd7d10fd 0x345c43f4f659eca 0x2f4e5e9887e9a2f 0x21fa828d05110fd))) (q (q (w 0x45ec43f4207840e 0x82e105887ea2f7 0x21fa8e3c28d238d 0x26443f50e9a1d2) (w 0x295652a887e8133 0x21fa1aac35510fd 0xa344c742fb85f6 0x27164e2887e931f)) (q (w 0x21fa289c51310fd 0xbfc43f438d871a 0x26fe4df887e85ff 0x21fa88cd11910fd) (w 0xa3466e4cf999f2 0x11e023887e99bb 0x21fa36bc6d710fd 0x95443f46958d2a)))) (q (q (q (w 0x1286250887e84ab 0x1a337c66f10fd 0x2bdc43f4007851a 0x38be717887e95ef) (w 0x21fa190c28d0641 0x320c43f4c1f983e 0x280e501887e9907 0x8c24e0c9c110fd)) (q (w 0x83443f4231851a 0x413e827887e841b 0x21fa509ca1310fd 0x422c43f4d199a32) (w 0x2f565ea887ea117 0x21fa07fc0ff10fd 0x362443f50c3a186 0x22a6454887e9b13))) (q (q (w 0x21fa8b0d16110fd 0x10f443f41498292 0xc46188887e887b 0x21fa146c28d1429) (w 0x1a9c43f4a15a182 0x2d065a0887e8d4f 0x3c9243fcb8310fd 0x2b22503c38f140e)) (q (w 0x5c00a84af0d02 0x23a42fd88e49707 0x48962798e5ea183 0x1c4c48e842912bd) (w 0x37bc14e52278d96 0x14cc7a14def81c2 0x318c83f416782ce 0x3f0c3309077059a))))) (q (q (q (q (w 0x42544c089932046 0x2e546cf507f8d96 0x295c3954b958e96 0x21da52bc6b50e5e) (w 0x25e443c4d219a42 0x425610a88869b3f 0x48a6860818b11e1 0x1adc2778d2b1f2d)) (q (w 0x227c419823d0e6a 0x3e5e34f82a49a57 0x3a444da838b100d 0x11a403c60b203e) (w 0x144007522b938a 0xb24161891b019e 0x14635c89c504fe 0x2ff2328c2390ca1))) (q (q (w 0x3dec905522d85ea 0x16342e18de51d66 0x33627f80cc9bcb 0x392a675c6b719d5) (w 0x6a48124e4b85de 0x482e2a19218a04b 0x30d24a2cdff1289 0x41fa61ac49709d2)) (q (w 0x48be31492198c16 0x125c67290b5001d 0x2cc475950b589de 0x46fa1cac4ef072a) (w 0x22327edd0b51fb6 0x2cbc4464f7b9ef6 0xfd285ac49709de 0xf927bdd0b51ef6)))) (q (q (q (w 0xee41ca80c91f2a 0x2624342888d198a 0x3dec2378393134a 0x37021cac49709de) (w 0x34be1dd8cc59a5e 0x1a1469789451349 0x11bc1c984971312 0x2d3448a446f89de)) (q (w 0x37d469384e09313 0x34be2778cd9025a 0xeec27784e310cd 0x3dee66c800e90cf) (w 0x3b4007812510cd 0x30b2076c46f1fa6 0x42240fd888f169a 0x2aa48d089a31cae))) (q (q (w 0xbac6b34f9584e6 0x22ec70687031156 0x22dc64d8b4d0c12 0x26244d68c9aa16b) (w 0x2aa47ca82eb121e 0xd8c34780d3216a 0x219c084886509b2 0x1a1425b837d08de)) (q (w 0x3b44b686b7092e 0xe562778fdb072a 0x19b429a8fe107e9 0x11ec7a585bd02d2) (w 0x219c26c804b072a 0x11bc24b84ef0776 0x13bc6ff800f0d1e 0x3b40788d2f01e2)))))) (q (q (q (q (q (w 0x12e2378fdb092e 0x12ec3428cd91075 0x13bc23784970096 0x39bc067853481db) (w 0x201407683f50b0e 0x12c25d86850d0e 0x158424b84ef08de 0x242456989028097)) (q (w 0x158c69340cf920e 0x3bb47be40ed8aa6 0x5a68b588e081e3 0xe563558f210549) (w 0x264a237c1f92089 0x164439244d99d42 0xd8a336c6b70dbe 0x38dc74048058a6e))) (q (q (w 0x20ee02590a52002 0x4d43b18f871001 0x89c441486781b6 0xcc4449888b1102) (w 0x31841aa4989865a 0x1a1434982a6935b 0x14be297817c8d27 0x2a4a66cc1eb0626)) (q (w 0x102c4b34a938e6e 0x16b24b3c58d1532 0x220c445845f1d52 0x38de01480949a5f) (w 0x3e22053c6a3014d 0x32d44da4e6f9a0e 0x1a4e34986a69e97 0x39ec34986911a91)))) (q (q (q (w 0xc746be46a7999a 0x8941148a469a93 0x35f6140852c8453 0x56273dc2830549) (w 0x1b7c1fa4f7d81ee 0x3e565f790429f0f 0x31ca7edc1af1251 0x175c4d18d6101aa)) (q (w 0x2b2613985c91592 0x472a639c67b0de1 0x479c4584fe18abe 0x42e41b450459de2) (w 0x15e40898fed14e6 0x1332852c0db06d3 0x15dc31583ab1632 0x2c662bc8984899b))) (q (q (w 0x26162bc86291309 0x2f636c871f0179 0x382285ad0d906b5 0xbac56c4e098e7a) (w 0x133c0898332a173 0x28bc7f5848f0fd2 0x436601d876c9fd7 0x3d2a385c45b0e15)) (q (w 0x150c29d81f9196e 0x358c0c2899106c2 0x7e636582f51446 0x34d27a5c5752435) (w 0x3acc2dd4d358ad6 0x46fe35791e4a2d7 0x92c14b81ff0cc1 0xbb4742466185e6))))) (q (q (q (q (w 0x479e06f911aa3cb 0x5f289cc32d2271 0x309a918c0890202 0x7cc51d4c2788b2) (w 0x48d622c865ea467 0x367291bc44b0cbd 0x44145464d9d89e6 0x37c15b4a8d81be)) (q (w 0x48e63f98edaa20b 0x13c49048cdb0789 0x3dd48554cdb8d62 0xd6a904c629243e) (w 0x42a46024f379e6e 0x301634b84db0b76 0x1eec33b87f31771 0x42aa854ccd30e26))) (q (q (w 0x336a91dcc630436 0x32721f9c5fb07e6 0x4a42724cdb806a 0x251a91ec6bf093e) (w 0x3b0a91fca47007a 0xfe44a152418cf6 0x38f445352438966 0x46cc8d68eb0a48b)) (q (w 0x29228d6c54105ea 0x11c430d89e50e4e 0x304e3148c1288e3 0x447c6b98fc3100d) (w 0x491e30586cb14ea 0x376291cc7d52471 0xc3c1504dd988b2 0x425c3858066a493)))) (q (q (q (w 0x2ca43b088010ee6 0xd5c3314b2981b2 0x2f9c5fc84251a7e 0x2ca2925c45907a6) (w 0x183460d924b01be 0x227c5aa8700a497 0x2d562b387351066 0x11641e9803b2495)) (q (w 0x281e0708a06a497 0x14fc1e9803b1651 0x2ca622c8c1b17e2 0x3b8a926c1a51ac1) (w 0x366c3814ee3a12e 0x38d26cdc6c90cee 0x401c4bb42038406 0x40b480e83ec9c6b))) (q (q (w 0x541d98d92a00f 0x1eb43f990570002 0x375424583ed0faa 0x10746c947ad8cfa) (w 0x1bb4259441d87b6 0x172c3718f469bab 0x43a431f8b1f1d6e 0x33544198ce90d56)) (q (w 0x45aa371c58d0d6e 0x13bc2c687350066 0x278e2b189e299d3 0x33a44198ecd1a55) (w 0x2284415918a9d9b 0x28041fa4f4789de 0x11ec44a858d18ee 0x28063a584ef1142))))))))) (q (q (q (q (q (q (q (q (w 0x2252816c9791225 0x13bc4508a011d9a 0x448164a018e96 0xf2447c818b11da) (w 0x335c47a4ecd9402 0x5a2283c7910a0e 0x222447ac2150022 0x141e5008ecd0a0e)) (q (w 0x2dec5d483f107e9 0x14240d08b530abe 0x5a2500d0950e96 0x5a610a8a010d52) (w 0x21c45cf80111b3d 0x136a0b4c3c902d2 0x1c0434786970b62 0x45cc7a345b18dfa))) (q (q (w 0x5a63a5859b02d2 0x1d2c277819b16a5 0x13bc45083f49403 0xd341b94b538e96) (w 0x7745bdc623069b 0x1be41cd83e50c06 0x119c1da874b101a 0x8d402584ef16a6)) (q (w 0xab45008b5309c6 0x5a409985070e0e 0x3c84497888683bb 0x18e42d8846785d6) (w 0x1d2c1da858b1056 0x774277804b02d2 0x158c233870089c7 0x12c0ee84e316a6)))) (q (q (q (w 0x42540b4c1690e96 0x774301869483bb 0x1c1c5bd8ddc88cf 0x1b744d082ad0a0e) (w 0x1aa41f78603108e 0x41340ee855f0e96 0x119c139893501a6 0x1d2c0ee860309f6)) (q (w 0xfc47598a5887df 0x13ec354855f0e96 0x141c38383ef0c06 0x4f20b4c1dd02d2) (w 0x66c21941dda08a 0x22421f7c74b0abe 0x22221f8c3ef09fa 0x139c1f884338022))) (q (q (w 0x10402d43ef87de 0x119e042909487e3 0x182470644e387de 0x17540698a5e8a0f) (w 0xc5c0ec86091dea 0xe142b3819b1c1a 0x162c437816910da 0x7661f784e3173e)) (q (w 0x2f9a1f7c3ef110d 0x3ae40d585d51b16 0x138e06f83851346 0x6ac71a8cab1f29) (w 0x7622d8c3851d72 0x22141f7841b09c6 0x180444841d982d2 0x138e75c85d487df))))) (q (q (q (q (w 0x17fa34ac885070a 0x154c2c38e0d0ce2 0x221c10a81d907ea 0xc5c41d42159e26) (w 0xfbc10a80111112 0x3ca41758aa8842b 0x386445080d307ea 0x1d2c740849709ce)) (q (w 0x2244008888903b2 0x34c82045ff8426 0x175433e819b1dea 0x19c63808609070a) (w 0x21b410a874b0ac6 0x5a42ff886f062e 0xfd42a986708ac7 0x21b443783170ac6))) (q (q (w 0x17fc10a81d90e96 0x14dc4fb455382d2 0x24bc175874b0966 0x154c06f84af0cfa) (w 0x5a455086950ba6 0x154e2ff88870aa6 0x13fc37f86db1729 0x119c0d0874b0d52)) (q (w 0xc5c0ec85531e92 0x22421c6c38d03b3 0x77443844678022 0x84c28980d308ce) (w 0xe34156881902fe 0x221c3a581d90abe 0x3ca47178f7a83bb 0x774740900109ce)))) (q (q (q (w 0x157c4e5868f0d2e 0x764790874b110e 0x3c840cd8b9483bb 0x154e3a588a103b2) (w 0x154a2b1c1b30541 0x249443645538ace 0x182415181a522ea 0x272c38080d30d32)) (q (w 0x5fc0d185b50a26 0x1aac790874b1032 0x5a41c681dd03b2 0x77425190950aa6) (w 0x222447a87ec82d3 0x2a8457985b083b3 0x17245a7838520be 0x320438141dd84e6))) (q (q (w 0x144e91f908e871b 0x10622d8d23f1f1d 0x106613980050172 0xad42dac4911711) (w 0x333470842b58c8e 0x1bf461286fe8bff 0xcc44f58a468c8f 0x1a564b488a68ce3)) (q (w 0x23f448681851629 0x24f236ec8c910ee 0x2a6c5f481af18c2 0x1b5e355827f0dae) (w 0xb0a3f6c9bb1669 0x203613f86b9138a 0x10ba40cc2090585 0x10be21086330afe)))))) (q (q (q (q (q (w 0x9fc1aa8bd30fd9 0x18a485589388fdb 0x23d60118b169057 0x43621b1c4ef06c5) (w 0x24961ed83d30026 0x1d7232cc32b0cb1 0x3eaa3aec10b021e 0x22ba49ac3311fe6)) (q (w 0x1504443493d9a3e 0x23e24d0c89312d3 0x23224e5c8ed0316 0x8445849eb9506) (w 0x192c1a349f7915e 0x5a411388b09403 0x297e5f2867494b3 0x3382541c079142d))) (q (q (w 0xfb485a8e4b18c6 0x61c68a8f4b0ffa 0x19ac1884b178d96 0x3ec2b143118d56) (w 0x14948ab8f428cd7 0x105463345258d6e 0xf9220acf2112ca 0x10521f2c411081a)) (q (w 0x1a7415244158d56 0xe1492646898d12 0x1d4412c837a96a7 0x2dee3458f9684b3) (w 0xa9a5cac0f72491 0x256a5cfc0eb0506 0x116445b495b9596 0x6740a78127115a)))) (q (q (q (w 0x29f446f4acb92b6 0x2aee5118abb11da 0x53a5d4c1b31729 0x2ea407b81931422) (w 0x76c5ca4ba99112 0x18144484b959752 0x2f4e0758e7a9753 0x1cba5f2c1271745)) (q (w 0x25944494c259aca 0x1245bd84e098cf 0xa925bdc12502aa 0x45ea655c6870d32) (w 0x223c5ca91c912d2 0x33e410381931696 0x22421cac3951126 0x2e4c1b94ce19c0a))) (q (q (w 0x6bc5c9c92903de 0x338414088910e76 0x33861508cab12a6 0x5d449082571c6d) (w 0x1c7c0e5853306e2 0x83c66c41cb93c2 0x64c0e5872f1252 0x32ac4a98b950986)) (q (w 0xa0c14082a1040e 0xdc20e5cce1072a 0xa040f782330326 0x6bc0e58ce1072a) (w 0x72e1508fdb0542 0x252103c3391121 0x5d401484171a36 0x27846f481eb1cd6))))) (q (q (q (q (w 0x36ca014c1930542 0x64c2b1800f0d8a 0x72c3a9843d0052 0x46444340298052) (w 0xa65ca80290316 0x2e5404ad1bd1121 0x72e7028cf90317 0x1d3c0378f670315)) (q (w 0xa0414189e1001e 0xa40d085630396 0x9400740298542 0x4302012cdb302b2) (w 0x30c8de418b9392 0xa43008891172a 0x72c0d089a68397 0x68458340298052))) (q (q (w 0x340c07f8f388397 0x1d3c04a8f6709fe 0x1a4a107c1cb172a 0x1fe0d0850b00fe) (w 0x130c0988d030129 0x6846d98153172a 0x4c60e5820f00fe 0x2e5409884ff0129)) (q (w 0x2e5203fc20f00fe 0x30c4434131810e 0x285a03fc13100fe 0x3b4476c868517aa) (w 0x1fc13f8029156e 0x1fe13f8b9a8053 0xa46668131110d 0x1cec5de8dd68053)))) (q (q (q (w 0x4c639d8ef28187 0x22520e5c601121d 0x17ec446813115de 0x83c34a8fdc841f) (w 0x4c60988894841f 0x2234300888f240a 0x83e107888b0bf6 0x8ce5ad8ef90c25)) (q (w 0x95e90382df12f1 0x1d0c05a8437013d 0x1cc0ce81e904c6 0x1d3c39d890080e7) (w 0x2424840890e833b 0x23f2131c9790bf6 0x98c86488fb2102 0xf2435884f90bf6))) (q (q (w 0x95c0ce8d7112f2 0x676300820f1112 0x18040ce86e523e1 0x17ec0908daa841f) (w 0x4814447425789f2 0x98e2fd888d1116 0x676300819d041e 0x2224107cee71125)) (q (w 0x1bea0cec19d114e 0x30ac1cc439597ba 0x188c12e834c882f 0x6dc0e4434d8df2) (w 0x1bf418a8305177e 0x12f407e8be1069a 0x18041ca8569082e 0x83c36187910052))))))) (q (q (q (q (q (q (w 0x1a3c3a28e9f0a0a 0x224c79f86af0d22 0x7260ce88870c0a 0x98a0cec19d110d) (w 0x3f458488891dda 0x3402107c19d0392 0x3c3c6d9800f0936 0x1414352813322e6)) (q (w 0x3f9426d4263833a 0x15e444486b1092e 0x674282820f04c6 0x18146c085710caa) (w 0x481c19c81c90c52 0x33607c80cc833b 0x42fa098c19d0261 0x129c65c419d824a))) (q (q (w 0x83e1668cd28393 0x125c61b802f1a4d 0x43c7cd402f8776 0x98e09e81430216) (w 0x46ea132c265042d 0x10a457d431589e6 0x19ec56690fd069b 0x10de4c487c0882f)) (q (w 0x10f622c860b1889 0x1c224dc6111889 0x251c91f80718036 0x28dc0e38818894f) (w 0x1aac5eb8be90046 0x2ae225ec1b304fe 0x158e13f82c3038e 0x288c29e8545244d)))) (q (q (q (w 0x14f644a88930042 0x14ba2a2c6ad192d 0x7ac18c808f1b4e 0x95612a800e8a5f) (w 0x53c07182bf0ac5 0x3ec0d980792116 0x38e35c817f04fe 0x47c16480eb1389)) (q (w 0x280c35c80e3001e 0x25444440e390ca 0x6d4077800e812b 0xb1c5d989c5039a) (w 0x3ee35c827f0592 0x22242a286e7110d 0x34e40e3880c8a8b 0x22440108887020a))) (q (q (w 0x151613f88890a8a 0x1cbc2dc823f1aad 0xc1c0b386df1cbe 0x38040bb893f1572) (w 0x4042c6923106c6 0x33d444241678112 0x223c04e864f088a 0x5d204ec9ef1c12)) (q (w 0x11b404e8ab900a2 0x59c29b855521da 0x14bc82789ef1126 0x221c00781010112) (w 0x15144b681290256 0x3ec44586b90f5e 0x1460bf80e3030a 0x1c8c38e90ed0b7d))))) (q (q (q (q (w 0x2e347748515077e 0x3dc0d78e6d0bfa 0x2ae469c810114aa 0x11c0e989c513de) (w 0x17ec35c817f04fe 0x324915404780a2 0x48aa023c051008e 0x4a4095800f0202)) (q (w 0x222a023c051008e 0x11e023809d9d56 0x14402380f72455 0x2222023c05106aa) (w 0x32644380518042 0x216442f802110ad 0x221c043888881c7 0x3dc0a984f309fe))) (q (q (w 0x2d24007408782fe 0x32207dc27f14ce 0x3ec4488a170292 0x49c091811f0296) (w 0x322043c17f010e 0x56427f814f024e 0x224407b817f010e 0x3dc04381590a16)) (q (w 0x3aa4445408782fe 0x48c08f82550193 0x1acc10540fb810e 0x3884064414994ce) (w 0x3ec043817f01ee 0x3c4dd9094810f 0x224c88c8a5d0232 0x9fc4dd40c984fe)))) (q (q (q (w 0x3bc24f876e81f7 0x84444891b001e 0x3c0808e648297 0xd2c171814b0252) (w 0x22243d7817f069e 0x166c29e82eb0042 0x219406483230dca 0x2aa0a5c047010e)) (q (w 0x4a400780891702 0x52c5d1823b045e 0x5fc191853d05d6 0x3ec37287af0b36) (w 0x219406480211112 0x223a055c047010e 0x52e11b825b248e 0x2240a58ab91235))) (q (q (w 0xb241618129001e 0x8444480fb0156 0x3243d7817f04fe 0x11c44a808710ca) (w 0x9fc2b182a48157 0x2ac44386ad020a 0x59e2be92108297 0x100c0a58323123a)) (q (w 0x22241758a232046 0x1ab4082896d054a 0x166c13f80ab110e 0x2ae02388950192) (w 0x100c2178ab11f79 0x52e5119023074a 0x254c27d82eb110a 0x221c2b081050976)))))) (q (q (q (q (q (w 0x1afc44688890042 0x2ac34286910d7a 0x166c02388950192 0x2222043c087013a) (w 0x41409588870dce 0x1fac15289bf001e 0x21c4488a6704fe 0x1804723888e8157)) (q (w 0x225419185fb111a 0xc744498563008e 0x21c44886b30156 0x3bc0808bd88157) (w 0x9fc3598149058e 0x21c44880ab008e 0x21e0d78a9a808f 0xfd2055c3e90b01))) (q (q (w 0x1d1c2c3858b13ca 0x12c44340c98492 0x1afc25e89ac81df 0x6e4191882a8203) (w 0x22546308a130592 0x223435f86d7097a 0x25e2080c8930202 0x84c44a888b204e)) (q (w 0x425440188910942 0x224c02381011112 0x6bc2e582888203 0x2e8c1aa8a371536) (w 0x12f40078129093e 0x200c44486bf1376 0x40444786011122 0x40613f88930d56)))) (q (q (q (w 0x26520a4c74713c5 0x444d741758db2 0x18c0af41d39162 0x110465484cb02bf) (w 0x1ff4757917c8427 0xf4c01d91311e3a 0x87c29c853f17e2 0x8be22c86650cbe)) (q (w 0x8de15b923f1939 0x63a11dc73d1c91 0x402490d423f8f42 0x9565f388288493) (w 0x18641ad8295095d 0x20bc4188f8b0bba 0x306c80e8d3f0ffa 0x96e1398e17070a))) (q (q (w 0x2192144c3851b69 0x1ce42c442b78052 0xd2e5ac9228860f 0x463a1aac1911b7d) (w 0xcdc45343638d6e 0xefe0149160866f 0x2d42222c10320f5 0x1ad48f6446d89f6)) (q (w 0x128627b8e66893f 0x379225ec6b71cbd 0x1a8c8df450b89de 0x14f63558d488a5f) (w 0x38ea2a2c4f312cd 0x344c45345638bf6 0x162613f90548b0f 0x3fda2dcc73d17e9))))) (q (q (q (q (w 0x477c45345dd89fe 0x186635b92248c27 0x330a039c00900e5 0x18d438646238bf6) (w 0x1b1635b900a8d27 0x11da25ac8a10969 0x1a141ee44778332 0x1b9e35b90c887bb)) (q (w 0x48ea37cc0e11e49 0x17ec52b421f843e 0x1c3631891f28dfb 0x36e2292c9290a49) (w 0x31840ea471d8a82 0x1c7e365899083ab 0x1b8a068c34901a1 0xeac21743498e6a))) (q (q (w 0xe563548394885f 0x3012371c0dd1705 0x37c581468f8d1e 0x1dbe2e489628e87) (w 0x1a1c51882e11955 0x8407842e18d32 0xd7c7a2835a81e3 0x1fae31a8f268f23)) (q (w 0x10b2406c73f1129 0x2f0c161442d867e 0x116c1ec42c38d72 0x3ac414a8aac9033) (w 0x20ae1c2854112ee 0xe144148dd520bd 0x375481b482f81be 0x20c606f8a8d0ba6)))) (q (q (q (w 0x175a42bc1cf0581 0xa6c14e867f0dda 0x246e8e2898c90b3 0x105a149cc630525) (w 0xae415e8279044a 0x107c8048fb8882f 0x298458049218b5a 0x1d8c44d4963979e)) (q (w 0x169a4b3c76f1a3a 0x433c41f49919242 0xe943c78e77091e 0x10947f5483f9e5e) (w 0x3bb453991010562 0x15e471e83091f9a 0x439c20b49958d96 0x105e365832b21fa))) (q (q (w 0x134c75a83a50b6d 0x20043d991d91d2e 0x224a2dbc1130b66 0x7648e549a79006) (w 0x4fc00a829a935b 0x3c1c00749af81b6 0xe47f149bb80f2 0x1afc7ef49c5995e)) (q (w 0x278e1d0825493c3 0x16ba4f2ca550541 0x255a2d7c6db062e 0x4c446346db8c66) (w 0xa62501c5fb10ea 0x34fc2128fa706ae 0x1d843f882770766 0xec03387730ee2)))))))) (q (q (q (q (q (q (q (w 0x36923b8c45907b6 0x55451483bb039a 0xeee04184f7024e 0x13a44ed8ce51289) (w 0x2bc23b9c4970ada 0x18ac91b4a318e66 0x2d402180b08c57 0x1d7c2f28ade8087)) (q (w 0x2522f2c67d0226 0x184481f40958e9e 0x20843e38547049e 0x225252bc7c50ece) (w 0x57c6264a5d8e82 0x408c332908903ea 0x3ef430884532216 0x3c4318862f0d96))) (q (q (w 0x4224386415f8b66 0x16cc0af8a2314c2 0x224c447888501e2 0x166c1a78a5d1102) (w 0x2224251874b0ea2 0x1d3c4488095208a 0x57e3a78890812b 0x24543a88ad9121d)) (q (w 0x3e427f87410e96 0x2a361758f1694bb 0x13fc2b080f914ba 0x25443281a12372) (w 0x312a52ec15f0e82 0x13fc2b080f9151a 0x84449888f110e 0x68452e8889151b)))) (q (q (q (w 0x2543a5875110ca 0x9c50b409582be 0x2f8c07c90bf02b2 0x297627f81a102bf) (w 0x2ac64c98d31111d 0x131c48e92211319 0x484a578c6cb15fe 0x1c1c01084c31ee2)) (q (w 0x219440188930426 0x84e2be88851b9e 0x1b2c57f92211369 0x358c0328a5695f7) (w 0x440488586ef20fa 0x2bfc6e78afb0c22 0xf6a377c4c70d96 0x36c14e8657003e))) (q (q (w 0x110c3b182f51ac6 0x195e57f87bf131a 0x44432b8c7115e1 0x1bbc1f485b30b6e) (w 0x2604263891d0566 0x22143658dcf0426 0x8440188651126 0x21ec008886e8427)) (q (w 0x1c008834a87d3 0x1a748a940078986 0x42416082c70646 0xd2e35e81cf1f46) (w 0x57e27f896102bd 0xbd45118ac71ac5 0x222c365815f1106 0x3dc44018893110e))))) (q (q (q (q (w 0x130c383834b0afa 0x14ec8c9415f9b9e 0x2a344458579206a 0x224c4408659133a) (w 0x373c10986551006 0x2214010821302be 0x44468415f911a 0x17bc1858ab08427)) (q (w 0x224c44283a51636 0x18a42ef86551006 0x3c4440430b82be 0x57c31488031126) (w 0x4ac16040f18616 0x38741f1415f839a 0xc2e35f84971b82 0x4fa1f1c2f32105))) (q (q (w 0x37fa2dbc03b007e 0x15640b145ef93ba 0x58e61a85ef1aba 0xbac17a89f302f1) (w 0x15660938e1082f3 0xc2a32bc1031611 0x2a9c666430b824e 0x1bbe56c8b5d01a6)) (q (w 0x430a429c1a510a5 0x73473f49618366 0x34c56c41238246 0x3f9431c49f39552) (w 0x33fa52bcd810ae2 0x210c2ec85710372 0x73c4fe45d98c52 0x24ea186c127061a)))) (q (q (q (w 0x2f42546c9d91996 0x10e402a4ab19fd2 0x1ac47f28dc080ab 0x14c2cc88b28873) (w 0x1260248dc08b33 0x12247ac02711e9 0x73c4dd4049808a 0x2bee707815295e3)) (q (w 0xd721fcc3f918d5 0x1ca53bc32b14ee 0x1e44ea40738116 0xa1c379800f04ba) (w 0x73c346869d0d3e 0x268a045cb7d0246 0x314200ec01f003a 0x27563058c4120fa))) (q (q (w 0x133a581c2f11d09 0xf0a267c4d10846 0x1a6434e852d0bfa 0x48c0e781e903da) (w 0xcfc35a808b16fa 0x76c5cf800e8117 0xad2091c06f00f2 0x27bc5e641db855e)) (q (w 0x7b60d981af001e 0xabe19686351325 0xad600280d51081 0x2c4a1e1cf2f0885) (w 0x1c4c4ab8981216e 0x134636585c91686 0x2c1e30b81a90bad 0x44a2589c5790551)))))) (q (q (q (q (q (w 0x1adc7804b49835e 0x28dc205872696a3 0x1b6430d81750df6 0x438475b41758d56) (w 0x1adc2c8855b163e 0x35845798dc68817 0x57a2adc5c91052 0x19b41fa461b867e)) (q (w 0x1c9e0d782a28df7 0xb0e32281c70585 0x28de1b98fdb0541 0x2d6e0ef81a51345) (w 0x3c59980551f6d 0x1bc03c814d1376 0x24a434f872680ab 0x1aac35b90a10aae))) (q (q (w 0x135c1ca406f9e42 0x30fc5498a5b15c2 0x125c35486d916be 0x10441828cdc829b) (w 0x2594423894b0dfe 0x2562182c6a90db2 0x191a2abc6a9093e 0xb761a38ac505ba)) (q (w 0x1c9e4348a951b69 0x211e0b482271159 0x23040b48227115d 0x2c7c2068e8a9297) (w 0x367445085bb07ea 0x1a2c44f84f3010a 0x1adc24f8f491d6e 0x3b5416e40858b1a)))) (q (q (q (w 0x3d2411e86d9062a 0x13bc2c686391066 0x3b644f8ce901da 0x186411d8bdb1f81) (w 0x11ac901423b89e6 0x16348498e68847b 0x1a14865440d8d6e 0xf64384883e88d7)) (q (w 0xe9416c8d430516 0x41d473b449f8b92 0x149231ccbb512ae 0x41ac1fa848500e6) (w 0xc542798a990a8a 0x6841bd40738b1a 0x12ec7118d68862b 0x473c1fa44859386))) (q (q (w 0x20bc45a45259c0e 0x3e1c3944545915e 0x1a1635b858d1c12 0x2641b98b491535) (w 0x1544759483f84d2 0x20e427d85c30b7e 0x1a64328446d88da 0xf1c59b872b0772)) (q (w 0x16fe35b858d067e 0x832303c6c30c0d 0xd6a075c11f01d6 0x1b40ef411f938e) (w 0x1da48864651839a 0x1aac18d808692b3 0xc6e89683ec810f 0x9524ddc4a91651))))) (q (q (q (q (w 0x17241c28a0715e6 0x12a44924255a20a 0x7d485d49c781b2 0x2bce8d688929533) (w 0x542458dd907b5 0x744d184b3095e 0x34643924b3381c2 0x24cc179914c9693)) (q (w 0x24bc0c291cd15d2 0x9cc46b886d1a96 0x2e3660c89589707 0x100c4da842312ad) (w 0x1cbc313865f210a 0x15c419183250652 0x182c31549578a3a 0x359426d4b959602))) (q (q (w 0x1ca439586971c8a 0x172c3504b9b8d6e 0xfd42c8849d21d2 0x31dc355873302ea) (w 0x156a350c6b70db2 0x22d454a8b9f9836 0x26425d1c6e50caa 0x224c4c8c2f50a82)) (q (w 0x2ef682888849767 0x28141024bbf9126 0x22040938a5b1462 0x2efa502c88918ee) (w 0x181c0108a0515e6 0x1b9432a825a940b 0x2f0e73183f484b7 0x2e7a5e6c25b1109)))) (q (q (q (w 0x234c5cfd01d070a 0x1b945e686a111e2 0x2f0a5e6c0210caa 0x2efa5e8c26b00fa) (w 0x28143038bcd1766 0x102c1358bc29767 0x156c1ed885b00ae 0x5fc32a853f0b46)) (q (w 0xe1463b87330dca 0x1da45a7888c8ab7 0x441406c85cf1f16 0x156c5568d1112ee) (w 0xe145038e171836 0x841398187055a 0x8430388890ab7 0x2f422e7ca051766))) (q (q (w 0x234c42a8c770816 0x1a84444485b8e66 0xab4303885b0b9e 0x61c0bf8021140a) (w 0x2efc57985cf9766 0x28c45d145cf8b9e 0x28c445646a187ee 0x31dc25e83f50d42)) (q (w 0x96a350c0211112 0x23c212dcb830ab6 0x2e0c12d887103ba 0x1b0c28c86070d42) (w 0xfd212dc5cf0042 0x1adc63b84bd02ea 0x6145cf455b8e66 0x156c43888f111a6))))))) (q (q (q (q (q (q (w 0x181c32a86e504b6 0x173c01086c30a32 0x1a868bc914c84b7 0x248c01090651601) (w 0x15042d685a7083e 0x35c06e896690b7 0x235c436894301af 0x16b42d3841f10b6)) (q (w 0x224c04e85411246 0x96e2e7825b0e0e 0x3e4428fc51f21a5 0x351c4da45cf84e6) (w 0x350412483251f12 0x352c17a8e2920c6 0x11bc7c5485b84e6 0x1ff4725836106b6))) (q (q (w 0x96c443446f87da 0x1f248a487d484b7 0x418c124821d04a2 0x61417a9087162a) (w 0x96e12d88829287 0xc947c590611e45 0x281617a906306b6 0x55a12dc25b1115)) (q (w 0x13cc45d8127032a 0xb725c1c94f124e 0xf743278d7b024e 0x1b643be889f1066) (w 0x16342798b830e6a 0x2e7e12d80211112 0x20cc1ee864f05b9 0x1cd436c877d113e)))) (q (q (q (w 0xab444984f30b1a 0x96c0108b9f1112 0x6547fd888085bb 0x193e4a7892709e6) (w 0x3c8a5cfcbfd116d 0x4244a383251c2e 0x9cc502817f02a2 0x223455580d901a6)) (q (w 0x253c27989270c9e 0x96c02882f51bde 0x4204464415185ba 0x54616e8151118e) (w 0x1cd416ec5670e4d 0x10d42e0464f9176 0x1cd43be88330ace 0x182441444358b1a))) (q (q (w 0x96c44985c196aa 0x159c23b4ba3911a 0x224c8f380e30e6a 0x1b0c5d1851510e2) (w 0x38e0a8825b0042 0xbd41c2882f1a41 0xbd466f890288ef 0x38e0a880e308ee)) (q (w 0x3d320a8c5c1118d 0x11de6d6862b0dda 0x23240a890811199 0x1b0c0719069118e) (w 0x451436240e384b6 0x20cc21d859b12d6 0x8446988dd0efa 0x21540cc843482a3))))) (q (q (q (q (w 0x22fc0a8886d218e 0x237444f832311b2 0x23620a8c02111a6 0x38c45f8151245a) (w 0x1b6450540e384b6 0x224a0a8c8930e6a 0x54412d443583b2 0x3de467e415181c6)) (q (w 0x253c27980f7032a 0x145612d80e30b1a 0x21322e0ccdf111d 0x2d4c15041998332) (w 0x240c45b80fb14aa 0x411a362c2eb10fe 0x363c7c587bf1816 0x50a3bec32906a6))) (q (q (w 0x1efc605896b8886 0xdb46c78a0b8f86 0x327480f83fa96a7 0xfee6c5847716d2) (w 0x11de09a90cd0579 0x30645a9835707f6 0x223417b82ef0efa 0x291450543fb8d8a)) (q (w 0x1b1660c8d8f06be 0x21942e083fb111d 0x1440a880e30a2a 0x47a071c8851106) (w 0x36747fd869f02fe 0x38b208fc4f3024e 0x38c44341518bce 0x186423a83f481c7)))) (q (q (q (w 0x22ec3278cd509e6 0x47a1fdc6b70b1a 0x1adc2c6894f124e 0x47c82f8864823f) (w 0x224c89a8eb688eb 0x163439e84f307ba 0x102c87145158d6e 0x145443d8cd516aa)) (q (w 0x1cf423a83fb125e 0x221435b825b01c6 0x1c021fdc0211112 0x1cf463b861d1e92) (w 0x7bc17189fe88eb 0x52423a864507ea 0x52644f883318ee 0x186411d823d0ac9))) (q (q (w 0x8ee2c6873d09e6 0xfec17581491125 0x96c21a825b01c6 0x8ec2a288688293) (w 0xb8e0a480e304b6 0x8f434f8b3f0789 0x8f62798d9d1d82 0x1cf411e8ee110c9)) (q (w 0x96c2c6814901c6 0xc8c88243fb8d6e 0x1cf42798b9b08eb 0x1a1228ac58d0042) (w 0x28140bf8f6f08ea 0x2aa406c851510ea 0x37bc1fd82e31502 0xbd401080e30e7a)))))) (q (q (q (q (q (w 0xb8e0a4825b0b1a 0xfee497823b10d9 0x22b411e83eb10d9 0x163435b82e307f6) (w 0xbd412d80e30e7a 0x52601088890292 0x38c12d83491125 0x8ec071423d8292)) (q (w 0x24c10b423b84b6 0x6bc36f83f50c3e 0x1cf47048bc90e52 0xd1a10bc6b70b1a) (w 0x19b4728864505ce 0x163439e849d0aaa 0xc6410b42e38d6e 0x9841ad832305cf))) (q (q (w 0xf140848f688633 0x11ac0698643027a 0xbac54d82a10d16 0x163439e88650632) (w 0x16e40d7804701f6 0x524071825b1102 0x190c33a43198476 0x8ec43243478c4a)) (q (w 0x12041a383f48477 0x5fc3d782431ede 0xc8c171835b06b2 0x1adc2c6873d1792) (w 0x98456282e6868f 0x96c0a480e3068e 0x8f418c82ad0dca 0x190c51942e78476)))) (q (q (q (w 0x9ac70083f50a6e 0x5fc3d78f6f0902 0x1b1444643478e7a 0x163419182e3068e) (w 0x85a171c2ad0d6e 0x1cf41718bc904c2 0xbdc17786b70b1a 0x38c11d82e705d6)) (q (w 0x8f418c814904b6 0x38e4438051110a 0x220a0a4cf491d6d 0x9746d740e381c6) (w 0x3c4938ff0842f 0xc5c741423b824e 0xcfc39b86d916be 0x96e35b8893047b))) (q (q (w 0x1cdc20a806f07e9 0x2d44216406f9126 0x38c74a860684c3 0x2204130889285c7) (w 0x3c4c1fa42618e7e 0x7760ee887b18ee 0x12f40ee855b1125 0x7764428261111a)) (q (w 0x772130c2c31671 0xb8c36185191056 0x77482880e30c0e 0x181c17186c30a32) (w 0x776445888501c6 0x1d040cd830f20d9 0xb9e0308b8e85c7 0x38e07187a303b9))))) (q (q (q (q (w 0x221a0eed1151175 0x189c62f40e381c6 0x9741298fa70dc2 0x268a18cc3710486) (w 0x745f880150026 0x150c37689de8027 0x64c51543478a76 0x221c07180508693)) (q (w 0xf6454b8e4c81c7 0xe9422c84cd1ed6 0x8ce27b823287f7 0x31dc205847107e9) (w 0x38a205c6d90e66 0x11ae440842d8776 0x1a2c1fa83e51145 0x261c26e84e10b26))) (q (q (w 0x3d40b6816f2362 0x13dc35b814501d2 0x117c4ab85aa828b 0x4244a38c791a5e) (w 0x1b0c36c814502aa 0x6440bf84f70d6e 0x264444788930466 0x220c446823302fe)) (q (w 0x222c23580e30106 0x8ce35b840a828b 0x3c8c084899d1e05 0x46bc06980d901c2) (w 0x15042348ec305e2 0x8cc57988cd118e 0x38c13982ad09ee 0x516445814508d6)))) (q (q (q (w 0x4432119cd1d19c5 0xdc1198f330eee 0x24cc0a191790dc6 0x2194891888f239a) (w 0xf24383809d111a 0x222c0a280e31106 0x164430e919c8467 0x31dc52583f50e02)) (q (w 0x21ec51890e50e66 0x5944db43e590d2 0x8142c8849d0a6a 0x1b6463b853707ea) (w 0x22044498b6b1462 0x4243718037182a 0xf9406f89330286 0x220c04e89910986))) (q (q (w 0x5960a282331116 0x2d3c64a8f1d1921 0x240a102c2730b92 0x45e43df820506da) (w 0xdc0858bff0eda 0x2ba48e68143027a 0x180c432818501be 0x29ec8cb8f1c840b)) (q (w 0x42c131876d1516 0x50c09e8ae9006e 0x814441423381be 0x468c09e420581c6) (w 0x594102888a87cb 0x1cd40764145828a 0xbd408f8b9e81db 0x47e30180ed1706)))))))))) (q (q (w 0x5960768aab1125 0x1982076c0ed1125 0x3c8c4478aff02a2 0x251c56f8323064a) (w 0x28140bf8fd70212 0x240a0a8c2730d6e 0x3840768151245a 0x16340b280d301b2)) (w 0xe1823e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,9334737114967692730421),(8,139102516093015),(9,4169401049958079438853),(14,37936842579973),(16,8120885333),(18,7969736621752241520786),(20,12953264180),(22,98417364869254),(23,76472749417889753648931015),(24,8302007727800624390277),(25,1148557008301678808),(33,7674638256168252833927),(35,100609676443681),(36,9076770979996406718599),(37,123709488275657),(39,126457260597391),(40,14362288213),(42,69521167628613414246621321),(44,144128933447737351),(45,508946894765039623),(53,140750441865361),(55,77077064753744477217062964),(56,3099219650765100589062),(57,5192928280498935758538626259493017),(58,9799082121),(59,4058747614811174461495),(61,959377231817392261),(63,1040432129505288244),(66,77380661434351573471518873),(67,139100503253044),(69,9408879926766491590809),(74,9482639881464035418294),(75,441381902688133125),(76,1107991623890296884),(78,123155503390753),(82,5476443726140886613743508215889926),(83,1148557009912299708),(84,6382978816356022435886),(85,12913153249393488019533),(86,62871743399174749788635270),(87,515045322516465967765447049350),(94,77078356151934826311049399),(95,28715161434176124608938005),(97,9408960995957830828192),(100,9335137992516717478033),(101,4685909891719199383577),(102,134155519828121),(103,9372081028507380793436),(104,628937015646912955181301923987),(107,309516143055783896693189320725),(112,42374010713469497931344106069971968053),(113,1148544363045388409),(115,3099287203109908037636),(117,74357940782199408543555636),(119,123709488177236),(120,7379269653164534194229),(121,117107988783156),(123,10268876852),(125,118209782014004),(127,7969952790684990742580),(128,100613635973172),(130,14295408692),(131,117107988668468),(140,16980287540),(141,84023517582450822507331602),(145,134150687367220),(152,16711688345),(155,1892424),(162,5172583969057026186272613805498421),(163,1324114919993819142),(164,633902378470275654319125283022),(165,314474552710811219568875872316),(166,633902378470248616777636913335),(175,118210252169351),(176,4685936913317500477465),(177,9408825884671951413449),(179,38386936975519726260879436),(180,139103321989175),(186,77380661434359820882386996),(188,544740166574992772204734160949),(197,524924964479501538813863952457),(198,38084963779533401053650969),(204,15100813328),(206,7969961830873352577159),(207,1013428673683046545),(215,11611185204),(217,11074052148),(218,11610923060),(219,94569074032693),(226,14905541230836763238432),(228,37782953672046728337203221),(229,139654687866992),(233,1139528365683712054),(234,8523368657783106977924),(236,16980386006),(237,2089303612808252278287980057387012),(238,9298244504367821455414),(243,220455974060076),(246,9408960974515474677812),(252,4686035998006323879961),(254,963870386218524806),(256,8993669139),(257,4563902509),(259,983142),(260,860291443818004616),(261,76775866442592142153121844),(262,74357940782199408342237236),(263,69826370838587),(264,4990022472863264430258459691393032),(265,9334953287748799856712),(266,9335137992515239993397),(267,9445881489759759900832),(271,69825900978223),(273,30239925592079),(275,139103321989303),(276,61026586763311),(278,136904298733751),(279,2292179709581007002943990134218805),(280,9297843628468399939605),(281,2292167330180318942679370022780953),(282,100065759912069),(283,1866194634915262452093659770167320),(284,1108016912255041711),(285,7932924198398115070086),(286,77078356160951372085731511),(287,1824010629938421776),(288,495452589698260999),(292,563003285842657312),(294,508942496047505425),(298,255041643134185340548449476614),(299,1121514518138265747),(300,8892344059559652221088),(301,77077876473534115221004412),(304,77380661380287484873121975),(305,21762694039040366508900356),(306,72846488364282292471103628),(310,72845455346594921403482248),(311,9372026958920956649616),(312,594280739471172763566899650624),(318,563017027187785773),(319,12282388532),(320,12550823988),(321,12013690932),(324,77380587498676216379383833),(325,40136872239109),(326,60453006280180811705008181),(329,38387896282753508818911248),(335,436899746289295377),(336,103365100077108),(337,1098981675118133300),(338,1098981675118002228),(339,1098976176620339252),(340,463922444504342535),(341,1787976884513071108),(343,572025879065534511),(344,69825297080375),(345,51682885181459),(346,18135842856281024625795076),(347,12952436760),(352,104465886920854),(353,9445881516148173234351),(356,1107989974219931700),(357,85233956170207278378991634),(362,51132458672198),(363,38388006873149258003284014),(364,31133455808768451700531209),(366,5192923324204162901640670953783349),(367,563012082338537545),(368,138000387440692),(369,140202833616948),(370,628947897159993720095716720790),(371,508946894630821893),(372,314474553005990649944881946668),(381,1040432130981806132),(383,139099228020788),(384,1842001386330562566),(386,348491518001465399547033527322179333005494),(387,1148554810285105371),(388,572025878663061566),(389,569517707998593444808683348121),(390,1040449724912951449),(391,12953559092),(392,9408979023550479499316),(394,9445746381770938777753),(396,42373645592948758693762403108614053961),(397,34155475169369098644045873),(398,16980090932),(400,623988277804234894565006475317),(411,572010484829167648),(412,2039910),(414,1153027620096893103),(419,2535581006038756241241284419207212),(420,972883632652877957),(421,1040432127760121943),(422,33854018585813373099032620),(426,84122707042437),(430,38388006963242141405921340),(433,9445881515601102069975),(435,20937612838337926415639070233078210578),(436,4685909891718528049156),(438,508942495712141344),(449,563017027993190445),(454,76473782561661418050453540),(458,633901773896658347769772810450),(472,3763487111394867273767),(475,69820152100728442653696025),(477,118210990366873),(479,7785350241959946649652),(481,14647178713120658104329),(483,77077323003650213278130359),(485,3468379744110390091845),(494,633902378175055679450502586568),(495,25994598616594405698773012),(496,139096341798996),(497,508942496181952557),(498,14646962521644095184916),(500,5608368711287790272536),(501,562996687028002841),(502,224306412503116),(503,1974392),(504,508946892684664839),(505,1121520016971981000),(508,33853465129440271045009424),(509,2535603291981999306071587867402265),(514,436884902144081945),(518,631418941572179510276503748808),(521,109964384379012),(522,1148557006959288372),(523,38388006963242141405863958),(524,30830006724629745713192979),(526,382849403935293448),(528,69827377635407),(531,106115624304785),(533,508963389318815791),(534,77077507471096996680638585),(535,572025879065714767),(536,9445881502405955821775),(537,139102583955577),(538,15101247612),(539,4686031508153813434415),(540,616559429491437867762830942311),(542,4686036006804967399497),(544,572025877320769606),(545,1787969185918369801),(546,981903480318443653),(563,139104865656919),(566,9445881507353623863456),(567,2535543863907867713241251259465760),(571,2089298657723290842374773225496597),(574,1148554809278390455),(575,7247831045),(578,604182749218571719067552497716),(586,15052948535398095282194),(588,1098998720098902164),(589,4686036006804967260237),(591,311998672964313377542502793241),(592,7933032307332046069895),(594,4501446957881608413234),(595,25389729855899471699968021),(602,77380587521266242058461329),(604,990910679573102740),(606,9408875425917187055816),(608,4685981960860659458085),(611,69827377741871),(612,9076811516241478590662),(614,508963389251969103),(615,47834259382294),(616,38388006922703148427984940),(620,314474552969038610054706028588),(625,486435493564031001),(643,139103321989229),(645,9445881507353758081184),(646,977347095474798616),(647,123152148201544),(648,37783101318059662709833774),(649,252558508504491642501588156455),(655,53882311630898),(656,1148557009912258713),(657,3542193743102302847003),(658,9445881510652964077758),(662,77077544414117043620905126),(663,1148557009912316124),(664,572019281593229374),(665,122608030015634),(670,139100167544884),(676,1567320846489067604),(679,9335178530960543686844),(681,9335065929974877265975),(683,77380661434351572800413889),(684,7969961824275611721876),(689,77380661420850671200747726),(695,1153060606586601646),(706,12913288357382778961998),(707,436900846740611104),(708,9076667379610039926836),(711,1148557008704381135),(714,53332421566486),(715,17593863946245),(716,2743296588313544931519498404904893737580888129),(727,1153060609204117697),(728,252558508393802167011315433476),(729,69825095983126),(730,463918595274096659),(731,39034340671495),(735,5192928280498714352568797735952567),(739,9076870067981147463751),(743,307038751856827609554493038645),(748,65289927183382874245963879),(749,4990042282926429514364092131991689),(750,9335065929424986906758),(752,1139516821348810801),(754,3800475183379724541977),(759,972894631326457989),(762,572019281995948105),(767,7969952817074343690292),(771,131956832010361),(777,572019281593294933),(781,1148536115432972423),(785,631425591586592153365460287678),(789,508966138433626185),(796,38085295852446977213546540),(797,77077913344508114606137545),(800,2292164853695851285129792976248857),(803,77380587633871627583193260),(806,2951807851951936446485),(807,5172571582401860659419861481865269),(808,824255499839086727),(809,1144046262788145343),(811,1121518367436087445),(812,4686036000755102965813),(816,4169459592355054501933),(819,6494001601646006837268),(820,6715299436706505596949),(821,103364361756724),(823,1153058408301518900),(824,572024226576769071),(825,77682376033604957558128776),(836,124807187431476),(839,5192918373956085552022920720220375),(841,69825901027375),(842,53332153114697),(845,609133602644171245543391567892),(848,1148576860777745168995188323105316881930813444),(851,633900564749369714015661662260),(853,16980549684),(854,16443416628),(864,1787958190802116614),(874,1157565307067269232),(875,1148557007630295092),(877,69825901224006),(878,623994323614014656020375576624),(881,382835107062423557),(883,633902378175055681099770028232),(884,1085491218207924384),(885,563017579627978772),(887,7969952790684185272380),(889,631423173033954123608812273836),(890,309513120224451282288920018948),(892,46732801359877),(893,9445881514500583702732),(894,631421964366411451708906930366),(896,1153060608667254972),(898,382838957635182617),(900,56630687965263),(901,436900845800923153),(902,38388006967750691788636218),(910,37783064352511172675223568),(911,572025876515356719),(915,5192923322693005627122384485400629),(917,1153061708313116862),(918,1135017065582338117),(929,25995041347460474903633926),(942,1751930493294796804),(943,391858252256043033),(944,216055242866692),(945,218254266122244),(946,563009333223923732),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,56626996518919),(952,10322992783698475968664263228401431331619872047108),(953,1139528917520556215),(954,3252489),(956,3350793),(957,132503365795894),(958,1724185575203496784798129922080793),(959,3318031),(961,562985691509088288),(962,3252501),(963,56631425687559),(964,8486515684436188381248),(966,3252503),(967,311994743623299689876092977225),(968,2398355982997856133142),(969,10847180967928700190726),(970,3219739),(972,3318043),(973,3350811),(976,3318049),(977,17114603713),(979,2400521),(980,3252517),(982,2069018730951963646299565304873012),(983,79169199546393),(985,3252519),(986,134702926586022),(988,3350823),(989,216057927548972),(990,14646976032994075500562),(991,217707194990636),(992,572024230469156911),(993,222105241501740),(994,224854020571180),(999,3350833),(1000,436884899660726280),(1001,213861052039244),(1002,216060075294796),(1003,220458121805900),(1005,145691330953243),(1007,3350845),(1008,56631090585668),(1011,20937876489857849469331680205572841497),(1012,3350847),(1013,572024229798363183),(1014,1040449725718257716),(1016,3187015),(1018,3252551),(1019,3285319),(1020,3318087),(1022,222657145061452),(1023,27204004159657838140555282),(1024,217709342736460),(1025,16979533911),(1026,8302034751047320346717),(1027,37783101209966673240899628),(1030,141303418986622),(1031,3318097),(1033,3318109),(1034,3318111),(1035,21104030014089462360109902238228889646),(1036,436889300727111688),(1038,4575224926977527496780),(1039,1040437629076996246),(1044,59380540809289),(1045,563003285440110645),(1047,4612149935923150626841),(1048,563009882509713433),(1049,1148557009174143191),(1050,27203930345656096844718084),(1052,140202833862860),(1053,9335137992516717682876),(1055,77380329352431345463648308),(1056,18135842856281024290144260),(1057,6752183940748373975134),(1058,9445881522747256512685),(1059,1139534414206214216),(1060,9445746396616225120401),(1063,463918594066161671),(1065,91268592312357),(1067,127006345191574),(1068,563001084269068308),(1069,309516143240197294236300124192),(1073,314474552415622775944287592494),(1075,16118796218247631296296920847959080966),(1087,563012081533132852),(1099,77380661380311125580972207),(1100,31133049948873632765902864),(1101,14610384306913283522592),(1102,84122639433780),(1103,1148557008301646014),(1104,9445872500154771898583),(1105,5132063721736688662495436910100668),(1106,28412966872728175315566596),(1107,8322211925),(1108,8117535783463566106676),(1146,9002984003701568512133),(1163,463922444504809545),(1164,463924093772251215),(1165,2576175524018721153735848651767828),(1166,69827377741886),(1167,51682885672982),(1168,37782510959200007860224032),(1169,563003285440143392),(1170,15089796980401340850194),(1171,10268852361),(1172,140200686117036),(1173,69825297276990),(1174,15053106167432971141196),(1175,382838957366747161),(1176,436899747228942415),(1178,14905541237433698803765),(1179,391843406298685460),(1180,572024230469492798),(1181,572019281995808830),(1182,9298113876332685008950),(1183,8117549265121833009292),(1184,572017630178107414),(1185,2535578530158677593911294081310736),(1186,8117540287063193198726),(1187,34088551882774),(1188,1148557009912430812),(1189,1139534415010627648),(1190,1157557610485874752),(1192,84122639843380),(1193,135802303709236),(1194,1157562001754161216),(1195,347129557623978079434204919113644591538231),(1196,279794096210699653364920139780),(1197,1080973871396167761),(1198,1157562001888608320),(1199,3542202753600629358668),(1200,959367336212602932),(1201,309517654397570906560058212428),(1202,1148557007965921332),(1203,309516143055693806558230233092),(1204,116556621946973),(1205,14647043574892045959186),(1206,123709488275508),(1207,292764215503224854),(1208,1157494381789249600),(1209,136901412061238),(1210,100063611781174),(1211,50583239729188),(1212,2039880),(1213,983112),(1214,8006751703236677795904),(1215,38387564029689349152120854),(1216,69827377872990),(1217,1139547611433017560),(1218,4685981958111478079510),(1219,968384434159108228),(1220,572025328839942191),(1221,4685981958111276572727),(1222,2361467000100808409132),(1223,8855121764102300934165),(1225,69827377872958),(1226,314474553042879639991171342361),(1227,572024229194113079),(1228,572025878461554743),(1229,9408979022453115945148),(1230,10805780544),(1231,972861642218995776),(1232,138552692973661),(1233,30240126828564),(1234,1013427027905683604),(1235,8322490455),(1236,572019282331172911),(1237,1139543211977023641),(1238,139102583201888),(1239,238718269719232517),(1240,38387859344250806676676633),(1241,963886881375723584),(1242,3320765255823988736044),(1244,1153058410180911319),(1245,18777313064476030591062337487076761604),(1246,62129789739085),(1247,134153036259380),(1248,117110606028852),(1249,117107988676660),(1250,3800412114292169711623),(1251,123616096532843496781291541),(1252,4685981958111478079561),(1253,1144053407936053374),(1254,990910129816936500),(1255,563012080727760913),(1256,139104395731097),(1257,40135731347461),(1258,38085775512821192884396078),(1259,77380587606836832189685934),(1260,572019281996005438),(1261,1139529467276443796),(1262,14832804046),(1264,968374537145335961),(1265,31132976130371038675517444),(1266,103365099962420),(1267,972894631259349139),(1268,100617327526020),(1269,623994323171292798251346698293),(1270,633902378359595112352035946518),(1271,140200551833772),(1272,1153045212618539182),(1273,65289853135177455558385717),(1274,10805780576),(1275,963886880704634934),(1276,963853893275656326),(1277,69825498669118),(1278,116010759012502),(1280,77077839584536922911359158),(1281,136896043286552),(1283,5704687621),(1284,1148554810553467073),(1286,73752518749803148616515732),(1287,968358042658717828),(1288,118207768879236),(1289,968374536339898420),(1290,846727313185382452),(1291,100615582834820),(1292,572010484829126688),(1293,1139533859148005463),(1294,562985691240636452),(1295,68727060791356),(1296,972894631259349140),(1297,69827377725500),(1298,571992890495352870),(1299,84122639843460),(1300,10268876934),(1302,201766424133708),(1303,33854018585810625662386222),(1306,2535568621801959056138523656634372),(1307,77380661164111953040408628),(1308,9002970490149544894533),(1309,32989040255012),(1310,68727060529188),(1311,1121496923536261172),(1312,572010484829143110),(1313,571992890495336480),(1314,56628540219439),(1315,34088551882790),(1316,16980091054),(1317,16980353230),(1318,13825794191),(1319,9003002018649834332294),(1320,59379802611780),(1321,1974374),(1322,10000318516),(1323,74054676413179626739605607),(1324,1139534415145738326),(1325,140200014872726),(1326,1013427027100229785),(1327,633898146602546530435076145214),(1328,69827377856604),(1329,571992890495377446),(1330,140202699579596),(1331,16712114228),(1332,900825484295184448),(1333,4685909894469454929945),(1334,9445602264932790042685),(1335,1080963974516547638),(1336,508960090381426720),(1337,4685909891719534927897),(1338,563017031214440493),(1339,4686036000755103006775),(1340,83015275585544),(1342,50583239802953),(1343,972894631259349145),(1344,4612068860133533720601),(1345,100615582834825),(1346,4686035998007666155573),(1347,255033179325151843953257103364),(1348,563009333559468052),(1350,65289927034751441219412030),(1351,1080973870121197640),(1352,3099161102320341663748),(1353,9408979022450968158381),(1354,900819986737045558),(1355,68727664648261),(1356,62127776178221),(1357,1098981675453677620),(1358,34155917900213722808369156),(1359,7969817682696907849860),(1360,382836208453320729),(1361,62129655373872),(1362,8302034751048126169248),(1363,67623992074260),(1364,32989040254996),(1365,562985691240636436),(1366,50583239729172),(1367,508960089106333764),(1368,7969952807179208827016),(1369,563012082338537492),(1370,8255275076),(1371,106115557081140),(1372,12685000756),(1373,9371900862525006905404),(1374,563000536661000252),(1375,105559626096665),(1376,4169401060404647960601),(1377,46734613487686),(1379,4021822604766240997454),(1380,31132496433950434403753990),(1381,39881201086846613326574170358040633398),(1382,69825297104947),(1383,58337681351875366213795860),(1384,4169387546856986427396),(1385,69827377897564),(1386,436896998315434009),(1387,9408979025202901385388),(1388,7969952787935406202940),(1389,69521167687169556727668870),(1390,7969952807178738925700),(1391,30240126844950),(1392,139103053717710),(1393,77378373619194486825295975),(1394,47832446869511),(1395,391851654179504153),(1396,247727118711201797),(1397,69520614221783755847368849),(1398,563000534983155732),(1399,4686036006804967399511),(1400,8523364136589280223366),(1402,936832844864536709),(1403,75263491529851949573767220),(1404,1143983031003390005),(1405,118757994471574),(1406,999917329071923353),(1407,563017031214342189),(1408,4649007398023202455628),(1409,68723436593172),(1410,84122438541446),(1411,68726053838893),(1412,9187478466036428349572),(1413,51682885427219),(1414,16107151469),(1415,131954817900625),(1416,508960090515800137),(1417,4685936918815997894663),(1418,562985691106377760),(1419,4686035998007196393489),(1420,572017632325853206),(1421,495452589698629654),(1422,9408960980014576435345),(1423,633902378470275642222282490038),(1424,508946894765105169),(1425,572024230469492830),(1426,1153058410315129045),(1427,139650863194285),(1428,153823748624187642602093403217713736884228),(1429,3800452665382795665433),(1430,1121530462735098049),(1431,8523409190731657134287),(1432,9076811514592278274246),(1433,37480869755060266966884357),(1434,968374535333134468),(1435,9408965501208202059959),(1436,12953559214),(1437,7382818854),(1438,1153045212618424494),(1440,5460799257900365815860),(1441,38387490413869084560539692),(1442,463922444504735782),(1443,69826572509222),(1444,633902378211985196391450443828),(1445,1148550409083945012),(1446,68727060881476),(1447,463924641380319239),(1450,1148557009039925463),(1451,9445818456958974992544),(1452,1139537163924217958),(1453,6494001586254387781652),(1454,68727664943164),(1456,495452588758982663),(1457,105011884302430),(1458,68727060594724),(1459,136901412388918),(1461,50583239294995),(1462,96768164659209),(1463,50583239565331),(1464,572024230469533743),(1465,5192923331761572848947962674905248),(1466,1139543209829392544),(1467,56630687752199),(1468,463922444504735766),(1469,609131789255612997773428842548),(1470,1148544911525994674),(1471,9076811516241478590614),(1472,103363288014900),(1473,77078319172873883428552758),(1474,8855473099851636269140),(1475,8855401035659521876039),(1476,463918595878494230),(1477,15053106176229332672544),(1478,2292073236158125441925010654543876),(1480,968391031027605556),(1481,633902378359595161836838142124),(1482,2555893129225886679769985191608393),(1483,15089995133836673368108),(1484,3800421139085892444185),(1486,38085295888482371839295534),(1488,1035942826683719814),(1490,34156213048132648741224464),(1491,117659959222405),(1492,1646712),(1493,38387564164811084083363872),(1494,4685981958108189401125),(1495,9076622334264896897075),(1496,6166050611981872510118567300399137),(1498,6912786470),(1499,56630687899686),(1500,98531513046213137300832328),(1501,1139534415213011092),(1502,900788651461091380),(1504,1324114371378864147),(1506,6752080344761731047497),(1507,136904298897561),(1509,1121499673590530100),(1511,68726725288027),(1513,1098981673440272436),(1517,9408924968811891458255),(1519,9445881489758954578080),(1520,117108257235078),(1521,123709353918617),(1522,9076766458802043297844),(1524,1098981675117879348),(1525,4612122914325856264217),(1526,563009333223661589),(1527,3136320334185749331972),(1528,508960089106317320),(1529,846727313185341492),(1531,1148541614467752086),(1532,382843355748802580),(1533,140754200223957),(1534,563012081533026357),(1535,1787959290313760772),(1536,58337164770965571198763100),(1537,1837530776884428881),(1539,4685972948162437439538),(1540,155037179535383),(1541,1824004580007124998),(1542,2231320101671632306830276930420780),(1543,140752589430967),(1544,4685972947612547407904),(1545,2576145825246096493595024995975200),(1546,3173083187703512612868),(1547,47832917008403),(1548,34088551653395),(1549,53332421550148),(1550,572010485097603104),(1551,8117540287063797563444),(1552,549484239146860581),(1553,106115690905654),(1554,5172633493308243056726681073467526),(1555,4612194978517903646793),(1556,1148554808607285441),(1558,4575080794195117850668),(1559,4575067281746565644332),(1560,1121520016569286852),(1561,38085258954455229361668140),(1562,1148536116775346377),(1563,1139528917520589001),(1564,69826572509254),(1565,508950742988881957),(1566,69822679752751),(1568,68727060471853),(1569,508960090381459488),(1571,12953329680),(1572,563003285440167968),(1573,69827377897532),(1574,2361457992901419450412),(1575,563012082338537508),(1576,4648867771589467684908),(1577,4648867771589669011500),(1578,13423386765),(1579,66498779337645890406187060),(1580,9335043411426850447508),(1581,990910129817329716),(1582,68725651234869),(1583,9408965508355497582782),(1584,118209782145156),(1586,69825296998447),(1587,1148538864211558452),(1588,360328107061878801),(1590,33853243727977340482420752),(1591,1040453574143418569),(1592,69825297129531),(1593,68726724984883),(1594,9076798001594171465878),(1595,1148557009375387855),(1596,10805780496),(1597,9408924967160811806772),(1598,167681563672652),(1599,4169324483266855952406),(1600,15905357860),(1601,77078245471472032650027060),(1602,563000535318634528),(1603,8389304397),(1604,68725651284027),(1605,8389271629),(1606,563012081533132820),(1607,7248601124),(1609,463924644064911433),(1610,463924644199129120),(1612,2271810629665761341908344792809481),(1613,7248601156),(1615,222852783929048800919285923860),(1616,9482446177196128600118),(1617,6241755172),(1618,240188478282967626896837632025),(1619,4612194971919424454709),(1620,68724644716552),(1621,138001326964788),(1622,134698496589876),(1623,6912401415),(1624,9003002018100078477460),(1625,4169401060405856100425),(1626,572024229395554336),(1627,572025876515348512),(1628,4612176961919565316133),(1629,68726725050428),(1630,108312969494662),(1631,216060074876946),(1632,436889300592959505),(1634,4990007617582904262690735348285575),(1635,990910129817288756),(1636,105011884277854),(1638,117108257234996),(1639,5704917069),(1640,572024229395554366),(1643,140204712829121),(1645,4981035277801776291860),(1649,4648863265240792809516),(1650,7969961829224622252167),(1651,67625804152854),(1652,9408979012007419896009),(1653,9408839394920943370390),(1654,314465183056012789434441646124),(1655,50583642480708),(1656,1842018978516606982),(1657,9408947495606255362220),(1658,563012082002993225),(1659,117110941868084),(1660,959370086669557812),(1661,34088820334614),(1664,73752444949314404957192324),(1665,972894630923362356),(1666,1769943792292634630),(1667,1824027674583752780),(1668,1783495277937418316),(1669,1121517267924459668),(1670,3210111805282712813593),(1671,68727060693040),(1672,59379802611785),(1673,563003286044188704),(1674,563003284902903825),(1675,563000536661041204),(1676,137999716352052),(1678,56629211291680),(1681,563012082338537540),(1682,117110941712436),(1683,981902929958609095),(1684,9372080965826292457557),(1685,77078356133924276428005577),(1686,1148557009912176828),(1688,126452360945775),(1689,8523395679932774531204),(1690,7859236316688711581841),(1691,1148557009375371469),(1692,117109935161396),(1693,252565763055637102942576877574),(1694,277325772508900886745327173648),(1695,436892599463739424),(1696,563003284903239712),(1697,68726054035529),(1698,130305551278212),(1701,463906499438460975),(1702,2555823798538430366061444473651232),(1703,2089231806845254059076751080964100),(1704,56631426162767),(1705,7637744768020833730696),(1706,436896997912944662),(1708,292766964148076561),(1709,1107989974220161199),(1711,563009331411722260),(1712,6912770084),(1713,563017030878896181),(1715,72542264440274665255387161),(1717,59380540514349),(1718,73752777004220180550238404),(1719,119859250946199),(1721,572019282331312175),(1722,436900845800595473),(1723,25389656068923175989297158),(1724,4685909879624235933721),(1726,631419243840446817494164095028),(1727,328784215422476295),(1728,572025879736934494),(1729,1148554810553540824),(1730,9187451443338951557268),(1731,98834371735454046510235724),(1732,968384431541919796),(1733,328793011045695495),(1734,59927746158624),(1735,328793011515498503),(1736,105007051874326),(1737,46734143701000),(1738,4990042282926429514369593045598345),(1739,563012080392216629),(1740,563012082002829365),(1741,9335151500565008048196),(1744,508960090515644448),(1745,1139547611432943809),(1746,7969961822626344386713),(1748,123314012683421475182051360),(1750,508963389319012425),(1752,38083524775852071021019158),(1753,972865490711117959),(1754,77380587498676216043839513),(1755,192965498683396),(1757,55313042283370591749333065),(1758,463922444504834121),(1760,9076770979996407218326),(1761,1139547609352544449),(1762,572019281391935567),(1764,1842020078028251140),(1765,232759931426677612220204130308),(1766,68725181620297),(1768,1153027620096917649),(1769,9445881505702342967468),(1772,4575301488171192819785),(1773,508946894630887441),(1775,8523368657785120546951),(1776,563003285842878496),(1777,4612194978516762697760),(1779,29017724939481407440912404),(1781,9003002018649834406021),(1782,9187469459386929922181),(1783,46733271146501),(1784,9002898420460879396916),(1785,436884899660742676),(1786,9076811514592278274198),(1787,8117526774614506651700),(1788,9335178538107838930996),(1789,75264524615086170844102863),(1790,77380144799410672321093833),(1793,77380587521267341636927549),(1797,8523368657784918950023),(1801,563009331613147189),(1802,9003002018649834406041),(1803,35737685082157),(1805,9187437903399185727636),(1806,9076770979996205965462),(1807,1121518367436087446),(1809,9002984002601856114836),(1810,9408879927867479834831),(1811,9408960992110882447510),(1813,307038449625372706996845379616),(1816,9076798002144061571207),(1817,131957301747884),(1820,436889297707253777),(1822,4686035998007800373303),(1823,29140346839060),(1824,139102651064473),(1825,66498963782546636447826065),(1827,572025879736934462),(1829,1842040971433844782),(1831,571992890830938160),(1833,252558206309930223141543526404),(1834,571992890495352854),(1835,571992890495377430),(1836,4685864843627626668057),(1837,6815166954715201037145109479039009),(1838,508967235931873297),(1840,1153058410180829385),(1847,67294743462145358904603691075447914528),(1848,130299711848496),(1849,69826572509229),(1850,7932955736241568268438),(1852,140204713124056),(1854,463924642386616327),(1856,1139534415213011140),(1859,959364588171894836),(1860,1153061705292841113),(1862,139653010940109),(1863,3800470672084522532871),(1864,37782363340203724858834988),(1865,9076798001594171441305),(1866,140203907358873),(1867,423386197419933718),(1868,2089249138005804045390101610545156),(1869,1040435979809603750),(1870,2619698896935045136423),(1872,38386715538020300621275180),(1873,10847149439983603335174),(1874,68727060840516),(1875,34155954870293305093595161),(1876,79171347292193),(1877,83569393803297),(1878,1139543212715376833),(1879,1842018980395655174),(1881,123709689569481),(1882,423386197889835033),(1884,54431530262553),(1885,563017029805056045),(1886,117111478550681),(1887,572016532612743230),(1889,563000534513369133),(1890,9445818439365111021713),(1891,110621398517234025747955790),(1892,20937105661722705870220209271324483606),(1893,436884902009765913),(1895,463918596079820822),(1897,1148554810553540761),(1899,725163660230271068),(1901,98531217821736868141146180),(1902,6752080350259691896919),(1903,972894628239057032),(1904,4612068864532251320345),(1905,436899746692014148),(1906,76473782561602588071436305),(1908,1071983720075411639),(1909,1148554810553540823),(1910,572025879535558743),(1911,53332153114644),(1912,100061396803607),(1914,8855504629451168415892),(1915,572010485164662857),(1917,508960089911697440),(1918,1130524467044843668),(1919,1153060609606721724),(1921,7969898751338826875028),(1922,53331481927750),(1923,118209782268051),(1924,29620933344572776122720260),(1925,8523395679932775022742),(1926,1153060609539629209),(1927,972865490711117957),(1928,31133160660864922755940356),(1930,8117540287063126081677),(1931,66498890031621131545608340),(1932,30829859164184106292781062),(1933,9371954918369953095812),(1934,1837521980522930254),(1935,14295408774),(1936,139101174472756),(1937,255033179546553311831286497284),(1938,29140413743109),(1941,1112515566226948150),(1942,47833453633555),(1943,463918595274121235),(1944,314474552378742799696000426038),(1945,508960088569397265),(1946,33539064520742),(1947,35738289020960),(1949,495452590436966473),(1950,60480052453449),(1952,69827377774637),(1956,139103322218702),(1959,1324087980348203017),(1960,1121518367771648213),(1961,50583374045252),(1962,37480242588286357860892692),(1963,4649011904371877331020),(1964,62128984268868),(1965,62127977635913),(1966,47832447107091),(1967,563017029335531597),(1968,8302034751048126169233),(1969,74355948493304299130642505),(1970,7969961801733610037300),(1974,1080917243191697440),(1976,139652338819167),(1977,53332421533776),(1978,62127776063527),(1979,77077913344508664361976012),(1980,67103352950413652806238343),(1982,972865490711019572),(1983,572017629976780822),(1984,77078356160951921304854741),(1985,382851053470777349),(1986,38386900045993434027507756),(1988,309514329740787404001386004512),(1989,1819489987813892140),(1990,76473782543643171251028116),(1991,3763342978061292322820),(1992,4575211414528975290444),(1993,436896997912944672),(1994,210473383536231023117143687172),(1996,75566055071195379098886291),(1997,2656412220204165152772),(1998,463922444773285961),(1999,9408911456361728368806),(2000,2140065532221906542598),(2002,139104932864215),(2003,508967237542551600),(2004,38387195238944507204976679),(2006,9371594577064925274121),(2007,15089828479207433445385),(2008,11953868503918762827785),(2009,10847149437785721061430),(2010,60480052158502),(2011,999917878961954963),(2012,309514329667076999896604573728),(2013,2398355985746165424149),(2014,3542193746401240399948),(2015,9445872510601608790190),(2016,1085491219885859022),(2017,572024230469533775),(2018,132506252427473),(2019,10847365614963733708806),(2020,4575080794195117850661),(2021,1783478785128718412),(2022,572025878663061551),(2023,9408965508355497320620),(2024,4575080795294830805029),(2025,990909029500002437),(2026,391847256133115929),(2027,7933005263191407771796),(2028,90719708962869),(2030,16711024712),(2032,9335047914476721348704),(2035,4685972942113311342617),(2038,423386197419933721),(2039,391843405828792327),(2041,572025875844210733),(2042,9408979019154983493822),(2044,968391028141875336),(2045,7969961814378463568008),(2046,572008833883758630),(2047,391851654649405465),(2048,1139534415213011077),(2049,8191327264456335212694),(2050,77380587606836832525320352),(2051,240187571588602915924285325337),(2052,68725852823612),(2054,1315079681447600149),(2055,6577168429),(2056,968378385771577497),(2057,1842007985816510510),(2058,240188478282967622498522669102),(2059,4685936917166730846270),(2060,15089819488501457166344),(2061,436884902143983641),(2062,436895898267099168),(2063,68726725238869),(2064,34156250045217882449068076),(2065,69827377856572),(2066,563012082740928557),(2068,633902378470275654319527960798),(2069,4686036006804967137335),(2071,314474553005990655443782287404),(2072,495452590168531017),(2073,572010485164728400),(2074,4685981954812607651913),(2075,382843355748802585),(2076,140754468642868),(2077,972894628239057046),(2078,4169455102501000265774),(2080,46734747705364),(2081,382851053202612249),(2082,117659958190103),(2084,17114986961677228093904426061900455940),(2085,2089231806845364757556692634509333),(2088,563003285440110644),(2089,27204004159657834113449988),(2092,27203708975707365537128454),(2093,68723436593188),(2094,572024229798355023),(2097,562985691106353184),(2098,68725584339017),(2099,572013783632502857),(2100,1117010369560707136),(2101,8523395679932774555780),(2103,436891499951816712),(2104,441406094964236320),(2105,69826370871355),(2107,68726725271643),(2108,1765467683476127750),(2110,68726724976693),(2111,572025879736991852),(2112,563012082741190729),(2114,62129789599789),(2115,4612122903329531928601),(2116,33539064520726),(2118,4685981958111276752969),(2119,3763397025106856566790),(2120,4575301489820795904048),(2121,9408852906269715611783),(2122,16980295892),(2123,52232104517700),(2124,68727060938832),(2125,123315045795677840750624845),(2126,1819524072808636460),(2127,1148557009576755393),(2129,572019281995743291),(2130,38386973832958183657906197),(2131,1148557008704118973),(2132,2576138397605417973879515526840364),(2133,67627347927078),(2134,69827377619015),(2135,240189082819664412155060797484),(2136,1130522268021588116),(2137,56629546967087),(2139,56631426015279),(2140,7969952810476938174577),(2142,118210990178457),(2143,972894630453649558),(2144,116556286443604),(2146,62128782958640),(2151,123616465476733266517180420),(2152,52232909922372),(2154,222854899623069649558040739865),(2155,572025877991931983),(2157,328780366661976081),(2158,1646694),(2159,1567320846489067599),(2163,68727664549933),(2165,9445881522747994513591),(2167,436900846203641888),(2168,19647295310230786880356356),(2169,38386715538020300755558444),(2170,626471413061253009550160543838),(2171,7969898763983680381064),(2172,12953329760),(2173,9335178530961013309619),(2174,572024230267854903),(2175,972894627769270405),(2176,563017030140936269),(2177,1751935993403334700),(2178,3173222820734921252885),(2179,6752310062980900307046),(2180,360328106927661061),(2181,4612235519709502054408),(2183,279807698323351851813774393383),(2184,4612194985664661921840),(2185,35737685041172),(2186,132506252222647),(2187,69826370822199),(2188,16979746868),(2189,328798508603834385),(2190,508967235126427693),(2191,68726725025851),(2192,77380661434348274332541088),(2194,441397847553171511),(2195,10268778512),(2196,106115691372716),(2197,9076667379610442629270),(2199,4538191810746502094868),(2200,62129655373895),(2201,10847144912741254455302),(2203,680113367083835445),(2204,572019281391788079),(2205,69825297096763),(2206,2398346974700029247494),(2207,9408695262138332397718),(2208,25692551701197325070286852),(2209,495452590437032015),(2211,797199263834316873),(2213,117106310848599),(2214,2089231806845254059076751081005060),(2215,631419243840523382536120090759),(2216,123314603001751481291939888),(2218,14905478154053365456928),(2220,571990141984759834),(2221,8117526762517664243845),(2222,62127776047141),(2223,105563317608481),(2225,62129319895119),(2226,9408979015306290380975),(2227,3763527634444456501268),(2228,114912388489348),(2230,563003834994483255),(2231,232759024621528839717696741380),(2232,309521885379608566890307633196),(2235,314470925601283958557255327788),(2236,292763115857379348),(2237,666601471911624756),(2238,14905261974673242095622),(2239,69823436044574058253271172),(2240,109957337489490),(2241,8302007727800557142149),(2242,8523368657784918974599),(2243,292764215905984532),(2244,917576),(2246,314470321470447071964445335577),(2248,140200686117053),(2250,980482665629869768148489871384),(2252,423386197420032007),(2253,360328107061862407),(2255,10847149437785721086006),(2256,572013781216280623),(2258,38387453335714109019439118),(2259,1139547609352544404),(2260,1139542655241158743),(2261,37479061866044756433608726),(2262,563003285440045109),(2265,563009333223759925),(2266,65289927318511755197464628),(2267,1646704),(2268,1144031967324389497),(2270,14228070487),(2272,490925348289355796),(2273,1819489987679658030),(2274,572025875709927444),(2275,8264825944947502260245),(2277,1139533865389334624),(2278,382841706414252057),(2280,680090276534157337),(2281,314470925711986937148620578848),(2282,122602056712224),(2283,1121517267924459716),(2284,423386198628032519),(2285,5963711797206095146526712491319300),(2286,563003286044237904),(2288,314462765019847561098163421208),(2289,14362312789),(2290,35738087759892),(2292,38387933104204405648506956),(2293,1139528367697559616),(2295,1134976932669825109),(2298,2576118579078961000193125115068422),(2299,116551789518869),(2300,14610393316862055637047),(2301,14646994047942407692292),(2302,414377899861647385),(2303,869283243667693588),(2304,14647043574892045975570),(2307,2039920),(2308,572019281995890735),(2309,563012082338471996),(2310,328791911534084101),(2311,314474552378742799696000426028),(2314,572019281391910959),(2315,140204444491989),(2316,69827377897582),(2317,563003286044237856),(2318,1013427027905290373),(2319,572024230469304367),(2320,572025879736574005),(2321,8523364153085175996551),(2323,38388006891177951707627582),(2326,563012081533067317),(2327,69827377897575),(2329,270246217769164845),(2330,508967238280945737),(2332,252566972018359216770139103300),(2334,999917328065290387),(2335,34088551882759),(2336,563017579560869933),(2337,27808430162463454560198676),(2338,4685909891720541642807),(2341,18777556463294794725403984451183124484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec39e89f50b85 0x13bc2c6859b01c2 0x33a2070c0e3028a 0x48b443d40ed8ace) (w 0x174c5fc411f90ee 0x54617a8d5f053a 0x3b408f83eb1125 0x38c0a280e10c06)) (q (w 0x4122070c8871106 0x3b2c55483250496 0x2ba41b68273080a 0x38402840ed830a) (w 0x65404190f681c3 0x18548d9411f8a12 0x3860708886828b 0x3a8a0b2c4cf0b05))) (q (q (w 0x8162e4876f075e 0x224c07086d71101 0x117c0c8885087d7 0x1b94459893d0b5a) (w 0x25442ac440b82fe 0x13dc6c4840b01f6 0x107c06b92428817 0x24f40c28c491a26)) (q (w 0x35e37288691166 0x374c17581af13c9 0x15042d385711242 0x222c20fc04704fe) (w 0x1d6c20580d701f6 0x38c36183eb0dca 0x107a06bc65501c2 0x3ec36b89070eb6)))) (q (q (q (w 0x1b0c06b88fb116a 0x38a06bc65501c2 0x220c06b83eba36e 0x3b9463c8d8881af) (w 0x224c36c888b0d56 0x1f0a205c0e101c6 0x2fbc6059155224a 0x323c1c7860f04c6)) (q (w 0x1dbc1b685c91ac2 0x50c00a8262871f 0x4554807900c84c7 0xe3c1318c0b0f56) (w 0x219477d8c950ede 0x38c1e485c9013a 0x1aac36c8ee50816 0x98e44980d701c2))) (q (q (w 0x222a1c7c0171ac1 0x3622131c88d04c6 0x3c22205c5411dae 0x1724752801f0856) (w 0x1ea41b6889a883f 0xbdc43a81ad030a 0x1bdc20f8d23003e 0x32242058c4f0c16)) (q (w 0x38c131888b0a82 0x38c8db80d701c2 0x98e1c58f5881af 0x35e02880d71105) (w 0x2d0430580d31511 0x11a669580e28817 0x21942cd89f51b11 0x11ae07080d701c6))))) (q (q (q (q (w 0xa847e782391571 0x9fc52a81b51a32 0x11c640286f68473 0x443c2f544759ace) (w 0x11d417b90210bd2 0x321c2e4901f223e 0x11d632a88b514de 0x3edc00781b30471)) (q (w 0x1adc449847501f6 0x11c211cc4ef0b1a 0x1634126884d0c16 0x107c647447189de) (w 0x11c4177888d0c16 0x38c23582391126 0x38406b865508d2 0x3df206bc3eb1106))) (q (q (w 0x35c02840e1832a 0x20c07040d7910e 0xafc10442398a12 0xd245088afa8413) (w 0xafe27b80830326 0x8444480e301ae 0x8cc0c1884c87d7 0x2046a9423390ca)) (q (w 0xd04047856f07ea 0x65c1bb89290676 0x8cc18b873704ce 0xf24447873706c6) (w 0x37c55988928103 0x2a22119c88f10ca 0x2ff43058c4f052a 0x204119433b90f6)))) (q (q (q (w 0x35c440888b111a 0x20602883eb01c6 0x142a119c02111dd 0x1d0401088890336) (w 0x20606b80e30102 0x37c12d88311511 0x96e35c823d0676 0x2ff414786eb0949)) (q (w 0x182c7528c8f0eca 0x23ec8e388ff0b92 0x10b435c823d04b6 0x8f604080d7111e) (w 0x1d041e383b50b7d 0x20406b80e3047a 0x5bc5b9408180a2 0x3c84355831102df))) (q (q (w 0x1cdc36c841512ca 0x102c449423d8d6e 0x8f44458081111e 0x20417180d70102) (w 0x206443805101ae 0x35e09e8faf0285 0x66c1bc825313e1 0x20430180e2847b)) (q (w 0x492c1178d108103 0x2a545038bf101c7 0x22b445588b71166 0x425c60d8b00845f) (w 0x3bec4428da1070a 0x492c5948d1084b7 0xe1456183db0ee2 0x61c4428b3308b2)))))) (q (q (q (q (q (w 0xa3e447825b1106 0x1c1c14791ad1105 0xa3e44584c30bbe 0x11641c280e307b5) (w 0x122c6ec40e38026 0xb8e34d90410966 0x8be040828f045d 0x220c447809d04b5)) (q (w 0x222c26187070266 0x38c479422f845e 0x222c4fb802111a6 0x38e11789b3045e) (w 0x53c56180d30ee1 0x31e4503838508b2 0xc8c4478f33110a 0x49c78382c1124e))) (q (q (w 0x73c2ef88650986 0x1c8c774422f8102 0x8bc445425b89ca 0x96e35a825a845f) (w 0x1a7412d839d1585 0x49c4f082c113fa 0x2324462886b08b2 0x38c0e7822f117e)) (q (w 0x410c442422f8102 0xab42618c15091a 0x50c09e80370dc6 0x107212dc0df030a) (w 0x152c40e881b0886 0x98c259848d0916 0x3ae491683852082 0x37c12d88d511fa)))) (q (q (q (w 0x144071822f1106 0x21639a808481c7 0x214117d22d1125 0x72455e425b90ca) (w 0x2aac50e82f51976 0x9cc0428385121a 0x96c46c88b710ee 0x193a0e4c0e30102)) (q (w 0xe14171425ba45a 0x47343be89470212 0x268c49781fb1502 0x1ad412d888501be) (w 0x36d212dc1330b1a 0xe1436a890d0ace 0x96c46c88b71502 0x220c07180810392))) (q (q (w 0x23cc0ec822e8393 0x8436181c920d2 0x2145c141c981c6 0x34446ec865e810b) (w 0x2d541fa86090a36 0x45941a186270ade 0x1cd444f88330b1e 0x1634156808510f6)) (q (w 0x49c8014085a45a 0x21443b41d989e6 0x73c2c681d910da 0x163c7a48288810b) (w 0x3b8444941d98e6a 0x724040808503b2 0x216441888501c6 0xb1c77a80f5142d))))) (q (q (q (q (w 0x21c4380868d032a 0x3d246da90eb1336 0xe1444987350b1e 0x41a446988f3245a) (w 0x840e481cf010a 0x20435a86c301c6 0x202042c0810bfa 0x17e404240e38bfa)) (q (w 0x2a4c5c940858102 0x224c35a8737214e 0x2df43da8699050a 0x204440833f039e) (w 0xb7c43b40f5810a 0x2c3454441c990da 0x73c80881c901be 0x2140408881067e))) (q (q (w 0x451a07ac88b01ea 0x429c7fa83730c4e 0x123482041d98e6e 0x2a7206cc0d9045f) (w 0x36412dc01308b2 0x7641918a47247e 0x21407a88930bbe 0x366442888f0102)) (q (w 0x15c418c82eb143d 0x11642d6817f184e 0x2dac12d41d98a82 0x98e523923f0e86) (w 0x177c131832303b1 0x150426180850102 0x221406c80f5111e 0x3d61c28ca681b3)))) (q (q (q (w 0x2042fe80d91115 0x76606f8ab281b3 0x234a131c0d923c5 0x23ca147c02119ea) (w 0x15042fe828f0042 0x98c06c82330102 0x23cc0ec887081b3 0x2042fc80d883b3)) (q (w 0x17e42fe807281b3 0x1a6459b40738e82 0x1824271423396fa 0x3d246748701152a) (w 0x98e3a0858f214e 0x66c2858c8d1159 0x19a443482631176 0x8cc3a085f9116e))) (q (q (w 0x21406c805100e6 0x3f1c34d42638102 0x2fbc3b0844b0f62 0x12bc792848d1eb6) (w 0x362c46e82730e5a 0x21ec118890d11ba 0x21dc07a886c8463 0x2214646888e851f)) (q (w 0x5a4118828f01be 0x1ad42fc858d04c6 0x14403985fd0bbe 0x216040808501b2) (w 0x6bc0eb914f001d 0xbfc33586890502 0xc7407b853d2232 0x3c0da89ee81b3))))))) (q (q (q (q (q (q (w 0x73c78380fb1d36 0x214040888104fe 0x1ccc0ba86fa836b 0x1e9c033417598ee) (w 0x10943078e5d035a 0x5456191310746 0x19e1c2841d0896 0x20404280d91125)) (q (w 0x914516863c81b3 0x1824332865f2262 0x1b0c29b853f1146 0x3d6c03387ac83af) (w 0xe145608a7d12ee 0x19c18e81d680cf 0x11641c28ac31836 0x130c2ef88850d56))) (q (q (w 0x34fc80340678e0e 0x21dc1c281851836 0x222c441806711b2 0x2140da80d91126) (w 0x19e04085fd0102 0x40647c580a306bd 0x61422783ed0ffa 0x3dc8bd40a388ae)) (q (w 0x2a3c4b140d98a82 0x2b046898923089a 0x3640e4818517d6 0x1eb206cc5410986) (w 0x373453e83851dc6 0x150426180d911b2 0x21404085df0bfa 0xb7c2fe88be81b3)))) (q (q (q (w 0x19c04080d91192 0x5d444940679116 0x2ef206cc6b50c7e 0x19c04280d90bee) (w 0x478c033c88b0102 0x5d684a889281b3 0x214010905111a5 0x36403380810bfa)) (q (w 0x1aac2d740679116 0x14dc5f9872d0e6e 0x1464037830f18ce 0x21403380290d86) (w 0x345c20588d880cf 0x38c04280670a82 0x14404085f91116 0x163439a814880a3))) (q (q (w 0x1cd4355902880cf 0x144449858d0d6a 0x223a028c081010a 0x1442fe888510fe) (w 0x8444480850102 0x14644380810bf2 0xb5483886270b8d 0x440c3c0406f937a)) (q (w 0x20600d80e5094e 0x9143e2860b223d 0x6147658b8b20c6 0x1064040408585ea) (w 0x22a06cc1a90103 0x38e19f81cf2022 0x1d8a072c3a700b5 0x36820a4c7b31782))))) (q (q (q (q (w 0x343a0dacd411f96 0x2aa458181fb232a 0x27520e4c8a51346 0x75e155894718fe) (w 0x314a118c7871829 0x2746d042639532 0x188c5008724851f 0xfd2171c6990502)) (q (w 0xc6634b86df165e 0xcee13d848d0d05 0x310a1a0c7352241 0x49c16443438a86) (w 0x9ec05c82ba86ef 0x1b0c720875a84f7 0x3a4c7188c2486f3 0xe8e27684970d6e))) (q (q (w 0x104455482eb0a9d 0x15a471184b701a6 0x4246c843a78d52 0xe9c53284df0746) (w 0x14427684970d6e 0xde402843a38db2 0xed617a89f286f3 0x13b41d1888f1126)) (q (w 0x129c50e43a380a2 0x22041d18882878f 0x10ec65e8b488747 0x29941fa8e931c62) (w 0x2734666840f1a06 0x12f41bc83a31722 0x14427684970d6e 0x29940178e9286f3)))) (q (q (q (w 0xe8e27686b7186e 0xfd21f5cff9130d 0xe8c3ad836314fe 0x1b0c2768379186a) (w 0x3544ac437980a2 0x42462f813d0646 0xe7432f8ceb0c4e 0x18c02e82d50806)) (q (w 0x1adc02884970422 0x102e2e48dac8747 0xe8e28e83a31f22 0x2b040c28da10ae2) (w 0x22ac456886908b2 0x128c45b88b3116a 0x103e36c86e500a2 0x2b046c789571719))) (q (q (w 0x223400984591b42 0x1b64755888f10ca 0x1a846f944198d6e 0x107e0c282731a96) (w 0x107a20cc4191115 0xbcc1768ae92092 0x21b40768d4b030a 0x9cc46c88d511ae)) (q (w 0xde420788830832 0xb542f38f34881f 0x18ac32f8f91185e 0xbac12288a30c12) (w 0x255c1ad8f3706be 0x36842d685370a3a 0x1b6437284a30d86 0x106622c80510d52)))))) (q (q (q (q (q (w 0x1adc43b8875013a 0x1ecc5ff9132884b 0x42147c587bf0ed2 0xc94194872f0c4e) (w 0x394c3e1442d8646 0x406c79b8769048a 0x18c2168c19080a 0x116420c821100ba)) (q (w 0x1b6402884970d6e 0x29e46754419830a 0x326221dc39d079e 0x1064447445780ca) (w 0x1d6c440840f084a 0x103e44283790d86 0x109604e8b0f0b55 0x222c1bc840f0ae2))) (q (q (w 0xdf4663440f9106 0xf1c55544699a7e 0x11ae1bc8864878f 0xd447c582b50ed1) (w 0x1cac3138fa70cc2 0x9cc5c6836d0646 0x11c60c28da10ae2 0x224c6a084691601)) (q (w 0x11a628e85370986 0x197c201840b1601 0x1c1c191872b0c4e 0x1532205c5710a3a) (w 0x1efc2c282ef07ce 0x110c122881b104a 0x3064202901b1e6e 0x147402884a30e0e)))) (q (q (q (w 0x42621f3c1851b42 0x102c39589070c4e 0x11c420c83e70646 0x84402e80631102) (w 0x2b0422c8da10ae2 0x14424b86b70986 0x223c2358185081e 0xf9e441888b110a)) (q (w 0x30dc532802f09b5 0xbe27484970d6e 0x224c44682f501d9 0x125c4ee8c1e8817) (w 0x103e1fa839309d2 0xbc440840b111d 0x220c432888b00a2 0xbc3ad8363081e))) (q (q (w 0x1b0c1bc83e7186a 0x2bf4432437980a2 0xc2a205c05107cf 0xa3c436430b89da) (w 0x102c1bc428f90ee 0x12407c81548817 0x14456d84ed024e 0x15c414780498d6e)) (q (w 0x12443983790816 0x11641d1404986f2 0x22144468da114e2 0x1b940c280510946) (w 0xde444786d70db2 0x35045ca428f8092 0x29c428e888d1126 0x61426187071b42))))) (q (q (q (q (w 0x124147888f110a 0xe8e6d08884851f 0x102e44781850ae2 0x220c4458049051e) (w 0xa3e2f78c608093 0x30d427486b718ea 0xfac270440f80a2 0x125c093808300f6)) (q (w 0x251425c407b89d2 0x13a467285a70a6e 0x1ec04e8393092e 0x103c2b886b71106) (w 0x1b0c3ad836307ea 0xde4024802f186a 0x3e02024c88b00a2 0xc94440407b8d6e))) (q (q (w 0x221410e8d41136a 0x2c54831835b0492 0x2bd4754436385ea 0x3c20d889306c6) (w 0x13c5d08121078a 0x13b474984df1c62 0x13e02884970d6e 0x21d443d809d10b5)) (q (w 0x1ec027886910da 0x562027c0510092 0x46d4007817111ea 0x27346668e311a06) (w 0x1ab424b86b709da 0x222c028804f10ca 0xad422b404f9106 0x112469f8211002e)))) (q (q (q (w 0x2aa4176841e802f 0x1421bcc18515d2 0xf16024889300f6 0x16b4642843b0c71) (w 0x3254237853b1912 0x1443838d1d0b92 0x195444281851a82 0x1241e28881111a)) (q (w 0x2d32027c88b009e 0x40c56c43c586fa 0x19440c43eb85ea 0xbac0d28a3c881f) (w 0x3cc14189c1054e 0x24a462f42838d5a 0x4b44f383f4883f 0x30d427482bf02c6))) (q (q (w 0x13a47188c7500a2 0x12c02484970d6e 0x31d4147860700a2 0x181c2748c350d6e) (w 0x2b846f5412d80a2 0x125c276906b1c4a 0x10b45c6428f8d52 0x4c22c81851b1e)) (q (w 0x177c35b88811106 0x14463788850db2 0xa3c432812d111e 0xafe445812d00a2) (w 0xc8c1be90b10c45 0x1444408947155e 0x23fa216c885111e 0x23f446288b3076a)))))))) (q (q (q (q (q (q (q (w 0xe7407e8109085a 0x13b4749906b09be 0x4b463784970d6e 0x2d72216c2bf00a2) (w 0xbd419186230d92 0x22ec455843ba10e 0x10b40968865116e 0x363c238446b857e)) (q (w 0x96a238c013030a 0x11d660c8a47247e 0x1b0c3ad84711105 0xc9400b89b488e3) (w 0x8740f982491a82 0x61450e908705ea 0x11c4464890d0dba 0x11c602884970d6e))) (q (q (w 0x236446e843b117d 0x31bc432846b08e2 0xafc216812d00a2 0x1cdc2ab42bf9116) (w 0x48fc0f8908e885b 0x1cbc1918929148e 0x41f432f86270452 0x1f245d88da088d7)) (q (w 0x30cc3dd84292262 0x343c83e865f0452 0x224a238c4590c16 0x11ee0968051085a) (w 0x11ae22c860b08d5 0x11ac3648aff08e1 0x177c1a786b70e0e 0x31bc442847b025a)))) (q (q (q (w 0x2204447812d00a2 0x384a15fc88b057e 0x11ae45d88ab14de 0x251c19185f10e5d) (w 0x154425c837d08d6 0x487407e831907ea 0x424c03985dd20d6 0x139c59786b70992)) (q (w 0x2fdc084812d092e 0x19a039c051057e 0x21aa033c6b70d52 0x19c43d8877076a) (w 0x4b424b84e7165e 0x1cc4408051057e 0x16f411a91688633 0x2fdc63785610972))) (q (q (w 0x4b402882bf09ce 0x934447407380e6 0xbd406980730332 0xc6444188931556) (w 0x125c2738b2f00ce 0x220402882bf025a 0x35b420485ba80e7 0x1ca429286870aba)) (q (w 0x251c19180730e82 0x139c59786b71102 0x2fdc084812d092e 0x3e42039c051057e) (w 0xf9c039406f80de 0xf044f4419980a2 0x1adc63084e5227e 0x3e641fa42bf839e))))) (q (q (q (q (w 0x228c6a286211962 0xf04202800f05d6 0xafc272832313de 0x125c35b86c318c2) (w 0x4b435486d918de 0x1ba18cc05115c2 0x128c35b8ac11a7e 0x2ba037c18500a2)) (q (w 0x228c71981e904be 0x2154057c0ad02d6 0x120c28d853500de 0xe5c015802707ea) (w 0x31bc0818cb106fa 0x1b64772812d039e 0x1cc0cc83190012 0x14457084970d52))) (q (q (w 0x224c44588830d86 0x2174057853480df 0x9c66083f50906 0x32c41be83970056) (w 0x1aa457080090206 0x236448683190db2 0x1b0c03788fd1192 0x6640968c6f092e)) (q (w 0x4b2037c05100e6 0x220c37281990876 0x2db2057c88b111e 0x61480d81410486) (w 0x7a671585ac82d7 0x6c4445816b1105 0xc8c4f7810918c2 0x19241de86fd09ca)))) (q (q (q (w 0x1adc0cc80af00de 0x14409681cf092e 0x2774658406f80e6 0x6c40ef8023004e) (w 0x192432586f304ba 0xafc7cf87b50d3a 0x125c037833f16fa 0x144039812d039e)) (q (w 0x14403388928047 0x9c1f5888e804f 0x2fdc63082331106 0x1cc01184e7165e) (w 0x8e0288497025a 0x144096828f10c9 0x41ac0d98e86804f 0x1adc171886509da))) (q (q (w 0x1b0c3ad8051025a 0x8c15b80270046 0x8c20c8880804f 0x31bc4458885004e) (w 0x220c4478051025a 0x2b042348da080cf 0x221444780510e0e 0x1be099809d1116)) (q (w 0x9c011812d18de 0x9e033888300a2 0x1a240e883c11af9 0x27746fb81af054a) (w 0x125c692830f020a 0x192420f40678d5a 0x41403381af1956 0x4b40288d25061e)))))) (q (q (q (q (q (w 0x1212013c0270046 0x125c2739093165e 0x8c3f680270d5a 0x220a011c051025a) (w 0x279c6934027809e 0x13a42f78163130e 0x13a426d804f986a 0x14424b86b7004e)) (q (w 0x21346238aea804f 0x9a47448865081e 0x5ea033c39d0e7e 0x187c04982651fb2) (w 0x190c1fa8d6f0ad6 0xc8c394872b0dbe 0x19c2728109128e 0x125c1898881110a))) (q (q (w 0x33cc0f5873f00a2 0x222c30180230d6e 0x8a033c023004e 0x19e03380738bf2) (w 0x21ac50e80811555 0x24e5ff8ade8103 0x144011807b1125 0x33cc0d78d2480f7)) (q (w 0x19c01186b7004e 0x202013c07300a2 0x21a450e8b1503e6 0x2c04385894280cf) (w 0x1c1c2618017111a 0x195402884970d6e 0xd841ad821d0046 0x350417a824920c6)))) (q (q (q (w 0x22140288afd10ca 0x1ec0288afd013a 0xc4c1b94017804e 0x9a439f8cf3067e) (w 0x8c35b80171106 0x8c301888b004e 0x318200bc0230bf2 0x270c10682a70366)) (q (w 0x31ec07d827f0d5a 0x1adc0288027002e 0x15845ed40178046 0x12c27385f9081a) (w 0x14424b8023002e 0x8e63f8c50802f 0x9e02884ed10c9 0x224c02886d9074d))) (q (q (w 0xfd402884971102 0x9c00b85930b22 0x222c04e8f6c804f 0x15c4441813300e7) (w 0x224a03dc0170b1a 0x16441fa807b1a6e 0x14400b80270b26 0x10b42e58304804f)) (q (w 0x1adc69b85690e6e 0x1440138893092e 0x5c2c9859107ea 0x1ee39b814c804f) (w 0x20609388570615 0x3ba4296871b1089 0x135c73a869d050a 0xfd42b480bd09aa))))) (q (q (q (q (w 0x2be35485930b22 0x12ec05ecddf1e3d 0x1ec02481cf015e 0x125c3548d370ad2) (w 0x16441fa858d00a2 0x9c44980170b26 0x16342b88072804f 0x164c2c883f51a6e)) (q (w 0x27344418051002e 0x16441fa84150ad2 0x224c02880170b26 0x11145084027804e) (w 0x1c2c0698c7902a6 0x16442c985711556 0x222c02884ed002e 0x220c00b858d1102))) (q (q (w 0x216c0334073804e 0x1cc4358873013a 0x163401388810946 0xd8a033c051002e) (w 0xf2404e888b21de 0x15c403388830266 0x19e01380170b1a 0x13b485f8445141d)) (q (w 0x164402884ed033a 0x19c43280170b26 0xbe41a3847080e7 0x24fc0698aa91606) (w 0x11641a78707001a 0x86483e8d4e801b 0x2dc3058c4108e2 0x1c1c69a893f1672)))) (q (q (q (w 0x5fc4ee8273069e 0x2134048888f0026 0x35d401380671eda 0x1cc2b880511102) (w 0x5c2c9859107ea 0x1ec0068f1e80f7 0x213422c80910b4a 0x27747b6817f111e)) (q (w 0x9c2c9859107ea 0x1444408d7500ce 0x222c03980170ae2 0x27a006c0170b1a) (w 0x10e02180b117be 0x1cfc1348e8910c9 0x5c2c6888a80f7 0x311c0488042813f))) (q (q (w 0x213423c873f04d2 0x3404f80731aea 0x16441fa857100ce 0x45fa006c0170b26) (w 0x49c0e790ff1e0e 0x125c432804909da 0x10e00b858d00a2 0x24fc59c81c71e0d)) (q (w 0x2192024c091084e 0x144021833f0102 0x220a021c00d0792 0x5c02183c90816) (w 0x24fc5268f0680cf 0x99c04881970162 0x35d42d5885d088e 0x15c46d089dd1e3e))))))) (q (q (q (q (q (q (w 0x5c2c9859107ea 0x122039c61b00a2 0x60c42689dd1e3e 0x186c19f807302fe) (w 0x16441fa805100ce 0x10c00680170b26 0x10e00b858d1116 0x219434684ed1c29)) (q (w 0x15ac24b86b7058e 0x5c2c9859107ea 0x12609581cd00a2 0x219402485f915b5) (w 0x10c00683c900a2 0x8742248d3c8093 0xd8483185ab2436 0x220c17a809d080a))) (q (q (w 0x16441fa83f70b1a 0x10c32a80270b26 0x5c2b88d750266 0x135c6f540498092) (w 0x3c1c3da82c1001e 0x1244454067892e 0xdca024c0170b1a 0xcfc134873f04c2)) (q (w 0x3600680430092 0x125c2768ccd1c45 0x1bc44140438d5a 0x1b941e4858d10ca) (w 0xfd40068043004e 0x14400b85930b22 0x3402188648093 0x5c2c9859107ea)))) (q (q (q (w 0x1724237406f80a2 0x11242fc888d1a3a 0x2742d385ab0a76 0x16342b888831102) (w 0x124021802707ee 0x164c2c883f5001a 0x3a021c051002e 0xb0c09482e1020e)) (q (w 0x320c39087190592 0x10c07d85f90b96 0x5c24b86b70092 0x222c028800d0d5a) (w 0x390a021c0170b1a 0xa0c426810513ba 0x223c6d0817f0306 0x16441fa857100de))) (q (q (w 0x14401380170b26 0x225c55b4027801a 0x34c6588a370822 0x111c29b807b23fe) (w 0x2d2c0bf85ab0b4e 0x15c401382690e7e 0x164c2c883f50d5a 0x340218051002e)) (q (w 0x3600b858d1116 0x221443284e914fd 0x164c2c883f500a2 0x2212013c00d002e) (w 0x13c2704043801a 0x12e4069813d0212 0x125c35b85a70a6e 0xe4c27480270ae2))))) (q (q (q (q (w 0x164c2c883f50086 0x3312021c051002e 0x13c510894508e6 0x213427483930ad6) (w 0xfd435b8183110a 0x9c02185930b22 0x222c006801700a2 0x1a6a006c0170b1a)) (q (w 0x3c7435f8127138e 0x22542bd88871102 0x36842b884590b5a 0x26d200bc88f001a) (w 0x18a49049117210a 0x15ec443888d1df6 0x9e6d08459112a 0x5c447800d0a36))) (q (q (w 0x11644b485ac802f 0x12600688948087 0x1fd4027c3851db5 0x130c443853f1a12) (w 0x1be2bd84590bbe 0x11640248da10b5a 0x5e4328017111e 0x249c1ec839d2479)) (q (w 0x14fc580407380ae 0x106c26188ed00f7 0x1a6a040c00d0a3a 0x9c44086bf024e) (w 0x271c6d0851d0ae2 0x3422c85ad1e3a 0x3e42048c41b004f 0x2e1491a84030086)))) (q (q (q (w 0x16b428e80810122 0x10e22c841b1b42 0x36842d6851d00f5 0x17ca03dc4590986) (w 0x27f434e84e5087e 0x1aec09381cf13c2 0x1ec4764081877a 0x36842d6806f001a)) (q (w 0x219422c841b0086 0xd7c10f90128087 0x1ee8bc909d06b6 0x5c1fa8043111d) (w 0x1747ca4017910a 0x37c77d81430dc6 0x221c021cda10af6 0x27e00b80918092))) (q (q (w 0x174371857b1f29 0x2c61e89140815f 0x2be05785ab0892 0x4ae0a186e300ba) (w 0x27c473898f203a 0x221400b81330092 0x15ec0378026802f 0x219422c85ad1b42)) (q (w 0x9e44788870092 0x263c095406f8122 0x4cc03788e7121e 0x5c1fb800d004e) (w 0x1ec0274017910a 0x407460e83ed138e 0x274444940278b5a 0x1fd4013804f9106)))))) (q (q (q (q (q (w 0x40742618d091a0e 0x9e2d685410af6 0x8da037c127029d 0x1bc440407b8656) (w 0x34c03d912718f2 0x15ec22d84c3155a 0x9b2048c0270b3a 0x53c4268a110112)) (q (w 0x2ab4069912718f2 0x167422380911106 0x5c432802708b6 0x31941af40278092) (w 0x2463fe8ced213a 0x19fc76383a91d1d 0x12a40f982970cf6 0xbcc8bc83611d5e))) (q (q (w 0x20f41f685a70122 0x30742d584490ffa 0x3f245544091a03a 0x2d6c650409f9346) (w 0x109c1bd804d2252 0x34c0748173001e 0x2240478a11029e 0x218403e826d0166)) (q (w 0x1954134819313a2 0x16ac2238883009b 0xc8c1c28ebe811f 0xc5c7568ec50c12) (w 0x21ac425887b0e92 0x14dc38e8091011e 0x16ac2d3845b0892 0x12400b8655004e)))) (q (q (q (w 0x32dc58b8292802f 0x5e00b8886804f 0x18c02e80af0091 0x221c06f901d0286) (w 0x28a200bc885002e 0x1c02047c0d319b6 0x24617583571ce2 0x2be0a780891421)) (q (w 0x26ec0e78baf0531 0x49c4218def111a 0x224c44080910d7e 0x167c2d18537111e) (w 0xd54513806e8123 0x2a1404840b380fa 0x1b0c006834f0eb2 0x3c6455440918b36))) (q (q (w 0x1c5c88282550452 0x4784531832b007a 0x3a663882731caa 0x57c3288b27036d) (w 0x9ac09383550166 0x4ae006884d1102 0x57c16282870475 0x4ac048412d8d7e)) (q (w 0x5fc261859f01d2 0x336a048c187069e 0x49c03780b301a6 0x1ec426888100fa) (w 0x3bdc0c3817f0986 0x1242cd809d0122 0x2a4894407b802e 0x223c44185310c62))))) (q (q (q (q (w 0xc8c38a87170da6 0x5fc4408127025a 0x5c2cf853f0a72 0xbf2048c04900f6) (w 0x271c55489a303f6 0x178444940a98fbe 0x14c431783230cc6 0x3c740bf8883111e)) (q (w 0x15042cf82b10152 0x8a438b40a98b46 0x2a404840b38662 0x24600b804900f6) (w 0x24403d8541009d 0x2204039806e8123 0x1be0bf85710b42 0x256c464807d1595))) (q (q (w 0x9a4600804c80e7 0x116c22c80731106 0x23c03785a5088e 0x1360248ef702fe) (w 0x3a84050837f17e1 0xcc48428663174a 0x8dc387888f065e 0x3bdc26185a10aea)) (q (w 0x99c05780b480df 0x11644ad88c900fa 0x5fc03785a5088e 0x12477b808f009a) (w 0x134415804e809b 0x219403d80170122 0x743b0404d910a 0x46c882878b0966)))) (q (q (q (w 0x13e5b78273247e 0xa62037d13b0e09 0x26d41998a99159a 0x14e406f8f1d0fd2) (w 0x18bc90a806f0a7e 0x1be0379215174a 0x1ce45d8ca10e4d 0x223c0398b751125)) (q (w 0x168c2cf854100de 0x60c44a81330a6e 0x5c0bf804d030a 0x5c55f8aad001a) (w 0xf6a037c04d01be 0x15048d58139070a 0x24bc13981850b46 0x5c0378aad1542))) (q (q (w 0x5e442804d01be 0x96a026c3e3211d 0xbb48ac89390182 0x298c01e832b0da6) (w 0x3b6a01ec2731caa 0x1a0c14d87f90ba2 0x70c06280b90f6e 0x1b4c88b862904b6)) (q (w 0x221a037cf7504e6 0x18a423a4017802e 0x1c5a039d117065e 0x30b203dc711225e) (w 0x3f4414d408f841e 0x135c52d40918532 0x14bc0538e79063e 0x220444a85371122))))))))) (q (q (q (q (q (q (q (q (w 0x3e9a050c5411126 0x4794298831b1a62 0x26d4317865e8153 0x7bc38181f10c12) (w 0x1a6414281c71492 0xc9c19182c50582 0x2a48e880af865a 0x37c22c85fb0d46)) (q (w 0x2a635f8891030a 0x14e429887fd0389 0x18c480940b58a7e 0x3c7418d871706b2) (w 0x167c29f85390a62 0x167c4ec83388173 0x3a609388648183 0x1a8c05780c10169))) (q (q (w 0x1afc29f85390a6e 0x2a444880e908b2 0x28429f85390a6e 0x2a64bd888f055a) (w 0x914085896b0f7d 0x24248108fa7027a 0x479417582f3014e 0x17ec0c282730532)) (q (w 0x2be2978894814f 0x28444880df014d 0x28629b85390a7e 0x22543988f0d10c9) (w 0x2e2050c0a11122 0x220405a859f0562 0x29c1958880814f 0x25ec44780a90142)))) (q (q (q (w 0x18cc38b40a187de 0x1a6487d40a78af6 0x28605088868153 0xe64383859b1d19) (w 0x10444a48e8c816b 0x37b48eb83990b36 0x2e627584971ea2 0xbe05c802f1129)) (q (w 0x37b401786050169 0x125c7a891d709d6 0xbe29b88910142 0x17b2050c6051e35) (w 0x166c21240b59afe 0x342c07c8f510ae2 0x22444b485370c0a 0x2244300802f1126))) (q (q (w 0x2e607c887c805f 0x125c36c87310729 0x31842cc40c189d6 0x240447e86290872) (w 0x37b478f80c11f4a 0x1ac424b84eb1a16 0x238a060c5fb111a 0x14dc30080c11f4a)) (q (w 0x37f41f940c1805e 0x223208dcfc10e9a 0x22542b8888f1b02 0x17ec7a8888b0b1a) (w 0x1a3c2b1412b9126 0xc1c2c685bb0862 0x4ac443412d8e72 0xbc29b80c10c02))))) (q (q (q (q (w 0xcac89b8a8c8183 0x3e94017888a8257 0x1804916888e805f 0x13c42fd812c829b) (w 0xbc0a68892825b 0x37ec08d402f8182 0x1ce42c6812d0b76 0x3e9444940c189e2)) (q (w 0x2d5a096c88b0237 0x2eec41d874702da 0xbe0178890829b 0x3c6a0afc9a11115) (w 0x220a0b1c7070792 0x1ac401784eb1b46 0x2234414888482d7 0x221c18b87010c12))) (q (q (w 0x1a8c2fd85371cc2 0xbc0b588830e8a 0x5ce87c900482d7 0x475c2758ded0141) (w 0x1c1c29b84971ea2 0x5ee12386628143 0x2860b580a102bd 0x5fc0cb8fad0285)) (q (w 0xc5c84f900511be 0x2fec730888701be 0x25c435185371106 0x21f20afc02f0dca) (w 0x1a8c0af886b213e 0x23b20afc02f0a6e 0xea482c416b9a52 0x30a444a41998742)))) (q (q (q (w 0xbc0af88831342 0x286448888b0142 0x224181853302ed 0x40c005819722b6) (w 0x3c1c0e78d948017 0x57e1c391088113 0x1ed20bbc3a10b01 0x239a0cbc1cf2252)) (q (w 0x67647690c115c6 0x20bc2fd8c8d1205 0x391c43b41b781be 0x237a0e6c87510fa) (w 0x6dc46c88d714ae 0x8f4191819d039a 0x26e430288930336 0x17ec3a78da3164a))) (q (q (w 0x224406084f10d62 0xbc44185370142 0x220a050c8910c02 0x2844488131005e) (w 0x88c7ba91a4805f 0x10ac60640a18662 0xbc417c87be8183 0x395c0878b8c833b)) (q (w 0x1041ec41b78656 0x1d40948088839b 0x1d635f84e7092e 0xf040aa802d03bd) (w 0xd22016c92704de 0x2bec0908a11124e 0x22148fe88648113 0x353a0e8c4eb110e)))))) (q (q (q (q (q (w 0x8661398c19239a 0x746448802f03a1 0x8ce4378ac111a1 0x33a11bc2df1125) (w 0x10f444a40cf8bf6 0x223c3588da31126 0xbc3588da3019e 0x240a067c89103a2)) (q (w 0x17ec46385fb1582 0x40c0b184b68477 0x166c8d3856d0cae 0x2572081c4970d46) (w 0x1b945fd81031582 0x40c56088c08207 0x33c0e88891005e 0x40e447802f23fa))) (q (q (w 0x8ca0b1c43d1199 0x233a0b1c16317f6 0x58a119c9151b32 0x166c3ab823323fa) (w 0x58c5fd89ea82c7 0xbc11d81030eae 0x2194067859b1122 0xf742b88b10819f)) (q (w 0x17ec017873b1412 0x33e06781d11122 0xbc067915f14e1 0x222a067c885111e) (w 0x471c55641039f4a 0x2244067810282c7 0x8ce56989008207 0x8ca11dcad3119d)))) (q (q (q (w 0x8ea119c6a5165a 0x224c119823b95f2 0x3bac4454233911e 0x33c08182330d4a) (w 0x23b2119c891005e 0x90e4498ad323fa 0xbc1218ad310f9 0x223c11981031126)) (q (w 0x58e0b188e28487 0x2aaa123d1fd1181 0x3b844574249a3ee 0x2cb423e82470492) (w 0x17ec0b187390dce 0x2cb46cc886a82c7 0x58c43987390dce 0x47f447341638bf6))) (q (q (w 0x8cc121816310ee 0x224401781031126 0x33e44280cf03a2 0x40e0ab817f0b51) (w 0x40a0abc1311105 0x40e27c8e1f0ae2 0xce4441812b1101 0x16b20b1c13109f2)) (q (w 0x13e40b18ffb02fe 0x225422c8257124e 0x223c44880cf005e 0x22cc09385d882c7) (w 0x23f446289010256 0x13e42fd816311f6 0x58e44880cf0262 0x3c07e83c51b09))))) (q (q (q (q (w 0x231c4668103024a 0x17ec12b89270262 0x116424b84f91cf2 0x40e6cc889281fb) (w 0x223c27c8e7901fa 0x39e411b888681fb 0x3f607e888f09f2 0x3f447e81031189)) (q (w 0x13e401781631cf2 0x3f606788910262 0x224c098823b111d 0x40e27c86b11306) (w 0x163439c83dd1da5 0x17ec01780fd0206 0x2214067889109f2 0x300c24d402f9752))) (q (q (w 0xba067c5751a0e 0x389a017c8910c02 0x125c6808a0d046a 0x17ec27584bd0d4a) (w 0x100c1ff85d481fb 0xc8c49c41039f22 0x2aa4581833282c7 0x131c48e8dcb01b6)) (q (w 0x3f2a0e8c7d70fca 0xfb2119c59f2402 0x2aa48ec83011aaa 0x9cc76442358226) (w 0x4f211bc2f90226 0xf641f6805d0602 0xe940c28de11aaa 0x110c18087d08477)))) (q (q (q (w 0x37842bb8fcb07da 0x34145554243830a 0xbd480485831046 0x60c02c4247909e) (w 0x15b419e8fbe80b3 0x2b1c3784249862e 0x18ea12bc6cb1446 0xdac4eb425b8ac2)) (q (w 0x3b7a130c36f04a6 0x3bf47c642658a06 0x11b2015c17d0056 0x9c4467426b8e82) (w 0x1cc435789ec84db 0xa0e1d2826f8db2 0x233a147c02f1111 0x13f43528d830bea))) (q (q (w 0xafe44885fb118e 0x255418b856d02e5 0x1a9444489c91126 0x1bfc3648b2282e7) (w 0x15e418b856d0e8a 0x22240b988d511ba 0x5ce19c88950d4a 0x17ec0b9826d1189)) (q (w 0x335c44941739112 0xbc44881731106 0x229c44388910c0a 0x5ce447802f1112) (w 0xb0e22c81851431 0x2252057c56d015d 0x9be1d289c904de 0x5fc04e80f91c35))))))) (q (q (q (q (q (q (w 0x272405785710b56 0x25e4137810908b2 0x222c44888890672 0x2be4498173005e) (w 0x223c057802f02e9 0x3c42057c02f086a 0x44c53989af0b2a 0x5ce2bc82b304e6)) (q (w 0x2bc19c8aef1115 0x2c72137c28f1122 0x3dc442680c32322 0xe946348c470ae2) (w 0xbc441888508b2 0x30e14788910672 0x2254426873b00d5 0x2cac6d081831102))) (q (q (w 0xa3c13783390186 0x181444188851122 0x90a061c88b1122 0x378c11d810d0222) (w 0x22140c280af08b2 0xe8c061828f040e 0x224430280c3030a 0x2192061c88f1116)) (q (w 0x2192086c89102ae 0x55e06188910a0a 0x8ee305859f2365 0x1b3c13a84870d05) (w 0xdf429b831b096e 0x17247528a1f06c2 0x1a9411d82f52416 0xce40ab85770ae6)))) (q (q (q (w 0x2224445810d1122 0x30e05780c3005e 0x22fa11dc487122d 0x12da098c86d0262) (w 0x1724752837d0476 0x1a9419c8b110a6e 0x2bc4448891110a 0x55c061802f1116)) (q (w 0x30e44788910c0a 0x45a20abc74f0479 0x2c943488c311bd6 0x1a940cd874f0b8a) (w 0x230a11dc56109fa 0x8ec45f802f057e 0x91a11dc8910186 0xce4815859b22c6))) (q (q (w 0xce408983a509a6 0x2244061828f110a 0x3a72121c0af0476 0x391c5a3832d064e) (w 0x23e4123d0251872 0x17ec01788f11b06 0x15f412b426f9122 0x22542cd908d0afe)) (q (w 0x8ec17a826f0672 0x30c27e82430946 0x360c05788910d4a 0x224406186a509fa) (w 0x360c12388de84af 0x2bc121833904ae 0x224406184fd0d4a 0x2f1c432423b8476))))) (q (q (q (q (w 0x2ea406188910476 0x2b5448040c3911e 0x466c5c4423b91da 0x15dc1f68eef1d5e) (w 0x3d4c48b837f0ae6 0x116444384890a82 0x2bc0618885074a 0x81c01788891116)) (q (w 0x167c1598f10805f 0x30c44342078a86 0x223c5d4802e8187 0xc8c7ea88b4805f) (w 0x231c3a78157181e 0x22020abc5fb1406 0x224401781571732 0x220a0abc0c3051e))) (q (q (w 0x22440178157045a 0xbe5d48885021a 0x2bc017922d0185 0x3a5a017c601111e) (w 0x2be2bc8b19231a 0x17b2017c02f1121 0x15dc3c740c3844a 0x396c2d2410d8ae6)) (q (w 0x73415d41578b4e 0x1efc5ff84430ec6 0x1cc22c84750662 0x223c44a81cd84e6) (w 0xa6406a8a3b0036 0x104c0be422d84e6 0x8b2015c02b097e 0xaa116ca3b0352)))) (q (q (q (w 0xc5c015c56d092e 0x43e447f86a92396 0x23f446289011896 0xa6406983c9045a) (w 0x423a116c02f04e6 0x2a4413d80bb22b2 0x2abc6cd803b0ce2 0x15b425f837d17e2)) (q (w 0x21c43548497062e 0x6a462583e910f6 0x21dc439887d10d6 0xa6400d80d3045a) (w 0x128c01782731476 0x116454c81cc845b 0x223c0e6c0d501b6 0x91e85291668487))) (q (q (w 0x1ec40f281c31e69 0x42c3ec876105fa 0x42e0fd91ab0eba 0x674049d08f0125) (w 0x42c36582f10ce2 0x362c14d8f2503f6 0x90e121810b84e6 0x98c114821d1f4d)) (q (w 0x90c487845908ea 0x24e04987be8487 0xae354802b2395 0x363c15d83f1031d) (w 0x79c0498bff0f3e 0x1b2c1788671033a 0x43e401588ff1fe6 0x240408580d301b6)))))) (q (q (q (q (q (w 0xf2412188fd118a 0xae175802f04e6 0x28613982290141 0xae116802b10c9) (w 0x2384476801b06d1 0x9cc4978a3b0532 0x764050809083cf 0x238422c8475039a)) (q (w 0x5c139824711e6 0x23e20e6c02f0792 0x5c0f381cd0476 0x222c015802f0792) (w 0x8400b8870839b 0xac0e6887310de 0x24a015c3c9005e 0x7cc10e83251b1e))) (q (q (w 0x2ba41b08a3b06b6 0x290c61e8512839b 0x7660c2832b14c6 0x243c6c7836d0125) (w 0x73417982ed03b2 0xa620ecc18515d2 0x114c4af41e79f76 0x3dd429390c5045b)) (q (w 0x423c21b8c3d0166 0x48fc1f181e705da 0x395472c8a630cb2 0x76447e89010656) (w 0x48fc02641d984e6 0xcac01e8a630142 0x21dc439887d08b2 0x353a015c02b03b2)))) (q (q (q (w 0x11640398629210a 0x35451d801b2342 0x1e5a01ec2730532 0x15d44a3815d17fe) (w 0x1b4c158832f05b6 0xa6406a8a3b0036 0xf4447404d84e6 0x1cc54c8c2c807b)) (q (w 0x9cc8d0843d08b2 0x7662208d0680e7 0xf601e8073111d 0x3e9a039c0171111) (w 0x225211dc229148a 0x35e4487403d807a 0x363c3b491c301da 0x352c0c280db01aa))) (q (q (w 0xf6139803d06f2 0x3546a781ff0981 0x9cc51d82990036 0x9cc8d0809e81db) (w 0x18a490c8629222e 0x9cc8d087bf0d82 0x7fe314911716c2 0x1462121c1f52239)) (q (w 0x1d6447f86c91dfe 0xd3c81590fd0256 0x3b4175824303fe 0x46840b0911711de) (w 0xf447e89010c52 0xac13983c90d86 0x1aa487a403d805e 0x21ec683856d062e))))) (q (q (q (q (w 0x91e3048c4b0c1a 0x91a067c0cf1b01 0x1f0c32f886b185a 0x91e88b8459210a) (w 0xcac4fd85312079 0x1f0c3e280cf048e 0x421432f9117002e 0x1164314823b10e2)) (q (w 0x21dc439887d1392 0xbc1e4802b007a 0xf642db811c8057 0x2b342218579027e) (w 0x1e3422c829904ee 0x60c1279150807b 0x354221906f17e2 0x27ec29887fd007a))) (q (q (w 0x1f143b3898d0f8e 0x199201ec7bf0f86 0x30542e98e39049e 0x1fcc3e484591db6) (w 0xd2c48340cf8ec2 0xbc00385791176 0xa5c00d80ce800f 0x31f211dc29901aa)) (q (w 0x1994341824f1ee6 0x38e41c085d30ba2 0x1745f883d9007e 0x1b4c13a82970476) (w 0x1c4201fc459007a 0x74211dc62f0af6 0x40d400391dd0a86 0x1b4c11d803f0af2)))) (q (q (q (w 0xfb201fc459007a 0xa5c00d876d137a 0x2fc20e8c29901aa 0xa5c0e8805d0ba6) (w 0x48d42ba857b0cf6 0xfc3189215243e 0x183c2eb403f88b2 0xfc8ae82970cfe)) (q (w 0x7c5f8403f88b2 0x1f3c3fd423b80c6 0x3c1433283b3049e 0x10c86d81e90c1a) (w 0x10e317863108b2 0x4fc5f880c51841 0x93c61d8eda848f 0x1ff440087cd0fea))) (q (q (w 0x91c09c80c71eb6 0x116406780430306 0xa6c11d862f0c62 0x1742db83d88087) (w 0xb444fd8042819f 0x30b436982cd059e 0x33c01f8a99000e 0x3b6a021c63108b2)) (q (w 0x1fd44fd830922e2 0x1b2c178819d131a 0x2a64318862f0086 0x48e2021c459007e) (w 0x19ec14d89bd0ba6 0x485490f85750af6 0x116454c8007185a 0x263211dc20f246a)))))))) (q (q (q (q (q (w 0x91e3658993243e 0x2a64021820f0476 0x93a021c459007e 0x19422186650f96) (w 0x29c40f4906f0806 0x1734332423b88b2 0x2fc3e68683049e 0x60c5f883810ffa)) (q (w 0x44ec4fd823b0276 0x1c61686d3059a 0x35406f84591532 0x18c401f80430522) (w 0x442c4da40bf8c5e 0x6744c6844313f6 0x18bc05f86cb05e2 0x116401f8a990c62))) (q (q (w 0x3b6a021c04301aa 0x15ec68387f10802 0xbf490a87d90fba 0x116454c8007185a) (w 0x10c91a820f048e 0x1e22c803f1532 0xfe14d81a50ccd 0x1e0158007111d)) (q (w 0x15ec3fc83ff1db5 0xb0c6d081c523a6 0x10e0c284591582 0x2fe6ba85710421) (w 0x22540038043111d 0xea402e83d8800f 0x41742ba81d08087 0xf436982751646)))) (q (q (q (w 0x10c31490852412 0x2634723403d88b2 0x421401e820f185a 0x223c22c86292412) (w 0x48d420191d2807b 0x6143148ac11b42 0x1c44a803d111e 0x1e432888b0056)) (q (w 0xbc028800d0865 0x103a015c0071126 0x222201ece390996 0x411409e80d50466) (w 0xac6a08da114e2 0x7160178007001a 0x11d40898ec30045 0x31740c2845904e6))) (q (q (w 0x150c11b82348047 0x8c2cf8b110a76 0x7140c288891102 0xbc003800d0e0e) (w 0x3444440238056 0xc4c29641c5805e 0x109c7cf85f103a3 0xcfc5be869d050a)) (q (w 0x2234441884d039e 0x15c40e28085007a 0x8c01580071b42 0x4bc02981d08057) (w 0x1a741428287084e 0xcfc5be8857039e 0x60c441888d109a 0x34011802b030a))))) (q (q (q (w 0x8e447802f000e 0x7a2015cb59120d 0x11641d284cd05aa 0x144251888914e2) (w 0xbc0118007001a 0x23dc66b88c2807b 0x14401e81852296 0xf60178007001a)) (q (w 0xf447980111219 0xbc003800d00a2 0x1efc62891fa807b 0x14e1398c5d1d86) (w 0xfec0da813919cd 0x3a9c1ec85730786 0x222444783a508b2 0x8c003800d007a))) (q (q (w 0x1e432888b005e 0x3b0c30891950cc9 0x7242cf8fcb18ba 0x75c3ce818901ca) (w 0x8e22c82730026 0x224a01ec53b1965 0x3caa042c4e70aa6 0x318445d40e58d76)) (w 0x4f40698bbb2306 0x37042c5810907ea 0x4be2738b310992 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,1080987066072375349),(5,8228238765903423086725),(6,17114521721),(8,139102516093015),(9,4169401049958079438853),(11,7933054824775393484853),(14,37936842579973),(16,8120885333),(17,1405117107468202776768929826658930691806601240),(18,7969736621752241520786),(19,21104030036377219028752593988643815456),(20,12953264180),(21,1035945570361876582),(22,190087290032199336372671585734834399396080757278654608),(23,983093),(24,8302007727800624390277),(25,1148557008301678808),(30,4612194978517702336585),(31,53198860620794425447227412),(33,463914746983424007),(35,100609676443681),(36,14429438073),(37,123709488275657),(38,38386973711363192876605465),(39,27808467073957205939494936),(40,17114497145),(41,2555893122877587100591103934668804),(42,69521167628613414246621321),(44,436862909226819591),(45,508946894765039623),(51,552187756374417730091242274950),(53,140750441865361),(55,11601929370461608082513965800526289443831844888582),(56,3099219650765100589062),(57,7822320273705287729205),(58,68010010412651270259220617),(59,4058747614811174461495),(61,38387453479834795056046100),(63,1040432129505288244),(64,1040449725315604633),(66,8302003224200124268599),(67,139100503253044),(68,972895729965334681),(69,9408879926766491590809),(71,38387970060725903742582828),(72,37479061875050856176795668),(73,2068949397241713069117246086889476),(74,9482639881464035418294),(75,441381902688133125),(76,1107991623890296884),(78,123155503390753),(79,37479061852533957752897556),(80,4685981945464275509295),(81,1967616586453945731687391428812817),(82,5476443726140886613743508215889926),(83,572013784035090494),(84,1139540462862303411),(85,12913153249393488019533),(86,62871743399174749788635270),(87,38387195238940656766492694),(88,1724205386173613933998291294404612),(89,572008833413980207),(90,31133455745716406173507591),(92,1144031413340717080),(94,8523368657785120546965),(95,40878122108415084103726418137956098056),(96,18777576760563608337073105003390361644),(97,499956190064197679),(100,9335137992516717478033),(101,4685909891719199383577),(102,134155519828121),(103,360328104041938951),(104,628937015646912955181301923987),(107,15089828483055858384913),(108,252565157854753939993378619413),(112,1013428673682931764),(113,1148544911525994649),(114,135804115271734),(115,3099287203109908037636),(116,118209782145048),(117,74357940782199408543555636),(118,2576145825244694365387993024675865),(119,123709488177236),(120,7379269653164534194229),(121,117107988783156),(122,563012081533132853),(123,10268876852),(125,118209782014004),(126,631424683600874279243793760404),(127,7969952790684990742580),(128,100613635973172),(129,4575233934176782286926),(130,14295408692),(131,117107988668468),(133,2576118581497034027375614991998996),(134,311994743623331219472135061577),(140,16980287540),(141,136904298913916),(143,123708548505753),(145,134150687367220),(149,534855081420070523183892455477),(150,136903627079776),(151,4990029900503611354457346396127257),(152,1121506263210393624),(155,1892424),(162,563000536124104757),(163,1324114919993819142),(164,14647174209519822618628),(165,314474552710811219568875872316),(166,1139543211977138389),(168,562996687028002836),(171,6815166954715680715542520490688577),(175,382849953690755077),(176,4685936913317500477465),(177,860257356004335719),(178,866596112205286806849086701590),(179,38386936975519726260879436),(180,139103321989175),(181,9372081013107238641757),(183,42540427933790804778658277474138816661),(185,314467903397401871777993760793),(186,14363033724),(187,866589160881824022731264958535),(188,544740166574992772204734160949),(189,508967236401487889),(197,524924964479501538813863952457),(198,38084963779533401053650969),(203,1103508915252289708),(204,255042851727963566798520131605),(206,1783494176009527342),(207,1013428673683046545),(215,11611185204),(217,11074052148),(218,119688268336826805729697824),(219,314470924531215159799515914244),(226,17113464885),(229,139654687866992),(230,252561833308772518861870465049),(233,1139528365683712054),(234,8523368657783106977924),(235,65965495183955675489167816702755774468),(236,122408425271979212276310086),(237,2089303612808252278287980057387012),(238,9298244504367821455414),(243,19647332235247982129389591),(246,9408960974515474677812),(252,4686035998006323879961),(254,963870386218524806),(255,2576145825245174007755507237224473),(256,8993669139),(257,4563902509),(258,6612793470666557408186180873486361),(259,20771276762516965103651250812682969092),(260,7047507517102942773384),(261,76775866442592142153121844),(262,74357940782199408342237236),(263,69826370838587),(265,9334953287748799856712),(266,9335137992515239993397),(267,9445881489759759900832),(268,17115534611498047742306578086584590340),(271,69825900978223),(273,30239925592079),(275,139103321989303),(276,61026586763311),(278,279803466603453438483109625929),(279,46734143291411),(280,31133455804254404632264708),(284,123708548259892),(286,140752589430974),(287,1824010629938421776),(288,495452589698260999),(289,62129789444141),(292,77380587606848378739630263),(294,508942496047505425),(298,255041643134185340548449476614),(300,8892344059559652221088),(301,9408924968812025651401),(304,9335151500565344034977),(306,959377232287178888),(309,9408852904619508506784),(310,628946083992553156790731857984),(312,594280739471172763566899650624),(318,563017027187785773),(319,12282388532),(320,12550823988),(321,77078356174386844823789590),(324,77380587498676216379383833),(325,40136872239109),(326,60453006280180811705008181),(329,38387896282753508818911248),(335,436899746289295377),(336,103365100077108),(337,1098981675118133300),(338,1098981675118002228),(339,1098976176620339252),(340,463922444504342535),(341,1787976884513071108),(343,572025879065534511),(344,69825297080375),(345,51682885181459),(346,18135842856281024625795076),(347,12952436760),(352,104465886920854),(357,85233956170207278378991634),(363,38388006873149258003284014),(364,31133455808768451700531209),(366,5192923324204162901640670953783349),(367,563012082338537545),(370,628947897159993720095716720790),(371,508946894630821893),(372,314474553005990649944881946668),(381,1040432130981806132),(383,139099228020788),(384,1842001386330562566),(388,572025878663061566),(390,1040449724912951449),(391,12953559092),(392,9408979023550479499316),(394,9445746381770938777753),(397,34155475169369098644045873),(398,16980090932),(400,623988277804234894565006475317),(411,572010484829167648),(413,549493036313665555),(416,9408979012007151345824),(417,563012082338471968),(419,2535581006038756241241284419207212),(421,1040432127760121943),(422,33854018585813373099032620),(430,38388006963242141405921340),(435,20937612838337926415639070233078210578),(438,508942495712141344),(443,9076766462650870865972),(444,31133418816191216807518228),(449,563017027993190445),(454,76473782561661418050453540),(455,56627264823301),(472,3763487111394867273767),(475,69820152100728442653696025),(477,118210990366873),(479,7785350241959946649652),(483,37782031208729609245204504),(485,3468379744110390091845),(495,25994598616594405698773012),(496,139096341798996),(497,508942496181952557),(498,14646962521644095184916),(500,5608368711287790272536),(502,224306412503116),(508,33853465129440271045009424),(514,436884902144081945),(522,1148557006959288372),(523,38388006963242141405863958),(526,382849403935293448),(528,69827377635407),(531,106115624304785),(533,508963389318815791),(535,572025879065714767),(537,139102583955577),(538,15101247612),(539,4686031508153813434415),(544,572025877320769606),(545,1787969185918369801),(555,277320633504121257557170995209),(563,139104865656919),(571,2089298657723290842374773225496597),(575,7247831045),(586,15052948535398095282194),(588,1098998720098902164),(591,311998672964313377542502793241),(592,7933032307332046069895),(602,77380587521266242058461329),(604,990910679573102740),(612,9076811516241478590662),(614,508963389251969103),(615,47834259382294),(616,38388006922703148427984940),(620,314474552969038610054706028588),(643,139103321989229),(646,977347095474798616),(647,123152148201544),(648,37783101318059662709833774),(649,252558508504491642501588156455),(655,53882311630898),(656,1148557009912258713),(657,3542193743102302847003),(664,572019281593229374),(670,139100167544884),(676,1567320846489067604),(707,436900846740611104),(708,9076667379610039926836),(714,53332421566486),(715,17593863946245),(728,252558508393802167011315433476),(729,69825095983126),(730,463918595274096659),(731,39034340671495),(743,307038751856827609554493038645),(749,4990042282926429514364092131991689),(754,3800475183379724541977),(767,7969952817074343690292),(771,131956832010361),(777,572019281593294933),(796,38085295852446977213546540),(800,2292164853695851285129792976248857),(803,77380587633871627583193260),(806,2951807851951936446485),(809,1144046262788145343),(812,4686036000755102965813),(821,103364361756724),(823,1153058408301518900),(824,572024226576769071),(825,77682376033604957558128776),(841,69825901027375),(842,53332153114697),(851,633900564749369714015661662260),(853,16980549684),(854,16443416628),(877,69825901224006),(884,1085491218207924384),(887,7969952790684185272380),(890,309513120224451282288920018948),(892,46732801359877),(900,56630687965263),(901,436900845800923153),(902,38388006967750691788636218),(911,572025876515356719),(918,1135017065582338117),(943,391858252256043033),(944,216055242866692),(945,218254266122244),(947,213858904293420),(948,222652312633348),(949,3318039),(950,224851335888900),(951,56626996518919),(953,1139528917520556215),(954,3252489),(956,3350793),(957,132503365795894),(958,1724185575203496784798129922080793),(959,3318031),(961,562985691509088288),(962,3252501),(963,56631425687559),(964,8486515684436188381248),(967,311994743623299689876092977225),(968,2398355982997856133142),(969,10847180967928700190726),(970,3219739),(972,3318043),(973,3350811),(976,3318049),(977,17114603713),(983,79169199546393),(985,3252519),(988,3350823),(989,216057927548972),(990,14646976032994075500562),(991,217707194990636),(992,572024230469156911),(993,222105241501740),(994,224854020571180),(1001,213861052039244),(1002,216060075294796),(1005,145691330953243),(1008,56631090585668),(1011,20937876489857849469331680205572841497),(1013,572024229798363183),(1018,3252551),(1019,3285319),(1020,3318087),(1022,222657145061452),(1023,27204004159657838140555282),(1024,217709342736460),(1025,16979533911),(1027,37783101209966673240899628),(1030,141303418986622),(1031,3318097),(1033,3318109),(1034,3318111),(1035,21104030014089462360109902238228889646),(1038,4575224926977527496780),(1039,1040437629076996246),(1044,59380540809289),(1050,27203930345656096844718084),(1052,140202833862860),(1053,9335137992516717682876),(1055,77380329352431345463648308),(1056,18135842856281024290144260),(1059,1139534414206214216),(1060,9445746396616225120401),(1063,463918594066161671),(1065,91268592312357),(1068,563001084269068308),(1073,314474552415622775944287592494),(1075,16118796218247631296296920847959080966),(1087,563012081533132852),(1100,31133049948873632765902864),(1101,14610384306913283522592),(1102,84122639433780),(1104,9445872500154771898583),(1107,8322211925),(1108,8117535783463566106676),(1163,463922444504809545),(1164,463924093772251215),(1165,2576175524018721153735848651767828),(1166,69827377741886),(1167,51682885672982),(1169,563003285440143392),(1170,15089796980401340850194),(1171,10268852361),(1173,69825297276990),(1174,15053106167432971141196),(1175,382838957366747161),(1176,436899747228942415),(1178,14905541237433698803765),(1179,391843406298685460),(1180,572024230469492798),(1181,572019281995808830),(1184,572017630178107414),(1187,34088551882774),(1189,1139534415010627648),(1190,1157557610485874752),(1193,135802303709236),(1199,3542202753600629358668),(1200,959367336212602932),(1202,1148557007965921332),(1203,309516143055693806558230233092),(1206,123709488275508),(1207,292764215503224854),(1209,136901412061238),(1210,100063611781174),(1212,2039880),(1214,8006751703236677795904),(1215,38387564029689349152120854),(1216,69827377872990),(1218,4685981958111478079510),(1220,572025328839942191),(1221,4685981958111276572727),(1222,2361467000100808409132),(1225,69827377872958),(1226,314474553042879639991171342361),(1227,572024229194113079),(1228,572025878461554743),(1229,9408979022453115945148),(1230,10805780544),(1231,972861642218995776),(1233,30240126828564),(1234,1013427027905683604),(1235,8322490455),(1236,572019282331172911),(1237,1139543211977023641),(1238,139102583201888),(1239,238718269719232517),(1240,38387859344250806676676633),(1241,963886881375723584),(1242,3320765255823988736044),(1246,62129789739085),(1247,134153036259380),(1248,117110606028852),(1250,3800412114292169711623),(1252,4685981958111478079561),(1253,1144053407936053374),(1254,990910129816936500),(1255,563012080727760913),(1257,40135731347461),(1260,572019281996005438),(1261,1139529467276443796),(1262,14832804046),(1264,968374537145335961),(1265,31132976130371038675517444),(1271,140200551833772),(1273,65289853135177455558385717),(1274,10805780576),(1275,963886880704634934),(1276,963853893275656326),(1277,69825498669118),(1281,136896043286552),(1289,968374536339898420),(1290,846727313185382452),(1291,100615582834820),(1293,1139533859148005463),(1294,562985691240636452),(1297,69827377725500),(1298,571992890495352870),(1300,10268876934),(1303,33854018585810625662386222),(1306,2535568621801959056138523656634372),(1308,9002970490149544894533),(1309,32989040255012),(1310,68727060529188),(1311,1121496923536261172),(1312,572010484829143110),(1313,571992890495336480),(1314,56628540219439),(1315,34088551882790),(1317,16980353230),(1319,9003002018649834332294),(1320,59379802611780),(1321,1974374),(1322,10000318516),(1324,1139534415145738326),(1326,1013427027100229785),(1327,633898146602546530435076145214),(1328,69827377856604),(1329,571992890495377446),(1330,140202699579596),(1331,16712114228),(1332,900825484295184448),(1333,4685909894469454929945),(1334,9445602264932790042685),(1335,1080963974516547638),(1336,508960090381426720),(1337,4685909891719534927897),(1338,563017031214440493),(1339,4686036000755103006775),(1345,100615582834825),(1347,255033179325151843953257103364),(1350,65289927034751441219412030),(1354,900819986737045558),(1355,68727664648261),(1357,1098981675453677620),(1359,7969817682696907849860),(1360,382836208453320729),(1361,62129655373872),(1362,8302034751048126169248),(1363,67623992074260),(1364,32989040254996),(1365,562985691240636436),(1366,50583239729172),(1368,7969952807179208827016),(1370,8255275076),(1372,12685000756),(1373,9371900862525006905404),(1376,4169401060404647960601),(1380,31132496433950434403753990),(1383,58337681351875366213795860),(1384,4169387546856986427396),(1385,69827377897564),(1387,9408979025202901385388),(1388,7969952787935406202940),(1390,7969952807178738925700),(1391,30240126844950),(1394,47832446869511),(1395,391851654179504153),(1396,247727118711201797),(1398,563000534983155732),(1399,4686036006804967399511),(1400,8523364136589280223366),(1403,75263491529851949573767220),(1407,563017031214342189),(1409,68723436593172),(1410,84122438541446),(1411,68726053838893),(1412,9187478466036428349572),(1413,51682885427219),(1417,4685936918815997894663),(1419,4686035998007196393489),(1421,495452589698629654),(1423,633902378470275642222282490038),(1424,508946894765105169),(1430,1121530462735098049),(1431,8523409190731657134287),(1434,968374535333134468),(1437,7382818854),(1438,1153045212618424494),(1441,38387490413869084560539692),(1442,463922444504735782),(1443,69826572509222),(1446,68727060881476),(1447,463924641380319239),(1451,9445818456958974992544),(1454,68727664943164),(1457,105011884302430),(1458,68727060594724),(1459,136901412388918),(1464,572024230469533743),(1467,56630687752199),(1468,463922444504735766),(1469,609131789255612997773428842548),(1471,9076811516241478590614),(1472,103363288014900),(1475,8855401035659521876039),(1476,463918595878494230),(1477,15053106176229332672544),(1478,2292073236158125441925010654543876),(1480,968391031027605556),(1481,633902378359595161836838142124),(1483,15089995133836673368108),(1484,3800421139085892444185),(1486,38085295888482371839295534),(1490,34156213048132648741224464),(1491,117659959222405),(1493,38387564164811084083363872),(1494,4685981958108189401125),(1498,6912786470),(1499,56630687899686),(1500,98531513046213137300832328),(1501,1139534415213011092),(1506,6752080344761731047497),(1509,1121499673590530100),(1511,68726725288027),(1513,1098981673440272436),(1517,9408924968811891458255),(1520,117108257235078),(1521,123709353918617),(1522,9076766458802043297844),(1524,1098981675117879348),(1525,4612122914325856264217),(1526,563009333223661589),(1529,846727313185341492),(1533,140754200223957),(1535,1787959290313760772),(1537,1837530776884428881),(1539,4685972948162437439538),(1540,155037179535383),(1541,1824004580007124998),(1544,4685972947612547407904),(1545,2576145825246096493595024995975200),(1546,3173083187703512612868),(1547,47832917008403),(1548,34088551653395),(1550,572010485097603104),(1553,106115690905654),(1559,4575067281746565644332),(1566,69822679752751),(1571,12953329680),(1573,69827377897532),(1574,2361457992901419450412),(1578,13423386765),(1579,66498779337645890406187060),(1580,9335043411426850447508),(1581,990910129817329716),(1582,68725651234869),(1584,118209782145156),(1590,33853243727977340482420752),(1592,69825297129531),(1593,68726724984883),(1596,10805780496),(1600,15905357860),(1602,563000535318634528),(1603,8389304397),(1604,68725651284027),(1605,8389271629),(1607,7248601124),(1609,463924644064911433),(1610,463924644199129120),(1613,7248601156),(1615,222852783929048800919285923860),(1617,6241755172),(1618,240188478282967626896837632025),(1620,68724644716552),(1621,138001326964788),(1622,134698496589876),(1623,6912401415),(1626,572024229395554336),(1627,572025876515348512),(1628,4612176961919565316133),(1629,68726725050428),(1631,216060074876946),(1632,436889300592959505),(1636,105011884277854),(1638,117108257234996),(1639,5704917069),(1640,572024229395554366),(1643,140204712829121),(1649,4648863265240792809516),(1650,7969961829224622252167),(1651,67625804152854),(1655,50583642480708),(1656,1842018978516606982),(1659,117110941868084),(1660,959370086669557812),(1661,34088820334614),(1664,73752444949314404957192324),(1666,1769943792292634630),(1667,1824027674583752780),(1668,1783495277937418316),(1670,3210111805282712813593),(1671,68727060693040),(1673,563003286044188704),(1674,563003284902903825),(1678,56629211291680),(1682,117110941712436),(1686,1148557009912176828),(1689,8523395679932774531204),(1692,117109935161396),(1693,252565763055637102942576877574),(1696,563003284903239712),(1697,68726054035529),(1701,463906499438460975),(1702,2555823798538430366061444473651232),(1703,2089231806845254059076751080964100),(1704,56631426162767),(1706,436896997912944662),(1708,292766964148076561),(1709,1107989974220161199),(1711,563009331411722260),(1713,563017030878896181),(1717,59380540514349),(1721,572019282331312175),(1723,25389656068923175989297158),(1724,4685909879624235933721),(1728,572025879736934494),(1731,98834371735454046510235724),(1733,328793011045695495),(1734,59927746158624),(1735,328793011515498503),(1737,46734143701000),(1739,563012080392216629),(1741,9335151500565008048196),(1744,508960090515644448),(1746,7969961822626344386713),(1748,123314012683421475182051360),(1750,508963389319012425),(1752,38083524775852071021019158),(1753,972865490711117959),(1755,192965498683396),(1757,55313042283370591749333065),(1758,463922444504834121),(1760,9076770979996407218326),(1761,1139547609352544449),(1762,572019281391935567),(1764,1842020078028251140),(1768,1153027620096917649),(1773,508946894630887441),(1776,563003285842878496),(1779,29017724939481407440912404),(1782,9187469459386929922181),(1784,9002898420460879396916),(1785,436884899660742676),(1786,9076811514592278274198),(1788,9335178538107838930996),(1793,77380587521267341636927549),(1797,8523368657784918950023),(1803,35737685082157),(1806,9076770979996205965462),(1822,4686035998007800373303),(1823,29140346839060),(1824,139102651064473),(1827,572025879736934462),(1829,1842040971433844782),(1831,571992890830938160),(1834,571992890495352854),(1835,571992890495377430),(1847,67294743462145358904603691075447914528),(1849,69826572509229),(1852,140204713124056),(1854,463924642386616327),(1856,1139534415213011140),(1862,139653010940109),(1864,37782363340203724858834988),(1866,140203907358873),(1867,423386197419933718),(1868,2089249138005804045390101610545156),(1869,1040435979809603750),(1870,2619698896935045136423),(1872,38386715538020300621275180),(1873,10847149439983603335174),(1874,68727060840516),(1881,123709689569481),(1882,423386197889835033),(1885,563017029805056045),(1886,117111478550681),(1889,563000534513369133),(1893,436884902009765913),(1895,463918596079820822),(1897,1148554810553540761),(1901,98531217821736868141146180),(1902,6752080350259691896919),(1904,4612068864532251320345),(1908,1071983720075411639),(1909,1148554810553540823),(1910,572025879535558743),(1912,100061396803607),(1921,7969898751338826875028),(1923,118209782268051),(1925,8523395679932775022742),(1927,972865490711117957),(1928,31133160660864922755940356),(1930,8117540287063126081677),(1931,66498890031621131545608340),(1933,9371954918369953095812),(1934,1837521980522930254),(1935,14295408774),(1936,139101174472756),(1937,255033179546553311831286497284),(1938,29140413743109),(1942,47833453633555),(1943,463918595274121235),(1944,314474552378742799696000426038),(1946,33539064520742),(1947,35738289020960),(1949,495452590436966473),(1950,60480052453449),(1952,69827377774637),(1959,1324087980348203017),(1960,1121518367771648213),(1962,37480242588286357860892692),(1963,4649011904371877331020),(1966,47832447107091),(1967,563017029335531597),(1968,8302034751048126169233),(1969,74355948493304299130642505),(1970,7969961801733610037300),(1976,139652338819167),(1978,62127776063527),(1979,77077913344508664361976012),(1980,67103352950413652806238343),(1983,572017629976780822),(1985,382851053470777349),(1986,38386900045993434027507756),(1988,309514329740787404001386004512),(1989,1819489987813892140),(1991,3763342978061292322820),(1993,436896997912944672),(1997,2656412220204165152772),(1998,463922444773285961),(2000,2140065532221906542598),(2003,508967237542551600),(2004,38387195238944507204976679),(2008,11953868503918762827785),(2009,10847149437785721061430),(2010,60480052158502),(2012,309514329667076999896604573728),(2014,3542193746401240399948),(2017,572024230469533775),(2018,132506252427473),(2021,1783478785128718412),(2022,572025878663061551),(2025,990909029500002437),(2026,391847256133115929),(2027,7933005263191407771796),(2030,16711024712),(2032,9335047914476721348704),(2035,4685972942113311342617),(2038,423386197419933721),(2039,391843405828792327),(2041,572025875844210733),(2045,7969961814378463568008),(2046,572008833883758630),(2047,391851654649405465),(2048,1139534415213011077),(2050,77380587606836832525320352),(2055,6577168429),(2056,968378385771577497),(2058,240188478282967622498522669102),(2059,4685936917166730846270),(2060,15089819488501457166344),(2061,436884902143983641),(2062,436895898267099168),(2065,69827377856572),(2069,4686036006804967137335),(2071,314474553005990655443782287404),(2072,495452590168531017),(2073,572010485164728400),(2075,382843355748802585),(2076,140754468642868),(2077,972894628239057046),(2085,2089231806845364757556692634509333),(2088,563003285440110644),(2089,27204004159657834113449988),(2092,27203708975707365537128454),(2093,68723436593188),(2094,572024229798355023),(2097,562985691106353184),(2098,68725584339017),(2099,572013783632502857),(2104,441406094964236320),(2105,69826370871355),(2107,68726725271643),(2108,1765467683476127750),(2110,68726724976693),(2111,572025879736991852),(2112,563012082741190729),(2114,62129789599789),(2115,4612122903329531928601),(2116,33539064520726),(2119,3763397025106856566790),(2120,4575301489820795904048),(2122,16980295892),(2123,52232104517700),(2125,123315045795677840750624845),(2126,1819524072808636460),(2129,572019281995743291),(2132,2576138397605417973879515526840364),(2133,67627347927078),(2134,69827377619015),(2135,240189082819664412155060797484),(2137,56629546967087),(2139,56631426015279),(2140,7969952810476938174577),(2142,118210990178457),(2143,972894630453649558),(2144,116556286443604),(2146,62128782958640),(2151,123616465476733266517180420),(2152,52232909922372),(2154,222854899623069649558040739865),(2155,572025877991931983),(2157,328780366661976081),(2158,1646694),(2159,1567320846489067599),(2163,68727664549933),(2168,19647295310230786880356356),(2169,38386715538020300755558444),(2170,626471413061253009550160543838),(2172,12953329760),(2174,572024230267854903),(2175,972894627769270405),(2176,563017030140936269),(2178,3173222820734921252885),(2179,6752310062980900307046),(2184,4612194985664661921840),(2185,35737685041172),(2186,132506252222647),(2187,69826370822199),(2188,16979746868),(2189,328798508603834385),(2191,68726725025851),(2194,441397847553171511),(2196,106115691372716),(2197,9076667379610442629270),(2204,572019281391788079),(2206,2398346974700029247494),(2209,495452590437032015),(2213,117106310848599),(2214,2089231806845254059076751081005060),(2218,14905478154053365456928),(2220,571990141984759834),(2222,62127776047141),(2225,62129319895119),(2230,563003834994483255),(2231,232759024621528839717696741380),(2235,314470925601283958557255327788),(2236,292763115857379348),(2237,666601471911624756),(2238,14905261974673242095622),(2240,109957337489490),(2242,8523368657784918974599),(2243,292764215905984532),(2244,917576),(2252,423386197420032007),(2255,10847149437785721086006),(2256,572013781216280623),(2260,1139542655241158743),(2265,563009333223759925),(2267,1646704),(2268,1144031967324389497),(2270,14228070487),(2272,490925348289355796),(2273,1819489987679658030),(2274,572025875709927444),(2277,1139533865389334624),(2278,382841706414252057),(2282,122602056712224),(2283,1121517267924459716),(2285,5963711797206095146526712491319300),(2289,14362312789),(2290,35738087759892),(2292,38387933104204405648506956),(2293,1139528367697559616),(2295,1134976932669825109),(2298,2576118579078961000193125115068422),(2299,116551789518869),(2300,14610393316862055637047),(2307,2039920),(2308,572019281995890735),(2310,328791911534084101),(2311,314474552378742799696000426028),(2315,140204444491989),(2319,572024230469304367),(2320,572025879736574005),(2321,8523364153085175996551),(2323,38388006891177951707627582),(2327,69827377897575),(2329,270246217769164845),(2335,34088551882759),(2336,563017579560869933),(2337,27808430162463454560198676),(2338,4685909891720541642807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c1c0ea803103bd 0x218459781cf04ce 0xdf474089071176 0x2c841ec83d300ae) (w 0x214072812f073a 0x19a018c49709ce 0x1ac78b8f6106ca 0xf040e781a30ac2)) (q (w 0x2eec48388bb10c2 0x4bc273813d01a6 0x12d4428405781ca 0x19e273874b044e) (w 0x2b4783808d03a9 0xf040e781a300ea 0x19c48388bb10c2 0x4246fa8e1d07ea))) (q (q (w 0x214072812f00ae 0xf24018844708ba 0x2252018c49709ce 0x15e4418ae9036e) (w 0x223460a83c10401 0x50c09e805d00c6 0x224c5dd900101a6 0xc402b80e5025e)) (q (w 0x15e04288828063 0x3a04033837d1bb5 0x15e44180571126 0xf6c1a98139128d) (w 0x3a04069837d1552 0x19e00388931776 0xe746e08c611101 0x3a04800837d07a6)))) (q (q (q (w 0x139c03380e51126 0x31c48474067800e 0x362c51291872272 0x16f406988950ae2) (w 0x9cc449855f1776 0x2f4440406b89ce 0x1ac44688931776 0x139c02b8067088e)) (q (w 0x1c018817f000e 0x37c085892e8063 0x5a44a588cf00af 0x245402b88ea80cf) (w 0x89c440405780ce 0x112c22980b080cf 0x19e033800680d7 0x21843408267007d))) (q (q (w 0x37c39690db095e 0x241c45d88eb039e 0xf2402b888300ce 0x23b201fc031000e) (w 0x2e3417682f30efa 0x363c57481cd036e 0x33c1178c1480cf 0x1aa03ac0df02be)) (q (w 0x50c03a805d00c6 0x19c44380df027a 0x1a01fc031007e 0x141c146405780ae) (w 0x224c1e4894b044e 0x15e00380571106 0xd4c1ab90911255 0x37c81b84af0966))))) (q (q (q (q (w 0x221c2cd8385112a 0x1c018803f00ae 0x296446140319112 0x19c49108092807f) (w 0x1b2c57f8d8f15d2 0x21342ae800a80af 0x382c05b83f5001e 0x42460a8b7f1bea)) (q (w 0x50c09e805d00c6 0x139c24b8b2f21b6 0x111c2b88aa48017 0x1b2c318921f1302) (w 0x408c0cb8a6e80cf 0x3c5c25d82eb0626 0x223400580d30ac2 0x139c1e4805701ca))) (q (q (w 0x22542cd90f9092e 0x1584424884c8017 0x1d5417a824d09ce 0xbc361800b1106) (w 0xb9c0c7400b8dca 0x1f0c04987a1003a 0x19c47f98b031b16 0x16c11f40578d96)) (q (w 0xae47c789350082 0x36c06a813515be 0x9cc365867100ae 0x1322020c59b112a) (w 0x63c2b88b21073a 0x1f0c4c687a1123a 0x2bfc03392210b36 0x104072817f0d96)))) (q (q (q (w 0x10644a84e70016 0x288c29b88490f5d 0xd3c17a8755112a 0x1b9401786c30082) (w 0x358a005c00b09ce 0x2222020c6cb0c16 0x3d4443400b8016 0x2e01880070016)) (q (w 0x1efc3d983e50f25 0x50c1ef805d041e 0x2eec44940318c52 0x16e018805781a6) (w 0x16c121805707bd 0x47a44ec40578c52 0x262421b844b08a6 0x90c018405ba412))) (q (q (w 0x15c44380df07be 0xc6314859b00b6 0x50c02e80631081 0x38fc5d6829c80af) (w 0x1c018888880cf 0x252c47540318016 0x9d44c6871280d7 0x7fc04782990cf6)) (q (w 0x1b440bb40758c52 0x18a419590fd1276 0x17a474e85ea810b 0xa641a98938811b) (w 0x214046867f0cee 0x41cc03d87c3102a 0x166c02d862900ea 0x1d65dd888680b7)))))) (q (q (q (q (q (w 0x16c06980df1126 0x2c00388891ce6 0x9d404640318062 0x16e04782990cfe) (w 0x19a01fc03f11ed 0x89c45e40678486 0xc444a408582d2 0x24e91788948063)) (q (w 0x2b617c8aa715fd 0x2e00580930061 0x2a018c62900cd 0x4448a400b838a) (w 0x2252033c4c32372 0x2c1e4802f01e2 0xe7c22583d88127 0x2c60108ca91f7a))) (q (q (w 0x151c05884431035 0x2d741c091b30d9a 0xbc0108d970c16 0x452c02840b185ea) (w 0x2de017800b0126 0x2f604987a3000d 0x220a067cc730531 0x2dc05e860b1abe)) (q (w 0x1e8c0588882817b 0x1c2cd80bd01aa 0x223c05b800b0126 0x26d48598992800f) (w 0x419c22091c51686 0x2e58183a5085e 0x1a0462e8ec309a1 0xfb406d90cf1f7a)))) (q (q (q (w 0x10bc83384410016 0x2192049cf2f074a 0x1b441164007800e 0x10dc05080b3218a) (w 0x14a465f40b1987a 0x31c43d88aa90176 0x423c0e182ed22b2 0xcac1f1923f0162)) (q (w 0x20b2058c273144a 0x257c2c08453124a 0x2fa059d09721a2 0x1a05bc18308b6) (w 0x5c47040bb94a6 0x50a05ec02f11c6 0x224a05fc0650306 0x12401740e5842a))) (q (q (w 0x22f2085c88901eb 0x221a097c8b1001a 0x23da0bbc7470512 0x32e20c7c915001a) (w 0x185c81141978ffe 0x43e45ab41a385f2 0x44f42db83d6836f 0x1efc13b85d30886)) (q (w 0x1c7c8e28299053a 0x71617a86cb1ac6 0x230a0e4c0491111 0x2da0e6c8cf001a) (w 0xf948fc406580ca 0x147c2d340b7813e 0xc043b183ed1a12 0x325483880b701aa))))) (q (q (q (q (w 0x17245a791a115d2 0x414c89240b784e6 0x274c0e8cc1913f6 0x9cc04f80910532) (w 0x6a48078a3a83ab 0x4d44a3832f1a9e 0x2d3c0ea80db01aa 0x9cc8d085c9016e)) (q (w 0x222444580170946 0x2de05d802f0792 0x22043a486a90491 0x1c1e480731126) (w 0x222c05b8883005e 0x53416e806a80e7 0x1c4a683c9044e 0x222400380e503ba))) (q (q (w 0x1ce085888300e6 0x412a05bc2f10099 0x124c26840e584e6 0x3c8c2e48d430d06) (w 0x9cc7f986cb241a 0x7547928bfe83ab 0x46843df80e503ab 0x2de05b8ff304e6)) (q (w 0x468458181d50f7d 0x148a0eacff304e6 0x445c8ac84030c66 0x394178907d18ba) (w 0x3fcc05b81d501be 0x298205bc2732342 0x24748178d070c2a 0x2c0c3e1898d1326)))) (q (q (q (w 0xc8c56741e9a38a 0x18d43f589930cfe 0x9a43658c4703d2 0x2ec05f8007016e) (w 0xea40ec40bf80e6 0x1f0c4c68769123a 0x350454b864c83b3 0x15d40cc41e988a2)) (q (w 0x18d44c989812166 0x65a0ffc6cb03d2 0x416c83e8c5d0a76 0x68c0ec419784ea) (w 0x37c82e81ff032e 0x1b2c0f480d501b6 0x2ec03980b7017e 0x14a491340b79116))) (q (q (w 0xcbc8ac82b10806 0x353c178907d18ba 0x3fcc0ea80db01aa 0x2fe2cd82732342) (w 0x41dc3048fc514bd 0x205431985810a36 0x26343e18993123a 0x29b20cbc59b0d96)) (q (w 0x42dc33f829921f2 0x65c31a89930646 0x471458187510b36 0x22ba0cbc0bf04d2) (w 0x65c06f81b7222a 0x166c4448751017e 0x1cc05d8007016e 0x1ea039c10b1106))))))) (q (q (q (q (q (q (w 0xe842f384650156 0x110c00e83db07ae 0x353c407881507ca 0xbb48e183790f7e) (w 0x2aa45318c1903f6 0x9cc8d0832b1346 0x301c80d407ba236 0x1f2412885c91676)) (q (w 0x406a055c7bb1f42 0x2aa05bc21f065a 0x30541768277018a 0x4f403d911b00ae) (w 0x50c031805d22f2 0x47202bc0b7030a 0x18e221813f195e 0x224c445883b110d))) (q (q (w 0xbac0a389e30157 0x18c0018005056a 0x1f0c3df876b0f66 0x2aa001c0bb000e) (w 0x1b441758c931eaa 0x1c4c1ac86770cf2 0x18d410f89890e2e 0x2ec003865500ae)) (q (w 0x15c03d800300e6 0x1cc8f280070caa 0x224a001c8890176 0x5dc4494005829a) (w 0x1444384ad0a6e 0xa6434080071116 0x15c00182f31112 0x1c32a80bb00e6)))) (q (q (q (w 0x35e46c790f08007 0x2dc0c280d501b6 0x15e1938a86800b 0x35406d8ecb080a) (w 0x1dbc3b44063830a 0x36c03191c300f7 0x18e05b818501aa 0x3a8c2f583cf1821)) (q (w 0x17468287b10382 0x2ac11881408157 0x3b2c0f982970cfe 0x1403182f31e6e) (w 0x2dc0c280d501b6 0x48fc87881e6800b 0x9cc8d0832b1caa 0xd82031c0d501b6))) (q (q (w 0x57202bc35b00ae 0x31c436982db0a52 0x1f243ca87bb04ea 0x1192055c35904a2) (w 0x10c1eb83810db6 0x10e40787690752 0x42741ac821f0155 0x15c0c0813b0086)) (q (w 0x1f0a05fc0d501b6 0x26241af407b80f6 0x1602062c07b043e 0x42ac64981bd1b6e) (w 0x1c5c38986770da2 0xd4c02191c30c6a 0xbb406281810276 0x1406a80db017e))))) (q (q (q (q (w 0x31617680c4817f 0x1c3c203852b0331 0x56c2f583cd079e 0x5042a48f4f1d46) (w 0x305441087b10f2e 0x37c1808d050ec6 0x2d208ec0d501b6 0x19fc340811d0752)) (q (w 0x7cc0fb82970cf6 0x18c79b83611b1a 0x2d617981e103c6 0x1c04e814d110d) (w 0x2fc05a88891126 0x1cc001800501be 0xe00386550176 0x1ea002cb030389))) (q (q (w 0x427203dc2af196e 0x60409d80ab0086 0x36c17a82af00f6 0x10e0fc800501aa) (w 0xc8444384e71e29 0x34c1a783c9013a 0x7c4831888902fe 0x14dc77086e50086)) (q (w 0xc00282f51446 0x1c32a80bb00e6 0x9cc6a5914c8007 0xe001810a800b) (w 0x405c34082210121 0x2c2bc8a41168a 0x286c47f4043874a 0x440ee88cc80e7)))) (q (q (q (w 0x10c039c07300d6 0xbc0b080210016 0x2de431988668087 0x3cbc2bc8b132062) (w 0x1cc017407ba0ce 0x84021807b0126 0x22ea021c02f02c2 0xf84449407383a6)) (q (w 0xbc010800b013b 0x15e06280568017 0xbcc6c68d6b06c1 0x24c06d8f2f00ae) (w 0x15e017802100f6 0xf5c1ec857f07f1 0x60409a813b16f2 0x10c005807b00ae))) (q (q (w 0x2e1d2865520ce 0x2aa490681fb1e45 0x2c0c79781131346 0xbe48e080ce8087) (w 0x274021849e80af 0x2c01780210caa 0x123c64983668087 0x1d7c5bc8b1b2166)) (q (w 0xe940898fd50bca 0x30c1b3407b9e5e 0x2c6c33e848f0852 0x3cbc1d28b791712) (w 0x44468290788127 0x2c021807b0126 0x1c00183a50caa 0x268a001c8650176)))))) (q (q (q (q (q (w 0x4412003caa903f6 0x48cc727400b8656 0x2c038404385e6 0x395c5558a3b247e) (w 0x44aa005c2f50656 0x1ee35f8129050e 0x110421782e909b1 0x245a049d067074a)) (q (w 0x19e437a8f3b0852 0x3b0c13e81a70cee 0x2ddc0038a3b022a 0x35da04ec2f904e6) (w 0x6c74c81db182e 0x9cc5bb8aab143a 0x2ae17a802f0042 0xbd401780210295))) (q (q (w 0x274673827c816b 0x291a04ec3a504e6 0x300c33240bb8b62 0x22340018136817f) (w 0x4f401b81428187 0x31601f88ee806f 0x5ea067c06b11c5 0xbf414c411588be)) (q (w 0x27ec3fe867b0fba 0x4760f285310f82 0x19fc38885a1012d 0x1a204bcf250cf6) (w 0x16843ba8143006e 0x2e5c60141299a12 0x1c4433d86d10532 0x87433180970252)))) (q (q (q (w 0x4544de81e5023a 0x15b462c40978c62 0x23e446f88ed022b 0x3404289008253) (w 0x298a042c18f018a 0x223a09bc32b0a26 0x12c445413b94a6 0x3b4121808e828f)) (q (w 0x9cc8d08629222e 0x27c04881d081db 0x132048c2731552 0x6ac04880e5052a) (w 0x17245a78ac90352 0x72425182732342 0x25c02d404d805e 0x18a44ed80d30062))) (q (q (w 0x13444284e9092e 0xc8c480030186 0x33942b68a4e8123 0x1aa40268091025e) (w 0x30c442849709d2 0x46da026c02f0006 0x30c001888501da 0x16a048c02f0392)) (q (w 0xeba02dc6290062 0x4746c390b30b6e 0x16c9048455089a 0x30c00191f70062) (w 0x24402680032312 0x200c444802f0392 0xbb40024031805e 0xcac72b804306b6))))) (q (q (q (q (w 0x34c06f8128800b 0x614574800506f2 0x16017800d0986 0x1ecc2e48c950409) (w 0x45e43e187bf0ff2 0x2212026c18523ca 0x2dc02680d3022a 0xc400180050986)) (q (w 0x47dc02640918186 0x1404884c3016e 0x24600180c30062 0x23b406f8d1d0099) (w 0x24446f812f0ee6 0xc261800d000a 0xc40c2802f0186 0xc6219802e800b))) (q (q (w 0x13646988a711a1 0x1600280312129 0x352c17982ed01c9 0xc94072403184e6) (w 0xd841ad8a3b03e6 0x352c0c283790062 0x1444e5403184e6 0x22fc42388d48123)) (q (w 0x46da04fc147012f 0x1c8d0808f0c52 0x37c04b8273125e 0x379a003c09f019e) (w 0x1c5c33b8d5107fa 0x262421b92091352 0x4624314805b043e 0x27145da405b8986)))) (q (q (q (w 0x16a047c0df0b6e 0x27c06780df000e 0x84008806a800f 0x1c02dd1cb018a) (w 0x2140e64007805e 0xbc02d84c3000e 0x1c5c33b9142800f 0x1ae19590fd2152)) (q (w 0x48fc8e18f250ed1 0x18c55491a11832 0x18e00382730656 0x2347518633075d) (w 0x1eec3d887c30ff2 0x4fc01c8bb4810b 0x444c0428caf0b6e 0x172400384c323ca))) (q (q (w 0x222c06980748073 0x30c00280630072 0x1fd441240398006 0x17a42118bb90b02) (w 0x1c4c38b86770da2 0x24aa031c635065a 0x2054257848b0b02 0x1ac3e1801f0c66)) (q (w 0xcac0218aa10432 0x1d68e680df00c6 0x172404791130109 0xe406f91cd00ea) (w 0x1400384c300c6 0xba003c0c30006 0x1e0028007135a 0x23b201cc21311a5)))))))) (q (q (q (q (q (q (q (w 0x3446f89010096 0x20e40b689a48097 0x1cd41a08eb30b76 0x13ec47c899b0066) (w 0xe400886a91fc2 0xbc02580912396 0xbc45381c88067 0xc00280070066)) (q (w 0x2c0c48d40059126 0xce02888ec800f 0x12e442922f236d 0x72400180050186) (w 0x14ec5114063805e 0xc043b183ed033a 0x44040b9800701b6 0x15e40fc82b3123a))) (q (q (w 0x1b2c589905d1f9a 0x150c82c8936800f 0x1f9c02985770b3e 0x6fc13989af0b2a) (w 0x1c0898adf0376 0x169c10d911080a7 0x3a8c31684cb0bd6 0xa6c17c867f0f8a)) (q (w 0x1ee46e48015053a 0x2e2c09e8143006e 0x150c49640379606 0x14ac159815a80eb) (w 0x2162b9848f0d9a 0x1d40428511017d 0x1d9c3cc87c7049e 0xa62046c7c50f86)))) (q (q (q (w 0x168c1a38f751f6a 0x2132047c62d1606 0x60c4418c23084e 0x23c57682eb000e) (w 0x13345818183011a 0x30c0318053006e 0xde00280ad000a 0x5041d6867d1cf9)) (q (w 0x2e2c6e48301219e 0x134a047c0d501b6 0x2462ca859f040e 0x2c6c180909b1e21) (w 0x165406a80db0482 0x1bda04bc08f026a 0x18b4046851105f2 0x16540488c5d012e))) (q (q (w 0x36c0478183026a 0x18c2668005006e 0x1c242d540378186 0x19fc751408d8aee) (w 0x542d5829b0996 0x35c6e4880908c6 0x14ec03a87d30f72 0x4f408881430a86)) (q (w 0x132c31c4015811a 0x1c04680150b4e 0x56029813d1606 0x1d43b681ab10b1) (w 0x17a431b87ba811f 0x24647d9867d0f62 0xaa4159808f0756 0x5458180530b3e))))) (q (q (q (q (w 0x6ac1c7405380ae 0x9dc3ed80c6811f 0x4fc0478f9b00d2 0xeb42b984cb098a) (w 0x2143ca880a811f 0x16946458c6d08c6 0x2c0c0038639011e 0x3544498408580ae)) (q (w 0x14c2e48085011f 0x5602b80150306 0x36c1808dc900b1 0x14c03a8da880a7) (w 0x39f40a040539a2a 0xc048678dc90cfa 0x150c29d80751e22 0x15e04680d501b6))) (q (q (w 0x16b42b98c8b18d9 0x23402980570b4e 0x18547884053802a 0x35406d863917da) (w 0x490475d405998ba 0x17240478058810b 0x4d42ca8091010a 0x1c00a80db00a6)) (q (w 0x18c0018005006e 0x61402b40158186 0x8746718b0318ba 0x421c76590630062) (w 0x1c00a82f5030a 0x1e00280c300c6 0x222200ace91110d 0x3c4017403181de)))) (q (q (q (w 0x1e8c46f4037a1ba 0x9ac44a4053917e 0x14e029888321f2 0xdc28780210066) (w 0x1c0319189005e 0x185464d40378006 0x14c4454057952e 0x12c01780210066)) (q (w 0x140018063006e 0xdf46cb4037800e 0x12e27d85610972 0x12c069860b1abd) (w 0x221401780210066 0xdc8c480411116 0x12e0018005000e 0x158444a8f7704b5))) (q (q (w 0x14e44789a509f6 0xc018c0311109 0x1c44580df0096 0x12c0a8803080b3) (w 0x1401b80590006 0x2252001c0071116 0x371486b400580a2 0xc43240078afe)) (q (w 0xc6021806a8007 0x182c56c80d31abd 0x229c1f4403785ea 0x1662fc888e8097) (w 0x18e856842107a5 0x27846d2802d0581 0x73c0938f07033e 0xc279802f001a)))))) (q (q (q (q (q (w 0x4ec32a834f1102 0x2212016c889111a 0x1042fe802d0162 0x220a016c13b111a) (w 0xc27981950112 0x222407a8889005a 0xf040d8800e805b 0x249c12e8ee903be)) (q (w 0x3c1c40f869d0ca6 0x49c04089e12022 0xc017800d039e 0xb6016888a8103) (w 0x224a042c0890005 0xbc01680110082 0xc52e88828083 0x68475e40899102))) (q (q (w 0xc445888301e2 0x1640178041005a 0xbc0168021110e 0x224c4e788848083) (w 0x3e4001408d909a 0x16401b8892811f 0x10401984ff0022 0xb4445802f0042)) (q (w 0xcc04480378006 0x222c020802f0042 0x6841354059805a 0x36cc0fe81788123) (w 0x68405c8561217e 0x243c03388cf13e6 0xab427f84c30266 0x222c01780210066)))) (q (q (q (w 0x24444140678006 0x5f2048c0031116 0x15845f180f918aa 0x23344f982eb032a) (w 0xc5204bc00309fe 0x27e3a081a1042e 0x2aa40698ad91125 0x223c04b809f05d6)) (q (w 0x1642fc80670122 0xcc00884ff006e 0xc44580210082 0x22da01bc02f005a) (w 0xa020c02f01e2 0xdc4464059a076 0x19e1868880806f 0x22040938af102a9))) (q (q (w 0x13b424b918517c2 0x343a048c0031112 0x116451e807d10a6 0x2214447808d05ea) (w 0x17e40e780031126 0x442ef80371102 0x2462fe802f0122 0x4cc50e80d91555)) (q (w 0x4444980978006 0x24401784a30bbe 0xa6204fc02f0392 0xc099829700e2) (w 0x13b424b8f0a80e3 0x89438b85711ee2 0x48fc03882ed026e 0x251c0848043144a))))) (q (q (q (q (w 0x128c2ef80370006 0x244195870704e6 0x13b40424091813e 0x452c085409f9112) (w 0x75c0da40ad805e 0xc09984590046 0x1ecc8ed4023806e 0x45c03840b18f0a)) (q (w 0x4cc8b740b784e6 0xa6414b801b0006 0x150c62e40b984e6 0x88405c8fcb066a) (w 0x1f8c05b894715be 0xa5c14c801b0162 0xdc13980030266 0xdc00980228037))) (q (q (w 0x2c604888828047 0x2fe134880d06f5 0x2fc44780231109 0x42c00d82eb0326) (w 0x2b42ef84a30122 0x267a056c0030162 0x9cc0018db10212 0x30e0c98264817f)) (q (w 0x128c00d82f9017d 0x224c00180830a06 0xbc0858011015a 0x225200dc0910bbe) (w 0x6c05888810116 0x23e2045c4c30006 0x73407185f90102 0xbc00d808b025e)))) (q (q (q (w 0x1d200dc0910006 0x18481983d5215a 0x4cc7c4818908b6 0x1f0c3d087c50006) (w 0x15e41588ff31f9a 0x3c0c45f401d803a 0x3a5c084801d12fa 0x674847899d0292)) (q (w 0x23c7e68ff30172 0x442518003119a 0x15e415882732332 0x1d4a00ec02f006e) (w 0xbac1b8837504d2 0x247405c81930646 0x15e4383859b0d86 0x224c030c003005e))) (q (q (w 0x6c04884a3003a 0xbc00885df006e 0x17e41a58040803b 0x177c01b801b0af2) (w 0x21200dc5fd003a 0x27c001401d8326 0xc058801b0326 0xbd40b58aba8037)) (q (w 0xdc02886e50cb2 0xbc00d89b30bbe 0x4c89c80ba8083 0xdc8d48579182e) (w 0x26d2040c32b005e 0x14c4037853f0142 0x2f4479804f08b2 0x289491f89fb0102))))))) (q (q (q (q (q (q (w 0x272c19580431cae 0x26cc0208893009a 0x14400181330bf2 0x177c01b859b04e6) (w 0x1062fe802f0036 0x104026c5fd002d 0xbc2ef80370036 0x6c002802e8083)) (q (w 0xdc010806080df 0x1b94020802f0bbe 0x6c0ba806f1112 0x6c2ef8037009a) (w 0x1448dc4041805e 0x27da026c02f0036 0x15e401780410696 0x6c2ef8037009a))) (q (q (w 0x19c00b404d9112 0xdc00d8041009a 0x6e001802f0bbe 0x6c020c097118d) (w 0x1ff403a8144809b 0x3e2c2bb85730f8a 0xbd41e380b9064a 0xc0998d4b1c2e)) (q (w 0x128c026888304e6 0x1164228810c809b 0xffc2e485ce80cf 0x19c44c83d3053e) (w 0xe9400181330aee 0x11642288b9c80cf 0x1c2c24788990e12 0x352c03389172062)))) (q (q (q (w 0x13401588cd11ba 0x128c00d80030266 0x19e017801104e6 0x291411490b30455) (w 0x1be13981bb0446 0xc099809d0155 0x224c01b8883110a 0x19e033802f0022)) (q (w 0x235c0118e951205 0x6c00189071212 0x16d46bb4023869e 0x2ddc0018133016e) (w 0x4c74a888e8103 0x9cc0018db10556 0x20444a819d069e 0x4cc1d2806f013a))) (q (q (w 0x128c00880230006 0x444498885005e 0x8f2009c067005e 0x16408489470646) (w 0x25400181a109fe 0xab403380131116 0x10448340139112 0x1bbc02940238036)) (q (w 0xbd404780030a06 0x4c026888b1106 0x30c01780111126 0x222400180130106) (w 0x2ac454180588027 0x6c44640418006 0x339c5ae810c809b 0x3e82033c3a516f2))))) (q (q (q (q (w 0x19c3c3807104ea 0x3cf45db8d43044a 0x128c44285c9160e 0x4c441804d05ea) (w 0x1be0ca804080cf 0x222c00184ff1102 0xba033c01300ce 0x19c4494081a296)) (q (w 0x2202033c02f0022 0x34c54f40138026 0x14dc2a18fd3193e 0xbd400185031f72) (w 0x16ac2278c78810b 0x20c6f080850aee 0xc281804102fe 0x22e08f888a810b))) (q (q (w 0x4c0338883010a 0xa009c0810006 0x19e00988951d2a 0x19c00d8607005d) (w 0x19c04180c280cf 0x4e44480030026 0x22ac45f8ff305d1 0x26d2033ceed118e)) (q (w 0x22b4217861720ce 0x38f40268d6318e2 0x15e47e6910100ce 0x19e00986cb0036) (w 0x22fc040c09d0125 0x23e00181331156 0x288c48e840302cd 0x24619582f52046)))) (q (q (q (w 0x24e01b808f0946 0x23c04980b51159 0x224c0098067006e 0x1f52033c02f0022) (w 0x11047d987b120ce 0x22b44c083a50c66 0x6c2bc8061116a 0x4cc040888480c3)) (q (w 0xdc44580890006 0x4400984a300c2 0x224c033834f005e 0xb2a01bc02f0022) (w 0x4174817920f0f32 0x2c2c05c82b1126a 0x1c5477680231fe6 0x288a011c5790d96))) (q (q (w 0xbd463881a3205e 0x440401188b51156 0x128c00d85791dda 0x8e01786cb0022) (w 0x8c25180911105 0x20c06188810026 0x444498003006e 0x36ec4424023805e)) (q (w 0xc27f806e806f 0x4c02680371116 0x2144ce40138046 0x22c00185030082) (w 0x224c00180230026 0x46f4444802f0022 0x3ea47fe4013805e 0x4e00988888047)))))) (q (q (q (q (q (w 0x220201bc02f0092 0x2e00181330016 0x4c26180371106 0x224c7208002806f) (w 0x2a01bc0370026 0x2aa2005c0130986 0x221c882804f202a 0x4cc8d080310c66)) (q (w 0x9cc00b83c90006 0xbc009832b0986 0x220400d8037111a 0xbc00984c30392) (w 0x180c48640319106 0x1264d588e68083 0x239c3a388a11c05 0x124471404d80e2))) (q (q (w 0x654095804c8093 0x9cc00188e309e6 0xe2c3f084b0809b 0x123419d86d1136a) (w 0x47948e186f90ed2 0x178c02080491552 0x1ac09580d30c66 0xdc1e484f71fae)) (q (w 0x9cc8d08a630086 0x424195923f005a 0x130c01889f51cae 0x2372020c0030026) (w 0x48fc26188eb04aa 0x437c7aa40438026 0x123419d86d1009e 0x1be48be87691026)))) (q (q (q (w 0x10c02691050b92 0x395c8d0923f0082 0xc09982730656 0x130c018802d006e) (w 0x72444188810026 0xb600984c3005e 0x724016800b1105 0x2e01780130986)) (q (w 0x4c00184f70039 0x4c00e8002805b 0xb400b84ed003b 0x2c0018013005e) (w 0xc6279888a805b 0xb40098003003a 0xc1dd800b8016 0x15456e401d8026))) (q (q (w 0x5c276805921fe 0x2c093802f0036 0x249a00bc0130006 0x49c35f801b0bb6) (w 0x6e00980030016 0xb600e80171115 0xb400d89f51ff5 0x5c00980030016)) (q (w 0x7400b8031003a 0x1282001c0130006 0x34cc1728e8d0736 0x13dc00481252446) (w 0x2d0a005c3b90d76 0x30ba009cf3d20ce 0xcac6bc89b12146 0x16541b340178006))))) (q (q (q (q (w 0x3ffc19480771e5e 0x6e0898d55074a 0xcac4a081091519 0x1d6481c401d8c52) (w 0xc08c8892805b 0xc62cd802c805f 0x1b0c4b680030059 0xb6001834f001a)) (q (w 0x220a01bc0030231 0xd3c018404182d2 0x9c446240318006 0x12600182b68087) (w 0xe0c66880272035 0x9e365832b030a 0x2652026c0031a49 0x2002027c113015e))) (q (q (w 0x5042cb805d0292 0x6c0c28d411f26 0x3fb202ac1130b2a 0x26141848a730762) (w 0x1e08980070af2 0x2e2c3fe8e4b22a9 0x3fbc0738491099e 0xdb41a181410b2e)) (q (w 0x44c2ca81851be6 0x467c51740598006 0x3f3403a853b0f72 0x3bb488085a71f26) (w 0x368402ec6cb0af2 0x392c1b040618af2 0x144448406780ea 0x264c644870c80d7)))) (q (q (q (w 0x942037c54114c2 0x40640e1805f0c52 0x3c743d987630f9a 0x3cd465a8d091a0e) (w 0x30bc16982b1222e 0xc0fa85410a7e 0x300c3e6825080bf 0x490c0518cf11816)) (q (w 0x17c2d385ad0af6 0x306461e81f5021e 0x290c60e879106b6 0x435202fc1850656) (w 0x49140984071983a 0x3dc01240778d2a 0xa8a012c00305fe 0xc15340818006))) (q (q (w 0x21600182a48107 0x412044c0030541 0xc079408b8006 0x2460018106811f) (w 0x299a049c0030359 0xc35540958006 0x27600186ac812f 0xa0204fc00304fd)) (q (w 0xc79040a18006 0x2ae001831c8147 0x2a6a056c0031139 0xc5e540af8006) (w 0x2d60018ab88163 0x2e0205bc003147d 0xc5c840b98006 0x2f60018bf28177))))))))) (q (q (q (q (q (q (q (q (w 0x32b205fc0030f79 0xc62b40c38006 0x31e0018c2e818b 0x39a067c00312c9) (w 0xc69c40d58006 0x3660018be881af 0x37c206dc00318b5 0xc6fc40df8006)) (q (w 0x39600189cc81c7 0x3d92073c00312a5 0xc82840ed8006 0x3c6001917a81df) (w 0xbea079c0030415 0xc62640f58006 0x41600182fe81f3 0x4462083c003137d))) (q (q (w 0xc4b6410b8006 0x456001866e8223 0x2bda08bc00319f1 0xc4e041198006) (w 0x47e001820c823b 0x284a094c0030b11 0xc16b412b8006 0x3fe00180fe825f)) (q (w 0xefa098c0031151 0xc67b41378006 0x4f60018a148277 0x333207bc00301ed) (w 0xc187413f8006 0x51e0018a54828b 0x14f20a5c00310fd 0xc014414d8006)))) (q (q (q (w 0x54600183108053 0x4020adc0030829 0xc5e941018006 0x5860018caa82bb) (w 0x1fa0b3c00316f5 0xc0d9407f8006 0x11e001804682d3 0x6ba0b5c0030bfd)) (q (w 0xc353416d8006 0x5d60018be482e7 0x19aa091c0030245 0xc11c41778006) (w 0x38600180e082f3 0x21a075c00301d5 0xc0f640878006 0x5f6001883e82f7))) (q (q (w 0x26207dc00301f5 0xc4b040998006 0xe00183768303 0x264c17782f70699) (w 0x24120c4c35d123a 0x147438a418f8bf2 0x10444941938da2 0x65e0a280848083)) (q (w 0x13bc00ec01d1119 0x1d846788f828333 0x257c2c08823105a 0x19e436885e90846) (w 0x30644ec810f0cee 0x6763148f7f0e26 0x45643cd8c091ca9 0x26d41f6827905de))))) (q (q (q (q (w 0xce01988e8833f 0x3fc0bb817102b1 0x125c04e86031a02 0x219407284ed027e) (w 0x3fe4438889111e 0x1db2013c0271101 0x12542f388850516 0x3cd4892911701b6)) (q (w 0x22342e480c70ada 0x7d44fd8c3d1832 0x1e44087901b06b6 0x22041db81850656) (w 0x221c01388931122 0x222c07f88831112 0xcb4737909c804f 0x32d458b829306be))) (q (q (w 0x1b2c6a08cb721ce 0x350473787c281ff 0x47406c800e821f 0x14dc09840d9813a) (w 0x40407f8a23110a 0x27c07d80d905d6 0x5dc00740d9808e 0x36606c888681ff)) (q (w 0x27404881690105 0x3c047811e823b 0x23e07d811d18c2 0x36644480d9004d) (w 0x1afc04e809f011d 0x36447188ef011f 0x23c46140d9804e 0x9e01380d91182)))) (q (q (q (w 0x54c70e817101cd 0x3c0b88f0e81b3 0x364092812101be 0x4fc24b809d13ba) (w 0x2ee27680bb01ca 0x2a344d840d990ca 0x2204442832b09d2 0x4244bf888081bf)) (q (w 0x26c206fc18501be 0x43a00bc0172056 0x5c01888bb196e 0x36845d5824b048a) (w 0x3640c280df08b2 0x224401386550e0e 0x220c4458889110e 0x5e4448887011e))) (q (q (w 0x14dc0d28c810151 0xe1405e8105029a 0x9e0558603110a 0x221458b8c792179) (w 0x224c36580ef19a2 0x22041958865004e 0xe32013c017111e 0x2f40b081a50a6e)) (q (w 0x25c07b80ab020a 0x419464392268063 0x333c3fb8eda8153 0x10a42c0881d104e) (w 0x64c6cd899721fa 0x25c1c2832b0a6e 0x9e013888a81b3 0x1c1c27b800b0039)))))) (q (q (q (q (q (w 0x22141c280308017 0x5dc0ae800f0016 0x1bc44980970156 0x5c013832b13f6) (w 0x2e445888110ca 0x34ea00ec05f1101 0x107479a91170bce 0x115c0638d930286)) (q (w 0xd6c79b8d8f187a 0xe141958c191486 0x2c00e888a804f 0x5b4323400b802e) (w 0x2ac07b810502c2 0x2e0058882803b 0x15ec29f859f00e1 0x34405a80fe8063))) (q (q (w 0xc0ba80f7026e 0x1afc3838865024e 0x344c080400381f6 0x3bc636405f808e) (w 0x2fac4918b1715a6 0x17c2bd81010a82 0x5c0018047183a 0x2224441888b0016)) (q (w 0x9740b681de8007 0x3c0b480888017 0xbc4434017828e 0x14dc078888e80bf) (w 0x1be04580db0c06 0x1b404d86730ea5 0x1944268c471ba2 0x3c129806f110a)))) (q (q (q (w 0x5b40b480a103de 0x514083808501ce 0x1b94383808b009a 0x3a032c497013a) (w 0x3ec0b6816900f6 0x17c032888680db 0x65a02fc0030092 0x222a032c09d0116)) (q (w 0x35445d2405f80be 0x124001406f8182 0x445c0c1806e80e3 0x18a4609842b1ce6) (w 0xd3c2e48603111e 0x1c400190dd0792 0x366c664406f80be 0x14dc0188097084e))) (q (q (w 0x330405e8893109a 0x22140a2838501de 0xc02f807100de 0x1b40a380888063) (w 0xc40a2888101f6 0x2942001c88b0006 0x2222018c38b0c1a 0x25c6cd40038006)) (q (w 0x5a459a405f870a 0x3ec0a380b701e6 0xa036c6b1012a 0x3bc442406f8c02) (w 0x1b1c44984f5110e 0x222404a86b117f6 0xc383806f0eae 0x238c41488d480e3))))) (q (q (q (q (w 0x1d5c3058bfb0c0a 0x23ec449806f11fa 0x17ec383807111de 0x3c6c7a8406f8006) (w 0x125c3838ded23ae 0xdc037407189d6 0x13e407b816680f7 0x1b2449c409b8d62)) (q (w 0x27ec18d40b78e06 0x292c20d8fa720e6 0x1754304860d016e 0x21a41c286290656) (w 0x2ac437886d10ee 0x329405e40c18b92 0x23644738385014e 0x25e400140bd8656))) (q (q (w 0x3462e48102818f 0x3444148609016d 0x2b0405bc6e50a6e 0x31c05387170aea) (w 0x30419580bd0c52 0x2ac08580170136 0x1814383807b00da 0x25403788890c02)) (q (w 0x2dc55640a78006 0xfb43fe8cf1213a 0x15d42bd860d0c1e 0x11641c285ab0baa) (w 0x29c45b88ad115e 0x2542e480c1030a 0x26c01a870700da 0x2ac0858601002e)))) (q (q (q (w 0xc03788890c0a 0xc2fd888d00f6 0x14dc02f8712806b 0x16aa02fc62914e2) (w 0xcbc19887c31a0e 0x1754307860d00be 0x43d202fc5c908b2 0x17c09e85370b3e)) (q (w 0x172431485d50c12 0x22fc53488ab1192 0x2ac01a88c71182 0x181404a85fb00da) (w 0x222403d86010e0e 0xd6445800300de 0x125c275808b1a01 0x47bc443405f812a))) (q (q (w 0x41c00b800900be 0x481c3028095028a 0x238a004c003006a 0x2b4c29b80710296) (w 0x481c004889311aa 0xdca004c0030c0a 0x4014364826102c6 0x1d14051809501c6)) (q (w 0x14dc09e8886802f 0x17ec44680a3002e 0x246e1888f110a 0xd400186050c02) (w 0x2623380039112 0x130c8f5832b0045 0x224c00480030af2 0x5e71e80028013))))))) (q (q (q (q (q (q (w 0xcbc7a0902f025d 0x15e448e89810d26 0x2400b85c90006 0x24008818e8013) (w 0x17e447240178006 0x229c4498009002e 0x46a448540098006 0x2600188930012)) (q (w 0x5e0018e3d1105 0x180c01c40098012 0x1cc8d488a7178a 0x5a450b40238986) (w 0x1af451482c70106 0x8c015807f039e 0x130c0258073013e 0xc4488893012e))) (q (q (w 0x203c0ab40238012 0x440484e902f0026 0x260419386331e82 0x1b2c2bc85c9123a) (w 0x604075800e8027 0x235a007c07f0d7a 0x180c02e8a1701ea 0x27c023818101ae)) (q (w 0x3c45b40358ef6 0x3e04e80351206 0xd2c2bc858711c9 0x3c4408579008e) (w 0x5aa007c01310ca 0x22fc4be8181142e 0x130c6dd80211366 0x4c1a588c68027)))) (q (q (q (w 0x15e4007886b1156 0x71c5b182c0801f 0x60450b80d70af2 0xcdc4744013813e) (w 0x22e402388790026 0xc011800f1196 0x404466400f8012 0x1cc45388870022)) (q (w 0xc00488910986 0x2c5c29d8c6c8027 0x32d453585ab00c2 0xc2bc81852202) (w 0x3c00488830d96 0x2302004d2070026 0x15e40898e3d123e 0x36f4456400f8006))) (q (q (w 0x444664013916a 0x11c19b40239196 0xe603988b8806b 0x17600184671125) (w 0x5a402fc69f1a01 0x274026808b00ca 0x130c8db80618a2e 0x1be00180090052)) (q (w 0xc45389a711d1 0xd2c472407180de 0x46246dd857901de 0x13c44884c313ee) (w 0xc03780710092 0x2e1c539404f8012 0x18041e484c31206 0x13c0248fdd0bf6))))) (q (q (q (q (w 0x44a2037c0030012 0x2647b180b102da 0x22dc481809f0d66 0x1bc7ee85fb0c02) (w 0x260018009009e 0x12a027c0cb0005 0x23a4449804f003a 0x19543ac805d1182)) (q (w 0x229c06187070012 0xd2c015401d8006 0x130c488804b9dba 0x1be2bc8edc809f) (w 0x44037834b1209 0xe40048579009e 0x13e00184c3003a 0x13c47484c30095))) (q (q (w 0x130c453801d0072 0x7600480030af2 0x44047984017802e 0x15e47e18c4b179e) (w 0x5c01cc60b0d96 0x5e00e80090006 0x21b200ec6050085 0x1b0c286860502e6)) (q (w 0x5ca021c4a3012a 0xf244e488750a0a 0x10e02180950bf6 0x17ec0018e3d0039) (w 0x2432a802f002e 0x22d44e48974803b 0x12e36185fb022a 0x6145778da111ad)))) (q (q (q (w 0x1c1c025850104da 0x10c2fd86550af2 0xbc3728757003a 0x2432a80030e0e) (w 0x15e44c5401d802e 0x1b0c8f190c11182 0xc2618009002e 0x3b74457402f803a)) (q (w 0x478c8608579005e 0x130c00480170d86 0x2342017c01d0006 0x181403b818b00ee) (w 0x5c3618003001e 0x3e004802f003a 0x181413680350025 0x17ec2bc8707110e))) (q (q (w 0x7400b8003001e 0x25e2007c0090caa 0xdc48340139392 0xc02e85fb0026) (w 0xf2400340138012 0xc00480130092 0xa42618061001e 0xc01c8003001e)) (q (w 0x280a003c0130012 0x223200bc5791b02 0x5c08985fb130a 0x27244b94017869e) (w 0x5c2fd813b116a 0x240018013000e 0x184c4434007801e 0x222c0018009000e)))))) (q (q (q (q (q (w 0x1a047af8de68007 0xd7c51282bd026a 0xc2cd8c3d044a 0x43f44cc84290656) (w 0x44444440078d96 0x33443840098006 0x3e001809d0222 0x13cc08581950049)) (q (w 0x222444988650006 0x3de40768b048027 0x13cc07b819501c2 0xcac001891d0ae2) (w 0x221419180a8802f 0x27c1dd86bf058a 0x166c44080e9110e 0x4c00780170006))) (q (q (w 0x220a007c8651112 0x219400780138052 0x760888002802f 0x2ac01380c90f5d) (w 0x180c4438893110a 0x760018017003a 0x3748b6847712cd 0x379c24581930b92)) (q (w 0x1c643819f0312 0x247421480030b36 0x306436583831326 0x221a003c32b002e) (w 0xc00380178222 0x4044404007803a 0x444457401d800e 0x23c44340258006)))) (q (q (q (w 0x43ca012c34f004a 0x2a54054906500c6 0x439c001859b115a 0x26d2013cc870d96) (w 0xe14832832d00c6 0xc2cd88850152 0x32dc64386cb21ce 0x180c0128027008e)) (q (w 0x1e4418007003a 0x66c0a282591679 0x1c00182690ea2 0x332003c88f1112) (w 0x84443801d813a 0x9643280070006 0x2242009c01310c9 0x179c7ff4025804a))) (q (q (w 0x25041958fe7082e 0x1c7788881004f 0xbe0038883134e 0x3ffc2f385f90055) (w 0x44c1958f7f057a 0x9a015c4c300e6 0xaa013c0070226 0x1a0a015c0070202)) (q (w 0x1efc24782b3017e 0xabc21789b51f0a 0x32dc44685c900ae 0xd3c01780470bf2) (w 0x1c36590e7004e 0x16c44940278056 0x33ea015c4c30b36 0x220434989b51d42))))) (q (q (q (q (w 0x172402b842f1e82 0x294c00385b30d96 0x502017c0071de2 0x5fc14583ed1b92) (w 0x1ba416c83a520ce 0x1c00188832312 0x15c21785c9055a 0x5f201ac0070d96)) (q (w 0x220c44687510d7a 0x9c0178003006a 0x9c0158887013a 0x9400380030042) (w 0x1a7c06240079122 0x223c3008006804b 0x15840128064800f 0x17f40cc4025828a))) (q (q (w 0xb2013c0070006 0x2232015c0070caa 0x166c0158887033a 0x3c003832b0006) (w 0x33bc0599176805b 0x36425980310956 0xc2cd82eb0406 0xaf2017c385000e)) (q (w 0xf6c01d81391f1e 0xe1460c815f07a6 0x197455a90fc8063 0xd6412280310cb6) (w 0x22141c2802f06b6 0xb42ef802b110e 0xcac60c8893004e 0x22444408007001e)))) (q (q (q (w 0x16043059076801f 0x18bc53b8e4b105a 0x40ac48e89930c62 0x1c001859b0656) (w 0x201c4574027801e 0x18c417782f70222 0x29bc83f90231f86 0x1b2c00386550006)) (q (w 0x404007c00f004e 0x3f0c6b98014804f 0x32dc53a860b15a6 0x11c003834f011e) (w 0x3e01386cb001e 0x1a00ac11b0005 0x17ec446832b1c8e 0x22b2013c00f002a))) (q (q (w 0x9c45a88af1052 0x1c30280090c16 0x2600780150bf6 0x3c004870700d9) (w 0xc02080099112 0x1e94049400f9102 0x2e400540158ece 0x318444180990252)) (q (w 0x1a005c6bf0256 0x6e40e78789168e 0xc01f800f0016 0x48bc00340098012) (w 0xa007c0090017 0x52c4424017802e 0x3c00390dd002e 0x17f401240098012)))))))) (q (q (q (q (q (q (w 0x24444400f8336 0x47d200bc9a70013 0x175400a867f0002 0x18c47c28a971946) (w 0x264c48e82ef05ee 0x243058a612046 0x5c003902b0d96 0x21ba012c8810656)) (q (w 0x2bc044809d015a 0x400c80a4804f 0xf2c23083911f62 0x1dfc48e83510cca) (w 0x19f443187ef1022 0x175c6518e4b0f86 0xc010859b16ca 0x1b2c5b882f705de))) (q (q (w 0x1c00480170c16 0x50c23f80148003 0x694044802701a6 0xbbc17b8b710002) (w 0x29848118fc305d6 0x2401080070c16 0x9402380170d96 0x3e454b82028003)) (q (w 0xc010859b102e 0x182c3658b711f86 0x42240038009002e 0x408c00081130b66) (w 0x2400b80070c16 0x27dc00788b48033 0x41fc31480191156 0x1c001860b0026)))) (q (q (q (w 0x400b80090986 0x27404580848003 0x408c1758887013e 0x2401080070c16) (w 0x64488001002e 0x2426184350005 0x42fd888d0016 0x17a001c1c90003)) (q (w 0xa003c11702ee 0x224400080052296 0x2b0480e8d4c800b 0x36b40008459030a) (w 0x2242005c5c90013 0x392c6ac400f8006 0x4e29d8075136a 0x4c2d38c85215d))) (q (q (w 0x1e0c68e8c951a2a 0x11548ae40138b92 0x447c00f8835002a 0x3a94647842b179e) (w 0x17248db860b22c6 0x3a9443b40178042 0xfd443e837d17b6 0x26940bc84990972)) (q (w 0x5c44584fb0ac2 0x22c04e80050b92 0x400780210066 0x4e0c38012802f) (w 0x3e7200bc0171109 0x112422c878f021a 0x17246a180131132 0x7443240198002))))) (q (q (q (q (w 0x1400b80191116 0x400780210066 0x1d444d40179102 0x4c03487790eea) (w 0x34740a085970036 0x17240c28059192a 0x442781130042 0x22c029888a8027)) (q (w 0x3ef200cc0010026 0x457437b86cd1916 0x447c00a82f714ea 0x458c215801f0c16) (w 0x643058ea5191e 0x221400980210b92 0x22040008013031a 0x140108033002e))) (q (q (w 0x164488001001e 0x1ae404f83451ab5 0x4e0008894801f 0x27c009800f01ad) (w 0x840e44005800a 0x1600080050066 0x56007809f01ad 0x5e0a380b50111)) (q (w 0x152002c0051121 0x437200cc00100b2 0x4246aa401b800a 0x343c2a1814f0636) (w 0x3c488f807d0322 0x182c0468459007a 0x22342fc8885111e 0x4fc00d8893000a)))) (q (q (q (w 0x4c02880030022 0x7c00e888a803f 0x76432801300a2 0x3cb47ae84cf0761) (w 0x343457280d50922 0x6146f981410b2e 0x18f4842401f8226 0x243441b87bf08b2)) (q (w 0x165c00c83250292 0x363c7c98d0d12de 0x40898185003e 0x209483b81648033) (w 0x3540a48ad10922 0x44c6c789370b2e 0x3d5a00fc0010c16 0x3ad42298021a0ee))) (q (q (w 0xd5c1a986651546 0x133c7de40258002 0x1bdc1c086790d9a 0x7c0128cbb16ba) (w 0x2214089888f0c16 0x22342fc80191126 0x1402884a30022 0x74001801b0026)) (q (w 0x14200cc8911102 0x6e0008909002a 0x20c10480451e3d 0x27bc04e816d0102) (w 0x441c74d801300a2 0x27c002801b039e 0x5da00dc0010032 0x7650b80790412)))))) (q (q (w 0x5b400780fb002d 0x73c74d891313de 0x5e000809f120a 0x97c46d89cf10bd) (w 0x27e402281df0bfa 0x24442fc890b0112 0x5b400e8017010e 0x441c74d891313de)) (w 0x6404f8905039e 0x2d400080050036 0x6400d8913001e 0x58002)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,991318),(2,2031681),(3,73752444949308906593788052),(4,2292167330482993182507685145747481),(5,279805582297406725430201294873),(6,17114521721),(7,17114259631),(8,139102516093015),(9,254),(10,17114505399),(16,38085775490320789081276492),(17,9150544432842005995584),(20,1581209),(25,136353669955668),(38,14295769252),(48,74961665921339462379905176),(50,14295769266),(51,309514329703916437700528685088),(53,17114792148),(69,1745045),(72,14295408773),(74,2040053),(78,2007253),(80,1532083),(81,16980123837),(85,2072765),(88,136901815623844),(90,1548462),(93,14430150809),(103,140204712886465),(119,68725986992201),(120,81372249989212),(123,1253525),(126,631424683600874279243793760404),(131,16376103059),(140,9187437930890130563204),(145,16375816329),(150,136903627079776),(159,14295441557),(162,1581245),(165,68727060734025),(168,1148557009710751892),(173,140204712763585),(182,1417381),(183,42540427933790804778658277474138816661),(189,1148554806459408530),(229,139654687866992),(257,4563902509),(321,77078356174386844823789590),(367,563012082338537545),(397,34155475169369098644045873),(656,1148557009912258713),(800,2292164853695851285129792976248857),(961,562985691509088288),(977,17114603713),(1063,463918594066161671),(1107,8322211925),(1212,2039880),(1306,2535568621801959056138523656634372),(1308,9002970490149544894533),(1330,140202699579596),(1376,4169401060404647960601),(1384,4169387546856986427396),(1387,9408979025202901385388),(1395,391851654179504153),(1412,9187478466036428349572),(1423,633902378470275642222282490038),(1430,1121530462735098049),(1446,68727060881476),(1458,68727060594724),(1459,136901412388918),(1476,463918595878494230),(1481,633902378359595161836838142124),(1484,3800421139085892444185),(1491,117659959222405),(1613,7248601156),(1629,68726725050428),(1643,140204712829121),(1686,1148557009912176828),(1697,68726054035529),(1706,436896997912944662),(1752,38083524775852071021019158),(1776,563003285842878496),(1852,140204713124056),(1874,68727060840516),(1895,463918596079820822),(1897,1148554810553540761),(1909,1148554810553540823),(1912,100061396803607),(1943,463918595274121235),(2112,563012082741190729),(2140,7969952810476938174577),(2225,62129319895119),(2240,109957337489490),(2244,917576),(2282,122602056712224),(2289,14362312789),(2307,2039920),(2315,140204444491989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2722931 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x5e09f850502a9 0x222200cc005110e 0x2e24442401b8176 0x4245d38119090e) (w 0x181400d888d0986 0x1400b80050bf6 0x13e407b8154802f 0x460200dc0051112)) (q (w 0x222c45384890a82 0x25476980190036 0x6600280130c0a 0x222a00bc017110d) (w 0x224c442888f05be 0x25476986010a42 0x5c00280130c0a 0x764bc80048037))) (q (q (w 0x7416f8ecf1205 0x6c444888b23c6 0x17ec00c8109002e 0x4c04a8ed30c02) (w 0x1404a8123000a 0xc6c033401790ca 0x3bc4141888c8033 0x39e427588890bf6)) (q (w 0x1400b80131126 0x299458f401b803a 0x2ac56b8d2d03d6 0x6e00d8886803f) (w 0x3f404891d51611 0x11640c283c90266 0x5c0098601111e 0x96444801d000a)))) (q (q (q (w 0x6143c180191581 0xe946a18ae70376 0x44c6f08d550b92 0x5c0c2801b003a) (w 0x180444785fb111a 0x664408025000a 0x4c00c92171115 0x7a00cc887000a)) (q (w 0x1cc430086b1069e 0x24487401b800a 0x17ec48485c90c02 0x1400c88a7002e) (w 0x12004c001003a 0x2c483401fa40e 0x17ec00f801b114e 0x7400c91e3002e))) (q (q (w 0x72004c0050012 0x2600c800901de 0x64002812d23c5 0x40e5400b8012) (w 0x3bac5cc88f28037 0x6c300890311fa 0x6e5b380950bf6 0x2400d814b0015)) (q (w 0x7400280170032 0x2c4083817a8013 0x3c0028095016a 0x220c002c0130012) (w 0xa430180608013 0x3c451c8b648017 0x134045869f034a 0x3e449809d00ca))))) (q (q (q (q (w 0xcc00480030022 0x2244001c0012312 0x1a640b68b928023 0x5e0328145009a) (w 0x34004802900c1 0xcc1e4859b0026 0x4644880010022 0x4c3d1800b11f9)) (q (w 0xcc009800d0012 0x2e44880010022 0x3e0098cd7001d 0xe946a183891469) (w 0x458c7978c9b109e 0x36c200cc60b0b92 0x32ec75282030cfe 0x190200dc0010c16))) (q (q (w 0xe04010401d8896 0x6c1c48ad1003a 0x13fc85c80068037 0x6a003c09d027e) (w 0x1c43581130032 0x230c45580230c16 0x440198005118a 0xc1e48013001a)) (q (w 0xcc00780010016 0x5444880010016 0x600080130066 0x4c00084a300d5) (w 0x5a001c6050003 0x1cec35780650142 0x2002c0010012 0xc4424007a40e)))) (q (q (w 0x1600280128007 0x56c067816f02a1 0x180435780a30db2 0x24009873b012a) (w 0x14443400b8002 0xb7c0058892800b 0x360018007000a 0x3447d90811125)) (q (w 0x1400580070006 0x478a005c0010bf6 0x2c5968007169a 0xe1400080950012) (w 0x17ec44680050006 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h50 h58 h59 h64 h79 h92 h116 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1084 21),(R u37 Z1911 37),(R u116 (R u84 Z2691 84) 116)⟩,⟨⟨(R u84 Z186 84),(R (R Z3965 u15 15) u79 79),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 Z1268 121),Z2057,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z502 78),Z4140,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1527,Z2263,Z3208⟩,⟨Z794,(R u50 Z1724 50),(R Z2404 u15 15),Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u37 Z1961 37),Z2799⟩,⟨⟨Z370,Z4041,Z370,Z370⟩,(R Z1335 u92 92),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨Z542,Z1548,(R u37 Z2284 37),Z3253⟩,⟨Z822,Z1771,Z2444,Z3473⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u101 Z1999 101),Z2839⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1388 u92 92),Z2169,Z3050⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1588,Z2341,Z3300⟩,⟨(R (R Z957 u17 17) u20 20),Z1811,Z2485,Z3522⟩⟩,⟨⟨⟨Z154,Z3916,Z154,Z154⟩,(R u84 Z1221 84),Z2033,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R u85 Z1482 85),Z2220,(R u121 Z3144 121)⟩,⟨(R u78 Z650 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u78 Z2368 78),Z3319⟩,⟨(R u21 Z1044 21),Z1851,Z2606,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2753⟩,⟨⟨(R u78 Z284 78),(R (R Z3971 u15 15) u79 79),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1533,Z2267,Z3225⟩,⟨(R (R Z798 u14 14) u15 15),(R u50 Z1728 50),Z2411,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z2811⟩,⟨⟨(R Z377 u136 136),Z4049,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1339,Z2135,(R u121 Z2978 121)⟩,⟨Z554,Z1558,(R u37 Z2291 37),Z3260⟩,⟨(R u50 Z901 50),Z1775,(R (R Z2459 u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3872,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,Z2016,Z2849⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1392 u92 92),Z2185,Z3105⟩,⟨Z596,Z1601,(R Z2352 u14 14),Z3305⟩,⟨(R u84 Z968 84),Z1818,(R u57 (R u50 Z2490 50) 57),Z3546⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3924,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1226 84),Z2044,Z2888⟩,⟨⟨(R u78 Z486 78),Z4121,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1496,Z2251,Z3167⟩,⟨(R u78 Z698 78),Z1642,Z2372,Z3325⟩,⟨(R u85 Z1060 85),(R u37 Z1875 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3612⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2767⟩,⟨⟨(R u78 Z288 78),(R (R Z3978 u15 15) u79 79),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1294,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1539,Z2271,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z814 78),(R Z1734 u33 33),Z2420,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),(R u101 Z1985 101),Z2815⟩,⟨⟨Z403,Z4055,Z403,Z403⟩,Z1353,(R (R Z2142 u58 58) u170 170),(R u121 Z3028 121)⟩,⟨(R Z564 u79 79),Z1571,(R u101 Z2313 101),Z3291⟩,⟨(R u84 Z921 84),(R Z1788 u33 33),Z2465,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u20 20),Z2022,(R Z2855 u117 117)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,(R u21 Z1455 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z613,Z1608,Z2356,Z3310⟩,⟨(R u84 Z972 84),Z1831,(R u50 Z2551 50),Z3555⟩⟩,⟨⟨⟨Z176,Z3930,Z176,Z176⟩,Z1235,Z2049,(R u116 Z2897 116)⟩,⟨⟨(R u78 Z492 78),Z4126,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1507,Z2255,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z713 78),(R Z1653 u92 92),Z2382,Z3351⟩,⟨Z1076,(R u101 Z1891 101),(R u116 Z2626 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3743,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u101 Z1941 101),(R Z2777 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4035,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨(R Z533 u15 15),(R u78 Z1543 78),Z2275,Z3240⟩,⟨(R u78 Z818 78),(R (R Z1761 u97 97) u114 114),(R Z2434 u79 79),Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3822,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2165,(R u121 Z3038 121)⟩,⟨Z570,Z1580,Z2330,Z3296⟩,⟨Z936,Z1799,Z2478,Z3506⟩⟩,⟨⟨⟨Z146,Z3908,Z146,Z146⟩,Z1217,Z2028,Z2863⟩,⟨⟨Z469,Z4110,Z469,Z469⟩,(R u21 Z1462 21),Z2215,(R u121 Z3132 121)⟩,⟨(R Z617 u92 92),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u78 Z2362 78),Z3315⟩,⟨(R u84 Z1027 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R u50 Z2564 50) u52 52) u178 178),Z3598⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3937,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u57 Z1248 57),Z2053,(R u57 Z2924 57)⟩,⟨⟨(R u78 Z498 78),Z4132,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1518,Z2259,Z3204⟩,⟨(R u78 Z720 78),(R Z1657 u92 92),Z2388,Z3359⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),(R u116 (R u84 Z2680 84) 116),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u84 Z187 84),(R (R Z3966 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1271 121),Z2058,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z503 78),Z4150,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u78 Z1529 78),Z2264,Z3209⟩,⟨Z795,Z1725,(R Z2406 u15 15),Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z372,Z4043,Z372,Z372⟩,(R Z1336 u92 92),Z2117,(R u121 Z2973 121)⟩,⟨Z546,Z1553,(R u37 Z2285 37),Z3257⟩,⟨Z823,Z1772,Z2450,Z3475⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u101 Z2000 101),Z2840⟩,⟨⟨(R u1 Z420 1),Z4069,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1389 u92 92),Z2170,Z3052⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1592,Z2343,Z3302⟩,⟨(R (R Z959 u17 17) u20 20),(R Z1813 u97 97),Z2486,Z3524⟩⟩,⟨⟨⟨Z156,Z3917,Z156,Z156⟩,Z1222,Z2034,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z480 u14 14),Z4115,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u85 Z1487 85),Z2221,(R u121 Z3150 121)⟩,⟨(R u78 Z651 78),Z1634,Z2369,Z3321⟩,⟨(R u21 Z1046 21),(R u116 Z1858 116),Z2607,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u50 Z2764 50)⟩,⟨⟨Z285,(R (R Z3972 u15 15) u79 79),Z285,Z285⟩,(R Z1282 u81 81),(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,(R u78 Z1536 78),Z2268,Z3226⟩,⟨(R (R Z799 u14 14) u15 15),(R u50 Z1729 50),Z2413,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1154 u151 151),(R u37 Z1973 37),Z2812⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,(R Z1340 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨Z558,Z1560,(R Z2299 u173 173),Z3261⟩,⟨(R u50 Z903 50),Z1782,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,Z2017,Z2850⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1393,Z2188,(R u57 Z3106 57)⟩,⟨Z600,(R Z1603 u79 79),(R Z2353 u14 14),Z3306⟩,⟨(R u84 Z969 84),Z1819,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3547⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3925,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u84 Z1227 84),Z2045,Z2889⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,Z1500,Z2252,Z3168⟩,⟨(R u78 Z700 78),Z1646,(R u78 Z2373 78),Z3326⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2768⟩,⟨⟨(R u78 Z293 78),(R (R Z3979 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1296,(R u57 Z2083 57),(R u121 Z2938 121)⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R u78 Z1540 78),Z2272,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z815 78),Z1749,Z2425,Z3430⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,(R u85 Z1159 85),(R u101 Z1986 101),Z2823⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,Z1355,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨Z565,(R Z1574 u15 15),(R u101 Z2317 101),Z3292⟩,⟨(R u84 Z923 84),(R Z1791 u33 33),Z2468,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1213 84),Z2023,(R Z2856 u117 117)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,(R u21 Z1456 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R Z614 u92 92),Z1609,Z2358,Z3311⟩,⟨Z980,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u50 Z2560 50),Z3557⟩⟩,⟨⟨⟨Z178,Z3931,Z178,Z178⟩,(R u57 Z1239 57),Z2050,(R u116 Z2902 116)⟩,⟨⟨Z495,Z4129,Z495,Z495⟩,Z1511,Z2256,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z714 78),(R Z1654 u92 92),Z2383,Z3352⟩,⟨(R u21 Z1077 21),(R u101 Z1895 101),Z2646,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3745,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z1958,Z2793⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨(R Z534 u15 15),Z1544,Z2276,Z3245⟩,⟨(R u78 Z819 78),(R (R Z1763 u97 97) u114 114),Z2435,Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R Z2830 u53 53)⟩,⟨⟨(R u1 Z411 1),Z4063,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2166,(R u121 Z3039 121)⟩,⟨Z576,Z1583,Z2332,Z3297⟩,⟨Z954,Z1800,Z2482,Z3517⟩⟩,⟨⟨⟨Z148,Z3911,Z148,Z148⟩,Z1218,Z2029,Z2869⟩,⟨⟨Z473,Z4111,Z473,Z473⟩,(R Z1470 u157 157),Z2217,(R u121 Z3137 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u78 Z2365 78),Z3316⟩,⟨(R u116 (R u84 Z1031 84) 116),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨Z182,Z3938,Z182,Z182⟩,(R u57 Z1251 57),Z2054,(R u57 Z2925 57)⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,(R Z1521 u14 14),Z2260,Z3205⟩,⟨(R u78 Z722 78),(R Z1658 u92 92),Z2390,Z3375⟩,⟨(R u21 Z1081 21),(R u37 Z1907 37),(R u116 (R u84 Z2682 84) 116),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1102 u150 150),(R u37 Z1914 37),(R u116 (R u84 Z2693 84) 116)⟩,⟨⟨Z189,(R (R Z3969 u15 15) u79 79),Z189,Z189⟩,(R u121 Z1274 121),Z2060,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z504 78),Z4151,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1530,Z2265,Z3210⟩,⟨Z796,(R u50 Z1726 50),(R Z2408 u15 15),Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R Z374 u136 136),Z4046,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1337 u92 92),Z2122,(R u121 Z2975 121)⟩,⟨Z547,Z1554,(R u37 Z2287 37),Z3258⟩,⟨Z883,Z1773,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,Z2009,Z2841⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1390 u92 92),Z2181,(R u116 Z3095 116)⟩,⟨Z592,Z1597,Z2346,Z3303⟩,⟨(R (R Z960 u17 17) u20 20),(R Z1814 u97 97),Z2487,Z3525⟩⟩,⟨⟨⟨Z159,(R (R Z3919 u15 15) u79 79),Z159,Z159⟩,Z1223,Z2035,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z481 u14 14),Z4117,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u85 Z1488 85),Z2222,Z3158⟩,⟨(R u78 Z654 78),Z1636,(R u78 Z2370 78),Z3322⟩,⟨(R u21 Z1050 21),Z1866,Z2610,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u50 Z2765 50)⟩,⟨⟨Z286,(R (R Z3974 u15 15) u79 79),Z286,Z286⟩,Z1288,(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,Z1537,Z2269,Z3227⟩,⟨(R (R Z800 u14 14) u15 15),Z1730,Z2414,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u37 Z1974 37),Z2813⟩,⟨⟨Z401,Z4053,Z401,Z401⟩,Z1341,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R Z559 u79 79),Z1562,(R u101 Z2304 101),Z3262⟩,⟨(R (R Z904 u17 17) u20 20),Z1785,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3897 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,Z2019,Z2851⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1449 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z609,(R Z1605 u79 79),(R Z2354 u14 14),Z3307⟩,⟨(R u84 Z970 84),Z1822,(R u50 Z2547 50),Z3550⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3928,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1228,Z2046,(R u116 Z2890 116)⟩,⟨⟨Z489,Z4123,Z489,Z489⟩,Z1501,Z2253,Z3178⟩,⟨(R u78 Z709 78),Z1647,(R u78 Z2374 78),Z3327⟩,⟨(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u50 Z2770 50)⟩,⟨⟨(R Z296 u69 69),(R (R Z3980 u15 15) u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,Z1541,Z2273,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z816 78),Z1753,(R Z2430 u79 79),Z3443⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z2824⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1358,Z2152,(R u121 Z3036 121)⟩,⟨Z566,(R Z1577 u15 15),Z2325,Z3293⟩,⟨Z926,Z1796,Z2474,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1214 84),Z2025,Z2859⟩,⟨⟨Z462,Z4105,Z462,Z462⟩,(R u21 Z1458 21),Z2201,(R u57 Z3124 57)⟩,⟨(R Z615 u92 92),Z1614,(R u78 Z2359 78),Z3312⟩,⟨Z982,(R (R Z1840 u44 44) u164 164),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3933,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 Z1242 57),Z2051,Z2909⟩,⟨⟨(R u78 Z496 78),Z4130,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1513,Z2257,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z718 78),(R Z1655 u92 92),Z2385,Z3353⟩,⟨(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u116 Z2678 116),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u37 Z1959 37),Z2794⟩,⟨⟨Z336,Z4039,Z336,Z336⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R Z538 u15 15),(R u78 Z1545 78),(R u37 Z2278 37),Z3246⟩,⟨Z820,Z1765,Z2437,Z3471⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R Z2832 u53 53)⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2167,(R u121 Z3040 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1584,Z2335,Z3298⟩,⟨Z955,Z1808,Z2483,Z3519⟩⟩,⟨⟨⟨Z150,Z3914,Z150,Z150⟩,(R u84 Z1219 84),Z2030,Z2875⟩,⟨⟨Z474,Z4112,Z474,Z474⟩,(R u85 Z1475 85),Z2218,(R u121 Z3138 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1630 u64 64) u160 160),Z2366,Z3317⟩,⟨(R u116 (R u84 Z1034 84) 116),Z1845,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3939,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1256 u17 17),Z2055,(R u57 Z2926 57)⟩,⟨⟨Z500,Z4137,Z500,Z500⟩,(R Z1524 u14 14),Z2261,Z3206⟩,⟨(R u78 Z723 78),Z1712,Z2394,Z3385⟩,⟨(R u21 Z1082 21),(R u37 Z1908 37),(R u116 (R u84 Z2683 84) 116),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3670,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1103 85),(R Z1931 u166 166),(R u116 (R Z2694 u114 114) 116)⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z3970 u15 15) u79 79),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u121 Z1277 121),Z2064,(R u121 Z2931 121)⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,(R u78 Z1532 78),Z2266,Z3211⟩,⟨Z797,Z1727,Z2409,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u37 Z1971 37),Z2806⟩,⟨⟨(R Z376 u136 136),Z4048,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1338 u92 92),Z2124,(R u121 Z2976 121)⟩,⟨Z548,Z1557,(R u37 Z2290 37),Z3259⟩,⟨Z900,Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3871,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2011,Z2842⟩,⟨⟨(R Z429 u137 137),Z4072,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1391 u92 92),Z2183,(R Z3101 u92 92)⟩,⟨Z595,(R Z1600 u79 79),(R Z2351 u14 14),Z3304⟩,⟨(R u84 Z967 84),(R Z1815 u97 97),Z2488,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1225 84),Z2042,(R u116 Z2886 116)⟩,⟨⟨(R Z484 u14 14),Z4120,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u85 Z1493 85),Z2250,Z3166⟩,⟨(R (R Z670 u69 69) u79 79),Z1641,(R u78 Z2371 78),Z3323⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1873 37),Z2613,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3694,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u50 Z2766 50)⟩,⟨⟨(R u78 Z287 78),(R (R Z3977 u15 15) u79 79),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1293,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,(R u78 Z1538 78),Z2270,Z3231⟩,⟨(R (R Z801 u14 14) u15 15),(R u50 Z1732 50),Z2416,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R Z1983 u167 167),Z2814⟩,⟨⟨Z402,Z4054,Z402,Z402⟩,Z1352,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨(R Z560 u79 79),Z1566,(R u101 Z2311 101),Z3263⟩,⟨(R u84 Z920 84),(R Z1787 u33 33),Z2462,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u20 20),Z2020,Z2852⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1452 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R Z612 u92 92),Z1606,(R Z2355 u14 14),Z3309⟩,⟨(R u84 Z971 84),Z1825,(R u50 Z2548 50),Z3551⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3929,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1232,Z2048,(R u116 Z2896 116)⟩,⟨⟨(R u78 Z491 78),Z4124,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1504,Z2254,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z710 78),Z1652,(R u78 Z2375 78),Z3328⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1889 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u101 Z1940 101),(R u50 Z2771 50)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4034,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨Z532,(R u78 Z1542 78),Z2274,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z817 78),Z1756,(R Z2432 u79 79),Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u101 Z1988 101),Z2825⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2164,(R u121 Z3037 121)⟩,⟨Z567,(R Z1579 u15 15),Z2329,Z3294⟩,⟨(R (R Z934 u81 81) u114 114),Z1797,Z2476,Z3505⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,Z1216,Z2026,Z2862⟩,⟨⟨Z463,Z4107,Z463,Z463⟩,(R u21 Z1461 21),Z2203,(R Z3129 u53 53)⟩,⟨(R Z616 u92 92),Z1620,Z2361,Z3314⟩,⟨(R u116 (R u84 Z1019 84) 116),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3561⟩⟩,⟨⟨⟨Z180,Z3936,Z180,Z180⟩,(R u57 Z1245 57),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u78 Z497 78),Z4131,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1515,Z2258,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z719 78),Z1656,Z2387,Z3357⟩,⟨(R u21 Z1079 21),Z1905,(R u116 Z2679 116),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u37 Z1960 37),Z2795⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4040,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1331,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨Z541,(R u78 Z1546 78),(R u37 Z2281 37),Z3247⟩,⟨Z821,Z1770,Z2439,Z3472⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z2837⟩,⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1384,Z2168,(R u121 Z3041 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1586,Z2340,Z3299⟩,⟨Z956,Z1810,Z2484,Z3521⟩⟩,⟨⟨⟨Z152,Z3915,Z152,Z152⟩,(R u84 Z1220 84),Z2031,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z475,Z4113,Z475,Z475⟩,(R u85 Z1481 85),Z2219,(R u121 Z3143 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2367,Z3318⟩,⟨(R (R u84 Z1036 84) u92 92),(R u116 Z1850 116),Z2594,Z3604⟩⟩,⟨⟨⟨Z185,(R (R Z3964 u15 15) u79 79),Z185,Z185⟩,(R u121 Z1265 121),Z2056,(R u57 Z2927 57)⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,(R Z1525 u14 14),Z2262,Z3207⟩,⟨Z777,Z1723,Z2399,Z3388⟩,⟨(R u21 Z1083 21),(R u37 Z1910 37),(R u116 Z2690 116),Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
