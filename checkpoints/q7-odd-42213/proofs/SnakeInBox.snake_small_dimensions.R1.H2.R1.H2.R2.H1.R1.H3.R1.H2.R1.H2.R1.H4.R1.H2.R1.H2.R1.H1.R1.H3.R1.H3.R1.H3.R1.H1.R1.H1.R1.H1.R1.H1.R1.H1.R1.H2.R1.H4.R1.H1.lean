import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356540198966) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 17248952497)) (node (lf 10268844169) (lf 846776247694688404) (lf 52232641372183) (lf 139105067180253)) (node (lf 1237015) (lf 1144019321196298414) (lf 123710025195735) (lf 3162391)) (node (lf 123708011454609) (lf 127008023044231) (lf 1876169) (lf 3342701))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 101553901283135817486237712) (lf 2023635)) (node (lf 44531361882121) (lf 105015642742935) (lf 8255152219) (lf 69827176415294)) (node (lf 118209782145171) (lf 1153027620231151792) (lf 53332622934096) (lf 3260711)) (node (lf 99517413499013) (lf 936859236700815496) (lf 13429788193594314162220) (lf 125353990062096))) (node (node (node (lf 2582715319200744800263) (lf 139652204838996) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 16174686383) (lf 8855446076609772716176) (lf 16443547829)) (node (lf 14161191059) (lf 16845889723) (lf 53332555767885) (lf 141304358904001)) (node (lf 84122774184073) (lf 11953940565911115702276) (lf 194620404039779) (lf 3211583)) (node (lf 15503515783) (lf 7315628109) (lf 69826572574767) (lf 136349643374616))) (node (node (node (lf 40133852209157) (lf 136354743648356) (lf 40133852209157) (lf 40133852209157)) (lf 3691405331) (lf 51132995510293) (lf 8389615707)) (node (lf 3556941829) (lf 69823350956087) (lf 139103322218701) (lf 3187075)) (node (lf 414348759649124364) (lf 56630151028807) (lf 56631493189671) (lf 3293515)) (node (lf 1532079) (lf 6375989319) (lf 1144046262788341934) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 62128917192783) (lf 1007667)) (node (lf 7379382255801213173892) (lf 9002857884217955877012) (lf 51682885550102) (lf 9445872513900345131228)) (node (lf 47830433718279) (lf 35738289045536) (lf 140202833862863) (lf 3293463)) (node (lf 123158188531856) (lf 1035945575865442438) (lf 2040009) (lf 3342703))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 132506252353743) (lf 2056371)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 963870385950048390) (lf 1613893) (lf 123710025212065) (lf 3195179)) (node (lf 1026919682631049348) (lf 181425459019852) (lf 139104396091565) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 5704933395) (lf 16712130743)) (node (lf 1677893651) (lf 139100906021045) (lf 6510321741) (lf 141304224686305)) (node (lf 87971199107220) (lf 117111478853765) (lf 55531981545509) (lf 3178821)) (node (lf 1368229) (lf 14027432077) (lf 13503521126143398363182) (lf 1490998))) (node (node (node (lf 9740205143287027277828) (lf 136354877866086) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12148170899) (lf 50583239688212) (lf 17114833147)) (node (lf 99516071190675) (lf 11732417495893935570990) (lf 1135028616763703500) (lf 3260675)) (node (lf 4362346521) (lf 56629748359175) (lf 56631426072614) (lf 3162451)) (node (lf 7315267629) (lf 7449731087) (lf 62129856946257) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 62127843418185) (lf 67076786634802)) (node (lf 112161729912964) (lf 30239992635415) (lf 999917328870719638) (lf 9335178535360133824700)) (node (lf 10256632912558071889926) (lf 106115691323553) (lf 1144037465621479638) (lf 3178789)) (node (lf 55528894275589) (lf 43985364631620) (lf 62129722662989) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 139651399532616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688721) (lf 132506252353741) (lf 9224480056518695862450)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 18143619751945) (lf 55531042054213) (lf 1153045214564942032) (lf 3326251)) (node (lf 56628540137479) (lf 14631420108) (lf 1080994217999302828) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 12953460881) (lf 14430150867) (lf 16577781975)) (node (lf 5704425491) (lf 139100905971885) (lf 8389369941) (lf 141303956119745)) (node (lf 1270064576834265106) (lf 125907840311429) (lf 55531914428452) (lf 3211591)) (node (lf 1351817) (lf 15906611405) (lf 132507192058031) (lf 1753174))) (node (node (node (lf 10268778631) (lf 138554572243056) (lf 10268778631) (lf 10268778631)) (lf 837769598330101906) (lf 1098999269653364884) (lf 17114816699)) (node (lf 117108257235077) (lf 140200686117051) (lf 53332690001999) (lf 3350935)) (node (lf 6510092321) (lf 12027736546106405347334) (lf 1892581) (lf 3293535)) (node (lf 12685025453) (lf 16040730831) (lf 62129789829200) (lf 131953475846196)))) (node (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 53331750363153) (lf 2007251)) (node (lf 113811198713999) (lf 30239925518358) (lf 9076798001593970114710) (lf 69827243532351)) (node (lf 118207768879251) (lf 141300197728433) (lf 1843297) (lf 3326245)) (node (lf 11611185285) (lf 43985364615176) (lf 62129722466349) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 126458065109076) (lf 4764803079) (lf 4764803079)) (lf 11215908654132681342992) (lf 132506252353681) (lf 16980549861)) (node (lf 3422740499) (lf 12685107379) (lf 6510321755) (lf 141304359002305)) (node (lf 13745371906056) (lf 46734412128261) (lf 1153045214564843680) (lf 3309873)) (node (lf 11745419399) (lf 7315529805) (lf 69826572574823) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 138553498501216) (lf 13745036271623) (lf 13745036271623)) (lf 3691421747) (lf 14430134419) (lf 2039929)) (node (lf 5704458261) (lf 1564735) (lf 139103322218715) (lf 9482770506746634698944)) (node (lf 2214813717) (lf 1026932878649892996) (lf 15369543845) (lf 3162443)) (node (lf 483373) (lf 1695823) (lf 140203773452495) (lf 1966192))) (node (node (node (lf 9731907717) (lf 139654889193596) (lf 9731907717) (lf 9731907717)) (lf 3557179412) (lf 1761367) (lf 68727664902236)) (node (lf 954846693886673028) (lf 140200551866551) (lf 69825364418639) (lf 3326217)) (node (lf 53330676293649) (lf 127008023060679) (lf 1892553) (lf 3309923)) (node (lf 15906218149) (lf 13893165199) (lf 16175194349) (lf 109963377180726))))) (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 1433647) (lf 1712209) (lf 9445818464107209818288)) (node (lf 110511187435657) (lf 1098981675319574692) (lf 51682885648454) (lf 141304224653501)) (node (lf 30238247673875) (lf 1581121) (lf 140202833862875) (lf 3211543)) (node (lf 105563922038928) (lf 963883583378350214) (lf 16712081609) (lf 3211631))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 101553901350691461298487312) (lf 2023603)) (node (lf 26940249612297) (lf 855784546461073558) (lf 6376087635) (lf 69826371108926)) (node (lf 118209782145159) (lf 1153027620231151776) (lf 53332622934048) (lf 3309863)) (node (lf 125906229502117) (lf 647245) (lf 13429788191944442740780) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 106114751783057) (lf 1728595) (lf 16443416757)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 68725987057749) (lf 141304358772929)) (node (lf 88520954912905) (lf 117111747322053) (lf 15436906723) (lf 3277119)) (node (lf 127005875364007) (lf 14027432133) (lf 62129856700463) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 138553766936676) (lf 40133852274697) (lf 40133852274697)) (lf 11289668611578937106450) (lf 50583239802948) (lf 8389615675)) (node (lf 5704425477) (lf 69823350956079) (lf 139103053717709) (lf 3195139)) (node (lf 50579279872012) (lf 43435608825863) (lf 61029808136231) (lf 3342667)) (node (lf 12483674284) (lf 7449731143) (lf 1080995317645164718) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 53331750412305) (lf 811091)) (node (lf 9887797121270329483268) (lf 1098981675319459988) (lf 122609976533143) (lf 9445872513900345131196)) (node (lf 47832447000599) (lf 4362469408) (lf 140202699612375) (lf 3326231)) (node (lf 1351717) (lf 1646665) (lf 1117024664420122824) (lf 3252619))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 123709085573265) (lf 1859795)) (node (lf 7674638247921714299016) (lf 1107989974220062870) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 1253401) (lf 46734412161093) (lf 123710025113761) (lf 3244331)) (node (lf 1368103) (lf 1695949) (lf 139104127590605) (lf 1245208))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 6107619411) (lf 17114783975)) (node (lf 29138736029715) (lf 106115557138605) (lf 8389402717) (lf 141304224686273)) (node (lf 84122707067016) (lf 125907571875973) (lf 59930162274341) (lf 3227973)) (node (lf 1368201) (lf 14832738501) (lf 13503584177088541343790) (lf 1572928))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 12550856883) (lf 121510330671253) (lf 16980599003)) (node (lf 117108257235091) (lf 11732696719620923932718) (lf 1826911) (lf 3293443)) (node (lf 6509830169) (lf 56630687948871) (lf 60480052314150) (lf 3342685)) (node (lf 3020201997) (lf 4058707078566841466894) (lf 62129856946225) (lf 123157382692916)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 62128917192781) (lf 2023669)) (node (lf 1216014783430656015) (lf 34638307581975) (lf 1108007568553951382) (lf 9445872510601273245884)) (node (lf 10256777027746147745798) (lf 141300197744817) (lf 1144037465621479630) (lf 3195173)) (node (lf 1315079681447600132) (lf 360328107062231048) (lf 62129722662957) (lf 1179664))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 123709085556881) (lf 16980582645)) (node (lf 1204243) (lf 8254906427) (lf 1810525) (lf 141304359002361)) (node (lf 144128933447761928) (lf 46734143692805) (lf 1013431976714698912) (lf 3178801)) (node (lf 1324087980348203014) (lf 1679437) (lf 1135039063399170220) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 16174817457) (lf 14698586323) (lf 16577781943)) (node (lf 46732801122323) (lf 864795044787683500) (lf 8389369933) (lf 141303419248833)) (node (lf 12483518610) (lf 125908377182341) (lf 59380406452260) (lf 3227975)) (node (lf 1450121) (lf 14832738445) (lf 140203907735759) (lf 1835104))) (node (node (node (lf 110511187370119) (lf 139654083887216) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 1098995421161226388) (lf 16846119099)) (node (lf 117110136316053) (lf 106115691372719) (lf 69825498701911) (lf 3178761)) (node (lf 35736342700049) (lf 12027736550504854511622) (lf 16175128777) (lf 3318163)) (node (lf 15906250925) (lf 14027448463) (lf 62129789829168) (lf 138550545711156)))) (node (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 62127843385361) (lf 2007219)) (node (lf 113259362508934) (lf 34088551759894) (lf 1794139) (lf 69826438225983)) (node (lf 100615582834823) (lf 141300197728417) (lf 53332690051153) (lf 3162407)) (node (lf 15369347237) (lf 114912455614661) (lf 68726792429645) (lf 109960827043856))) (node (node (node (lf 2617434119) (lf 131955623329876) (lf 2617434119) (lf 2617434119)) (lf 11216124826914795126800) (lf 8855378520966094717072) (lf 16980549845)) (node (lf 10134659219) (lf 12685107355) (lf 68725718605909) (lf 141304358969569)) (node (lf 17593863946248) (lf 55531042021381) (lf 1153045214430625952) (lf 3326257)) (node (lf 15503581351) (lf 6241755205) (lf 62129856897103) (lf 125354526933016))) (node (node (node (lf 40133315338247) (lf 139653010145376) (lf 40133315338247) (lf 40133315338247)) (lf 3959857203) (lf 14698569875) (lf 140754200477940)) (node (lf 29138736029701) (lf 35738356244535) (lf 139103053766869) (lf 9482770504547611443392)) (node (lf 6241345557) (lf 1026937276964839556) (lf 9003074083391570215076) (lf 3195211)) (node (lf 163831125229612) (lf 5436465223) (lf 140203773452463) (lf 2031736))) (node (node (lf 10268778629) (lf 29140413874196) (lf 52232641470535) (lf 8389607532)) (node (lf 954862087250813074) (lf 140200551833775) (lf 12913153249393756520526) (lf 3244301)) (node (lf 106113677861009) (lf 118210990497927) (lf 16175112393) (lf 3342691)) (node (lf 12684992653) (lf 16040845519) (lf 17248952557) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (lf 3288719399) (lf 53331750412361) (lf 1007715)) (node (lf 13490069641) (lf 1098981675319574676) (lf 51682885648406) (lf 141304224522429)) (node (lf 47830433718291) (lf 4362584112) (lf 123710025162959) (lf 3227927)) (node (lf 123156108083344) (lf 1035941177416278150) (lf 2040049) (lf 3244399))) (node (node (node (lf 10000375941) (lf 123158724870216) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 123709085573321) (lf 2056419)) (node (lf 44533509398537) (lf 1107989974220161190) (lf 8255168603) (lf 141304358756543)) (node (lf 819738705199775878) (lf 1153027620231053472) (lf 53332622835744) (lf 3326247)) (node (lf 125905692565637) (lf 745549) (lf 139104396091621) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 132504104607919) (lf 5839167571) (lf 17114800375)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 6510321749) (lf 141304224751841)) (node (lf 720660063086346376) (lf 125907840344261) (lf 1876069) (lf 3326271)) (node (lf 127005875298439) (lf 14832771277) (lf 69826438291535) (lf 139648178307096))) (node (node (node (lf 9739988966106397196292) (lf 139653278580836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12282405043) (lf 50583239802900) (lf 8523833435)) (node (lf 5704687637) (lf 69823216705591) (lf 1008927827197329612) (lf 3227907)) (node (lf 1318945) (lf 56630687899719) (lf 60480052543558) (lf 3178833)) (node (lf 1417261) (lf 5302181903) (lf 1144046262788145326) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 62127843434513) (lf 811059)) (node (lf 95117487743109) (lf 1499191) (lf 135804653068439) (lf 9445872513900345000124)) (node (lf 47832446984211) (lf 106115691421857) (lf 140202699579599) (lf 3244315)) (node (lf 29140078338053) (lf 40136939708425) (lf 1941613) (lf 3187075))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (lf 35737416622097) (lf 132505178595473) (lf 1859763)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 16846151899) (lf 9445881521099197104318)) (node (lf 18143619768341) (lf 55530505183301) (lf 141302345490593) (lf 3260715)) (node (lf 30239724199943) (lf 1794253) (lf 139104127590573) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 5839151123) (lf 17114783959)) (node (lf 46730922074131) (lf 139101174472885) (lf 68725718556749) (lf 141304224555201)) (node (lf 87971199107208) (lf 125908377247941) (lf 59380406698052) (lf 3293509)) (node (lf 11879620745) (lf 15906480325) (lf 13503584176538181550126) (lf 1638472))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 12282388627) (lf 1098999269653364932) (lf 16980598971)) (node (lf 117110136283283) (lf 11732696719070832541742) (lf 53332690034775) (lf 3318163)) (node (lf 4362346513) (lf 56630687883271) (lf 16040911047) (lf 3211615)) (node (lf 7315234853) (lf 14027448519) (lf 62129856716849) (lf 125356405981236)))) (node (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 53331750395921) (lf 2056437)) (node (lf 96216999387271) (lf 34088551858214) (lf 1108003719927611542) (lf 2089087)) (node (lf 10256777044238822162438) (lf 141300197744801) (lf 1144037465621446862) (lf 3227941)) (node (lf 1315106069726666756) (lf 40136872591368) (lf 68727060930637) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 123159530176596) (lf 1543577607) (lf 1543577607)) (lf 62126769446957) (lf 132506252353737) (lf 16712114389)) (node (lf 1543675923) (lf 549473243359494170) (lf 53332555817045) (lf 141304359002353)) (node (lf 144128933447761928) (lf 55530236715013) (lf 1153045214564941984) (lf 3211569)) (node (lf 1324114368627269638) (lf 5436448837) (lf 1135037413527748780) (lf 116558433779736))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855301943827497320592) (lf 14295916691) (lf 16577650871)) (node (lf 1677893637) (lf 1135012671898730668) (lf 105181121531399715726983244) (lf 9482770506747171700960)) (node (lf 14631002258) (lf 1026937276964864197) (lf 15906676933) (lf 3293511)) (node (lf 96768164659336) (lf 15906480269) (lf 140203907735727) (lf 1867876))) (node (node (node (lf 13490004103) (lf 138555109113976) (lf 13490004103) (lf 13490004103)) (lf 29140480991253) (lf 9003002017000365523092) (lf 2072701)) (node (lf 117110136283269) (lf 140200686117047) (lf 69825498701903) (lf 3211529)) (node (lf 53328528744465) (lf 118211393167559) (lf 1974503) (lf 3342687)) (node (lf 12684992677) (lf 14966972615) (lf 62129789599792) (lf 139650057355316)))) (node (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 62128917192721) (lf 2056439)) (node (lf 113261375774854) (lf 105015642841239) (lf 6376104027) (lf 69827176546398)) (node (lf 118207768879239) (lf 141300197630113) (lf 53332690051105) (lf 3211559)) (node (lf 12148056197) (lf 14027399367) (lf 68726792429613) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (lf 12953460911) (lf 8855446076609906966672) (lf 16980549813)) (node (lf 10403094675) (lf 16845873339) (lf 6241869909) (lf 141304358969537)) (node (lf 17593863929864) (lf 11953868503918762827780) (lf 1859683) (lf 3227955)) (node (lf 12282290311) (lf 7315497029) (lf 62129856897071) (lf 126454038577176))) (node (node (node (lf 40133852209159) (lf 126459138850916) (lf 40133852209159) (lf 40133852209159)) (lf 3557187603) (lf 1744981) (lf 2056315)) (node (lf 46730922074117) (lf 69823350956091) (lf 123709890928845) (lf 9482761497348356702400)) (node (lf 6241394709) (lf 1630279) (lf 1892455) (lf 3244363)) (node (lf 1433773) (lf 6376005711) (lf 140203773255855) (lf 2064508))) (node (node (lf 110511187370117) (lf 3557064724) (lf 52232641470487) (lf 8389607516)) (node (lf 954862087049461892) (lf 864796144299327662) (lf 12913288357932669026382) (lf 3293453)) (node (lf 123705863905425) (lf 127008023109831) (lf 1974501) (lf 3178861)) (node (lf 15906349229) (lf 14966972559) (lf 16175177937) (lf 117659958689846))))) (node (node (node (node (node (lf 141838207991812) (lf 136351656640566) (lf 141838207991812) (lf 141838207991812)) (lf 4228259887) (lf 62127843434569) (lf 1007699)) (node (lf 13490135177) (lf 1098977826827436180) (lf 47834259308566) (lf 139104127525053)) (node (lf 30238247673863) (lf 4362584096) (lf 140202833862871) (lf 3277079)) (node (lf 123158188531864) (lf 1035945575462789254) (lf 1974473) (lf 3285391))) (node (node (node (lf 11074117765) (lf 125357748158536) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 114912858284177) (lf 2056403)) (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 6376087579) (lf 9445881521099734106334)) (node (lf 963853893275631750) (lf 1153027620096835744) (lf 53332488618016) (lf 3162411)) (node (lf 125906229436549) (lf 745551) (lf 139104396091597) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 12953460909) (lf 6107603027) (lf 16712130775)) (node (lf 1220629) (lf 139101174472891) (lf 68725987057741) (lf 141304224751809)) (node (lf 720660063086346376) (lf 125908377215173) (lf 59930162520101) (lf 3350935)) (node (lf 1035927981531652230) (lf 15906513101) (lf 69826438291503) (lf 1474612))) (node (node (node (lf 9740205138888510980100) (lf 131956831289446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550840499) (lf 46734747664404) (lf 8523833403)) (node (lf 46732801122309) (lf 69823216672815) (lf 1135030266232520908) (lf 3252619)) (node (lf 2214797329) (lf 47833655336967) (lf 60480052543526) (lf 3211601)) (node (lf 3288703013) (lf 7449862223) (lf 1974385) (lf 116560312827956)))) (node (node (node (node (lf 9798992004) (lf 116561118134336) (lf 9798992004) (lf 9798992004)) (lf 7449468967) (lf 53331750395977) (lf 679987)) (node (lf 112709673787525) (lf 34638307680295) (lf 1108007568553951430) (lf 9445872513899808129212)) (node (lf 47832446984199) (lf 141300197744829) (lf 1008928926708973774) (lf 3277083)) (node (lf 55528894341157) (lf 44535120453641) (lf 68727060930661) (lf 3219847))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 123709085556937) (lf 1728691)) (node (lf 7674638256168252850312) (lf 1531963) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 13745439023113) (lf 42336097181701) (lf 123709890896033) (lf 3309867)) (node (lf 56628540203047) (lf 1794255) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 132504104607917) (lf 12470404365078758055954) (lf 17114783927)) (node (lf 3556941843) (lf 139101174472877) (lf 6241820749) (lf 141303956250849)) (node (lf 87971199090824) (lf 117111747289221) (lf 59380406698020) (lf 3342661)) (node (lf 1450149) (lf 13758931085) (lf 140203907735783) (lf 1736788))) (node (node (node (lf 110510650499207) (lf 136355548954736) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 990909030104334484) (lf 17114816731)) (node (lf 99516071190661) (lf 106115691405495) (lf 69825498701915) (lf 3326211)) (node (lf 6509830161) (lf 12027664488512367419398) (lf 9076870067985174806694) (lf 3277151)) (node (lf 11879686309) (lf 14966989007) (lf 62129722499121) (lf 126455917625396)))) (node (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 62128917192777) (lf 2007267)) (node (lf 113809185431687) (lf 34088551858198) (lf 1108007568553853078) (lf 69827243663455)) (node (lf 100615582834835) (lf 106115557105825) (lf 1144036915530088654) (lf 3309861)) (node (lf 12148121765) (lf 43985364631560) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 125358553464916) (lf 2617319431) (lf 2617319431)) (lf 62126769446929) (lf 123709085524113) (lf 16712114357)) (node (lf 1812127763) (lf 12819341499) (lf 68725987057755) (lf 141304359002337)) (node (lf 17593863946260) (lf 55531042086981) (lf 9445746397716005126304) (lf 3244337)) (node (lf 12282355879) (lf 6241787981) (lf 1957999) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 14698602707) (lf 9372063017957162926262)) (node (lf 3556974613) (lf 1135011022429913260) (lf 123709890978005) (lf 9482770506747171700928)) (node (lf 14631256219) (lf 954875284611965060) (lf 15906676901) (lf 3342663)) (node (lf 385069) (lf 8707854109071898083468) (lf 132507191861423) (lf 1884262))) (node (node (node (lf 84122371432581) (lf 139654620758136) (lf 84122371432581) (lf 84122371432581)) (lf 3557179428) (lf 1098999269653250196) (lf 68727732019293)) (node (lf 810731505810817156) (lf 140200686117039) (lf 69825364451415) (lf 3293449)) (node (lf 53330676293657) (lf 113812943986823) (lf 2040039) (lf 3162467)) (node (lf 11611185293) (lf 16040714439) (lf 62129655382064) (lf 105565330604086)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 101553310987325458780586000) (lf 2023651)) (node (lf 26939175837705) (lf 100617327796375) (lf 6241869907) (lf 69827176546366)) (node (lf 118209782161559) (lf 869299194305052832) (lf 53332689952801) (lf 3227943)) (node (lf 15369412773) (lf 114912455614601) (lf 13429734148748914294828) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 11879702673) (lf 8855446076609906933904) (lf 16443547861)) (node (lf 12013707411) (lf 12819325083) (lf 8389369947) (lf 141304358904033)) (node (lf 88520954929301) (lf 11953940561512800755716) (lf 6913040483) (lf 3309875)) (node (lf 15503646887) (lf 5167947789) (lf 69826572574799) (lf 131951596797976))) (node (node (node (lf 13745036271621) (lf 131956697071716) (lf 13745036271621) (lf 13745036271621)) (lf 3959873587) (lf 51132995624981) (lf 8523849851)) (node (lf 46732801155093) (lf 35738356211759) (lf 139103322218709) (lf 3162371)) (node (lf 17593931038732) (lf 47834058006599) (lf 61029808365607) (lf 3260747)) (node (lf 1532077) (lf 7449747535) (lf 1144046262788341966) (lf 2080894))) (node (node (lf 13490004101) (lf 103915996881045) (lf 47834326425623) (lf 8389492828)) (node (lf 954862087250813060) (lf 1144019871287689390) (lf 12913288357382577635406) (lf 3293455)) (node (lf 123708011454617) (lf 118211393151111) (lf 2040037) (lf 3309933)) (node (lf 15906218125) (lf 16040714383) (lf 132507057660081) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaaa43dc3650905 0xa2a151c2a30c46 0xa9a140c2810c36 0x197c35042ab84ca) (w 0x21fe222848490fb 0x220633c860708c5 0x220e17882f703c5 0x14ea442c6070d41)) (q (w 0x185434748878d86 0x37c13c468f8d26 0x123a444c2590d27 0x652445c64d0a1a) (w 0x1b7c370888d8e22 0x42c09b488f800e 0x224e2dc869e9123 0xec404880970155))) (q (q (w 0x188431386a6812f 0x16940168358912b 0x19ac344846d08e2 0x54a44bc4530c76) (w 0x182414b4899817a 0x227630784849137 0x11be23b861908dd 0x18ec344862708e1)) (q (w 0x227e12c829688ef 0x18ec450c6690d11 0x229622284649147 0x3a453c64d0925) (w 0x125a454c0e901de 0xdd4248c4910c42 0x184c14244978a0a 0x3d41a484729157)))) (q (q (q (w 0x22be06b8278915b 0x1e1c39048b18c1e 0x18cc35988a08e43 0x22ce30e86889143) (w 0x1a3245ac53f0ac9 0x11c245bc6690d72 0x1acc40e48b981e6 0x1b1c40f48bb8d7a)) (q (w 0x1d6a45dc8bb10f2 0x5fc3e948bd8f1e 0x1a32460c14d117f 0x18f445b48c38cd2) (w 0x1b0c29a48c5859a 0x19a4168868c918f 0x230440948c98d6e 0x232e0bf87ca9183))) (q (q (w 0x152460c14d1182 0x182c24148cd86f6 0x21dc35c881a919f 0x1fe245dc8bb10ea) (w 0x1542468c8070b12 0x16243e648d38c16 0x205246bc7db11ab 0x236e40d88d98afe)) (q (w 0x125246ec5810f75 0x197c34e48df86f2 0x238e319865a91c3 0x120c472c6070d39) (w 0x23a61a1846c91cf 0x1a2a475c65f0d3d 0x190c45c48ed8cd2 0x23be17086a09173))))) (q (q (q (q (w 0x1adc46148f18cbe 0x23d60cb81e291e7 0x78a381c7030225 0x96413d48f7848e) (w 0x844106829491f3 0x8461a1846e841b 0xbb247dc253064d 0x23f6304825b0d3a)) (q (w 0x23fe41080f30fc9 0x1a2a376c6ed0e11 0x20f2384c61b0c52 0x1f9a480c6330c76) (w 0x3cc42049038c76 0x18f448149058fea 0x1fc4079883a9207 0x1cbc3b98760920f))) (q (q (w 0x196a484c1db0752 0x6f4154490b8c8e 0x243e324865a921b 0x244607682690509) (w 0x239a489c0ed001d 0xc821f2c3e507d2 0xdec00743e984a6 0x245616c82a691cf)) (q (w 0x18f448bc2cd0d19 0x76c37887309233 0x246e30c84948e63 0xa9a48ec45108e1) (w 0x248617a891f8c9e 0xc82491c1bd0545 0x249616681971106 0x1542493c26d054d)))) (q (q (q (w 0x19b40f149298c1a 0x1c163c587049257 0xa12496c5b90d45 0x1bc4385492f84ca) (w 0x24c60f781e28e17 0x3a499c5a70d1d 0x6dc151493584da 0x24e617c81e2926f)) (q (w 0x24ee3f5817f0fc5 0x24f641a817f101d 0x24fe421817f1021 0x1a824a0c52d0d19) (w 0x18bc15449438cca 0x19ac25849458c42 0x25262708530928f 0x119a4a5c64f0551))) (q (q (w 0x1cbc0ed494d8c1e 0x253e322865a8e5f 0x254631d84df11e5 0xec24a9c9350551) (w 0x186c34449558796 0x2566442848492af 0x4744adc119001d 0xaa24afc7d112bb)) (q (w 0x45c00749618caa 0x14924b2c11b12c7 0x2594405496789e6 0x25ae265867c92d3) (w 0x19fa489c0f51225 0x12ac318496d8b1e 0x25be041814c8957 0x19f24b8c4b30cf9)))))) (q (q (q (q (q (w 0xb8414a49738cbe 0x203c35e884092eb 0x19ce339863092ef 0x1e0a4bcc60f04f1) (w 0x17244bdc3a9117a 0x25fe30488ee92fb 0x1b924c0c6690d4d 0xb440f149838f16)) (q (w 0x260c3ae49858592 0x9da4c1c3a9000e 0x1e2c3ae498784b2 0x262e302854e9313) (w 0x18c24c6c4f30905 0x9be0f1826f0cda 0xa524c7c60d0529 0x1bc4377499184b2))) (q (q (w 0x1bc613480c48ddf 0x118c4c9c60b0a99 0x265e1358630932b 0x120a4ccc26b03c5) (w 0x197c33c499b888a 0x267e1708990933b 0x13144d0c0e508c9 0x269631b87c69347)) (q (w 0x269e40a83311019 0x20124d4c1770a45 0x149a4d5c8010b1e 0x19c40f149ad882e) (w 0x13cc0858488935f 0x26ce2cb867a9363 0x4ea4dac5eb0cf5 0x107429249b78202)))) (q (q (q (w 0x26ee19884629373 0x1b9c395c72b03b5 0x1a4dec0070dca 0x1192372c6e70dca) (w 0x1b9e26186790c0e 0x20aa4dfc41d0a4d 0x19ca4e0c8270b1e 0xcc43f6467388ae)) (q (w 0x1cc43c449c38fca 0x271e0808136938b 0x272640083310ff1 0xa9a4e5c3bd0cf1) (w 0xa0a0e1c1c31332 0x6ec0f149cd84ca 0x27462c78678939f 0x37c4e9c60904f1))) (q (q (w 0x96413c49d58cfa 0x2766198846893af 0x26b24edc4170721 0x217a4eec1770986) (w 0x18142a649df93b2 0x1d763ae83a893c3 0x19f24f1c2c503c5 0x279e23189e58c0e)) (q (w 0xe424f4c1771359 0x77c17e49eb8662 0x27be0fa828493db 0x26b24f8c0df04f5) (w 0x10743cd49f3898a 0x182435049f5882e 0x27e6260846293ef 0x1b7e37086df000d))))) (q (q (q (q (w 0x121a370c4c508c9 0x131429149fb8216 0x27fe32f89d093fb 0x280626180df1149) (w 0x4da501c4eb0a45 0x19a43544a05818e 0x2826030813c940f 0x11c2505c2590531)) (q (w 0xec2506c0c70966 0x3a507c4e309b6 0x183c14c4a1188aa 0x183c2434a13890e) (w 0x285e0858a12942b 0x19f250cc0db0279 0x287613c8a1b8c12 0xa9a50fc259115d))) (q (q (w 0xd4c2374a2184ae 0x115413686309447 0x289e2798522944b 0x27ca514c1bf0fed) (w 0x39413c4a2b82e2 0x28be4b987de945b 0x124a518c9c50b91 0x22f43b64a3388a2)) (q (w 0x13fe27f88bd8752 0x53a51ac07b001d 0x181c2414a37810e 0x1f642c787d49473) (w 0x28f620b87d89477 0x105c2904a3f8f9a 0x290e27987de9483 0xb524f1c2cb13c5)))) (q (q (q (w 0x132c4d641f583ea 0x5bc2914a4582e2 0xca42374a478996 0x292e22884729493) (w 0x2292526c1690615 0x29460728a4f89a2 0x121c529c60b0ac9 0xc8c12189e294ab)) (q (w 0x3645274a57864a 0x1a2c2ab828294b3 0x18dc32d861d0c46 0x297605d80f894b7) (w 0xc8c193824d1105 0x18a40f7828294bf 0xe5a530c1f30d16 0x16e434e4a638836))) (q (q (w 0x299e268846494cb 0xbfa534c6350cb5 0x49a535c1dd03be 0x78a536c00b0012) (w 0x14142474a6f8bb6 0x115c280848e94e3 0x29d622c849494e7 0x119a53bc6550242)) (q (w 0x3a53cc33111a6 0x7bc1404a7b8242 0x141c35541ef864e 0x119a53ec65505ea) (w 0x14fc2b34a7f934e 0x2a0e268867c9503 0x14c1544a858cbe 0x13a42984a8780a2))))))) (q (q (q (q (q (q (w 0x17142e389089513 0x2a3630585689517 0x2a02547c0470299 0x841434a918b72) (w 0xc92549c0ef029e 0x18142b24a95848a 0x2a66217853a952f 0x10a429c4a9b89c2)) (q (w 0x10a42828538953b 0x2a862c7867a953f 0x16dc551c35d0add 0x2a9e16c887c954b) (w 0x522554c58f0aa5 0x7d2555c14d003e 0x7d61438285056e 0xa12556c2170649))) (q (q (w 0x93c0f14aaf8c52 0xc8c19382ef05e6 0x2ace54684869563 0x15a255ac3650911) (w 0xbbc0f14ab786ba 0x193c17a82a49573 0x7c01082809577 0x29f63618a7c957b)) (q (w 0x20aa55fc5a50d15 0x121a560c84906ca 0x8644984ac386ca 0xc9c142828b04ce) (w 0x24c607984728517 0xa1a562c41b0731 0x24c230bc6170c5a 0x1aa2563c64308a2)))) (q (q (q (w 0xf1c29d4ac9843a 0x1bbe37780069597 0x1242566c5010921 0x9144f14acf8a0e) (w 0x2b4e0e282a895a3 0xc9c19282f313c5 0x2b5e1b2856a95ab 0x24e256cc2b705fd)) (q (w 0x69c143493985f6 0x16dc35441a78c82 0x2b7611082a495b7 0x193c33482fb0d52) (w 0xaac10f82a895bf 0x19b40f18ae184ca 0x2b8456c4ae38c3a 0x27bc1434ae58556))) (q (q (w 0x2b9e28388a693df 0x2ba600580090251 0x2bae0d582d90545 0x1ac2576c5b90be5) (w 0x85c1514aef8b6e 0x2bc620d85f6842f 0x15a2579c9390555 0x2bde1b28af58a7e)) (q (w 0x2b961328ae50509 0xaaa579c64f15e5 0x261257cc2f50c9e 0x243a57dc26515be) (w 0x163c3ec4afd8da2 0x3400480f895ff 0x2c0e02782a49603 0x26ba582c4df08e1))))) (q (q (q (q (w 0x13ac29a4b07843a 0xb3c16381e29613 0x2c360728a669617 0x85e17982170649) (w 0x1a9a587c02308e5 0x15543444b118ada 0x1aac2ea89ae9627 0x26243a54b158d5e)) (q (w 0x2c5e19f89898752 0x2ac258cc58f0b2a 0xc9a568cad515a2 0x156a56ac2cb049e) (w 0xc8a312c6890c4a 0x1aba145c2cd0516 0x218a356c6ad0c3a 0x2732357c82f0662))) (q (q (w 0x188c4554b1b8c6e 0x232631e88c89157 0x1892498c6431261 0xb4453046258c72) (w 0x70e32981c294c3 0x23f21f2c4f907c9 0x1bac00348fd84b2 0x1b8e37180068dd7)) (q (w 0x76a003c6e9000d 0x1ca40ed46e98e4e 0x76e39681da8e4f 0x98a394c73d04c5) (w 0x1d641d442638e7e 0x1cf63ad83a88e5b 0xea239fc75f0751 0x1d8c1d447598ec2)))) (q (q (q (w 0x113e3b4844e8753 0x15023adc77b0a81 0x1ddc2a0475f8ef2 0x1c063c687008a83) (w 0x1ba238dc78d0e35 0x1e3439646e98f1a 0x113e3c6844e8e5b 0x1c4a2a0c78d0a81)) (q (w 0x1e3c37147138f1e 0x1c9e3c787268dc7 0x1c5239ec78f0e79 0x1e2c38f47158f16) (w 0x1d2e3c5874a8e3f 0x1ca23a9c78b0ea5 0x1e1c00347298f16 0x76e3c381da800f))) (q (q (w 0x1bda39fc7870e7d 0x1dcc37e46f78ee6 0x1bfe3b986fe8dfb 0x1d523a6c7730e99) (w 0x1dcc3b847558ee6 0x1bae3b986ea8ec3 0x1d123acc7730eb1 0x1d1c38c47458e8e)) (q (w 0x1c963a387248e33 0x1cea37cc7470df1 0x18f4530473b8e8e 0x70e0e182a28e8f) (w 0x25a3b1c3ad112d 0x183413d40978012 0x19fc2c6855a8ed3 0x11cc259862b0ee3)))))) (q (q (q (q (q (w 0xec23b9c63f08de 0xd2400747778a12 0x97412d89bc8ef3 0x1dde28187768ef7) (w 0x16c43c3c1fd0d19 0x11bc1e686270f17 0x137c23b863b08e2 0x1e3e10c82548f1b)) (q (w 0x19c44f782d50509 0x9a414348978c52 0x24e448f4a61833e 0x2c7e0728466963b) (w 0x2c8611b858f15e1 0x15440f483bd1211 0xd943f74b238a9e 0x89417e4b258fca))) (q (q (w 0x2c9e33489810d56 0x122422683670dc9 0x16e43f74b29890a 0xcc44184b2b8fe2) (w 0x8dc1844b2d90ca 0x2cc608d800e965f 0x994599c19d050d 0x225a59bc63d166b)) (q (w 0x6f400748978c2a 0x1a2259dc9451673 0x10a4298478b8f16 0x284445c4b3d8a12) (w 0x11b41e6878a9423 0x18ec4518669167f 0x7c45834b4189be 0x90c1268ab8960f)))) (q (q (q (w 0xc9255cc3270646 0x2c2c1218b4385e6 0xca423a4b459572 0x2d262db869e968f) (w 0x29a5a5c257052d 0xa0a5a6c2190446 0x1d2419e4b4f8056 0x153c302867896a3)) (q (w 0x1124223898296a7 0x2d5e06c846896ab 0x2d5a5acc4170731 0x7e42d84b5b898a) (w 0x1a2c346828307a2 0x9e25aec61d0c46 0x7cc4954b5f929a 0x29a2495c68f0d1a))) (q (q (w 0x19a43554b618c8e 0x93412181e296c7 0x2d9e08186e496cb 0xea24a1c4ef1285) (w 0x17c25b4c4090826 0x189c24a4b6b8b22 0x2dbe06a813c96db 0x4545b8c0070e0d)) (q (w 0x1d643bf85a296e7 0x2dd613082968eff 0x12d42314b778206 0x2dee277852296f3) (w 0x19345b14b7d896a 0x1f2417a87de96ff 0x2e0e1e885b09703 0xa5a5c2c50b0761))))) (q (q (q (q (w 0x19b43464b878c1e 0x2dee25c8b7a9713 0xe825c5c3cf0121 0xf44346437786ee) (w 0x2e3e1ba888a971b 0x1baa5c8c4e311d1 0x16e42b24b938192 0x182414a4b958a7e)) (q (w 0x2e6635c8b62972f 0x2e6e3a2866705d1 0x2d9a5cec4130a4d 0x130c2934b67820e) (w 0x2e8632f8aa0973f 0xbae17581db0e85 0x19f25d1c0c708e1 0x19343584ba58cc6))) (q (q (w 0x22b632188ac974f 0x1a7a5d4c12314f5 0x1a8a5d5c2070412 0x23b25d6c2070412) (w 0x1df42d04baf8d72 0x2e5c5d545a18e5a 0x1d925cbc207040a 0x108621087658e5a)) (q (w 0x2ec63288379091d 0x2ece19e86ef0e9d 0x1ad44c04bb58032 0x2ee62e78980976f) (w 0xbd419082cb1629 0x1cec1d44bbb8d82 0x81c102829a8e77 0x2efe29f8610977b)))) (q (q (q (w 0x2f062cd83371329 0x2a025e1c03d0ad1 0x153a5e2c209040a 0xcdc5aa4bc78a7e) (w 0x15925e4c46508d2 0x2f361f08bcb87ce 0x2f3e31e82cd125d 0x1cda5e1c03b1785)) (q (w 0x14fc2a64bd18dca 0x2f56202875c97a7 0x2f5e31e82cd1399 0x20243fb86cb1009) (w 0xeec1e0855297b3 0x1d7406486e497b7 0x2f7e174869e97bb 0x2f8614486290d19))) (q (q (w 0x1a825f1c63d059a 0x20625f2c2dd0cce 0x21ca5f3c6b50d72 0x2f9e5f3881f0d96) (w 0x21c440e86c110f1 0xf042a64be797ce 0x2f8631e8be097d3 0x11d25f5c53f1785)) (q (w 0x16343444bed88a2 0x14941ef869c97df 0x167433d4bf189ea 0x2fd616e830697e7) (w 0x19dc2a3c5470c21 0x2fde4f0867a8cef 0x2fca5fcc02f001d 0x19fa5fdc59d1316)))))))) (q (q (q (q (q (q (q (w 0x173c36e4bfd83d2 0x237a5ffc6ab0d62 0x19541554c0188a2 0x301616c86a09807) (w 0x1242603c0530931 0x62c2a94c0989d6 0x30261ae8c089817 0x139a606c6670d3d)) (q (w 0x30462398c0f8796 0x23b2609c5d31301 0x305631e82d10b52 0x220260bc6b51185) (w 0x305260cc3b50772 0x93c58a4c1b8d6a 0x1b0432782f51776 0xbb63a182ec9777))) (q (q (w 0x307632a8ba90925 0x19541bd81230929 0x308649c86aa983f 0x308e33486b5182a) (w 0x118a612c4510931 0x25fc14b4c27888e 0x1b044418b1492ff 0x30ae19a83949853)) (q (w 0x2ec2616c25f052d 0xd742484bb188a2 0x11cc1e58358985f 0x2c0768c3188e2) (w 0x30d61ee85229867 0x78c4c285a90d15 0x123c0288124986f 0xca41ca4c398926)))) (q (q (q (w 0x11c44aa84729877 0x13d4277875892ab 0x13d4277875c987b 0x2de62238b78987f) (w 0x17da620c6b311d9 0x12cc2914c438b1e 0x311e1fb86b0988b 0x149a624c4c30a45)) (q (w 0x132c2914c4b882a 0x93c12281e2989b 0x305660a8882848b 0x1262627c629050d) (w 0x2022628c10106ba 0x163c4ca4c538986 0xdd41d84c558986 0x316622888ac98af))) (q (q (w 0x11ca4bfc2e112fd 0x2d3c1424c5b81da 0x317611285e2969f 0x31025bfcb7f1302) (w 0x1141d04c5f971a 0x318e2dc87d698c3 0x31961bd81230921 0x228a633c459001d)) (q (w 0x1492634c5a709c6 0x31ae202839107c2 0xc22636c0d914cd 0xd845e54c6f978a) (w 0xcb42cd854c9797 0x31ce1e6835898e3 0xdba5e6cbcd0a49 0x30d42934c75807e))))) (q (q (q (q (w 0xb7c0d78294986b 0x31e60d8829898ef 0x1cbc39586eb16ce 0xf7c1ed856498f7) (w 0x3a5e6cbcd18fb 0x172a63fc06d00f2 0x8cc1854c818f06 0x32160db82a49907)) (q (w 0x64a643c50b091d 0x3742344c8983da 0xfdc1c24c8b8676 0xec2647c56d191b) (w 0x324e26e8c9189ae 0x325600387070221 0x325e0ba84190a49 0xc1a64cc17113f9))) (q (q (w 0x4041514c9b85c2 0x14e264fc1ab193b 0x16e44704ca1884a 0x238e36288e29947) (w 0x17ca652c6bb129d 0x3bc0a74ca78b1e 0xb2c0f74ca980fa 0xa2a0f7c6c31106)) (q (w 0x32ae366828b8c7a 0x2502656c64f140d 0x1b2434449418a52 0x32c626f846e995f) (w 0x2d0a659c5a50d11 0x2ac41638b0b048a 0x2ac619889e6848b 0x2fda569c65315a5)))) (q (q (q (w 0xcc41ca4cb58b1e 0x14140248384996f 0x253a65cc493092a 0x11c0a5494f8d7a) (w 0x47c2494cbb8552 0x32fe35c8a06997b 0x1492122c6cb0489 0x1b1c32d4cc1882e)) (q (w 0x251424a4cc38c66 0x1cc0074cc5823e 0x33261fa8384998f 0x333624a8ccb8926) (w 0x1592667c64708b2 0x52a668c5bb06c2 0x220c1914cd38202 0x53266bcad519ab))) (q (q (w 0x1140a74cd9823a 0x1d2419f4cdb8292 0x190c1424cdd8dbe 0x2a36546887a99bf) (w 0xb6408082a30356 0xd9443e8ce1956a 0x2b761128adc99c7 0x2d5a672c4510929)) (q (w 0x7b42d04b578662 0x41408486ee8b43 0x1d741d48b2919cf 0x7ce0f9832099d3) (w 0xd7c1f2c3e507d5 0xeac27243eb8b7e 0x33b6228846c99d7 0x1ab43558add135d)))))) (q (q (q (q (q (w 0xcc42a84cef9272 0x33ce35e86aa99e3 0x2b1267ac34708d9 0x137c3474ac580c6) (w 0x298e0318a6299ef 0x148a5a2c1811689 0xc2a67cc4b709da 0x10d429c4bfd97fa)) (q (w 0x1274251846499f7 0x33fe092849299fb 0x3406236802d08e1 0x5ac2934d038c6a) (w 0xa141348bf89a0b 0x35c09b4d078502 0x1a7a685c16b1a13 0x13cc64c49b5936a))) (q (q (w 0x343e21a85309a1b 0x1a9a688c19f0501 0x34563258d138b9e 0x345e28284250a65) (w 0xe8268cc5090d59 0x15c1ca4d1b8696 0x29863208a609a3b 0x52a68fc6510929)) (q (w 0x194446f4d21810e 0x348e1a3847291bf 0x18e433482cf0d15 0x1c540ca4d258b5a) (w 0x2c1631d8b049a4f 0x1252694c42b0a71 0x124a695c49307ea 0xfd42894d2d8c8e)))) (q (q (q (w 0x11ca697c493092a 0x11c2698c4710796 0xdf44454c119822 0x34d62868d2c9a67) (w 0x159269bc6370509 0x1442494d398b6e 0xf342d84d3b891e 0x191c2288d3a9a7b)) (q (w 0x350602784949a7f 0x350e2d285a706b1 0x1aaa6a2c0630275 0x191462ec6a718ba) (w 0x23c627988f09a8f 0x9e40c580c70ee5 0x31c13c477384ee 0x348e31f8d229a93))) (q (q (w 0x2e46228863b1721 0x34ea659c6391965 0x1a3a6a5c61d0c4e 0x5fc29a4acb9596) (w 0x5a41834d4d8d9a 0x35462dc88ea9a9f 0x3126a9c34708dd 0x464074826908b2)) (q (w 0x355e0b6830a9aab 0x251a6acc2190c05 0x1b3448b49478a02 0x2afe31c8abe922f) (w 0x12c26adc2e10609 0x1ab26aec5030cde 0x1a226afc3ef07e2 0xf1c2368d618c4e))))) (q (q (q (q (w 0xa5a6b1c63b0786 0x359e12c8d6585c2 0x35a611b841b0be9 0xc1a6b5c4571a75) (w 0xfbc1d04d6d82e2 0x47424880731adf 0x35ce1c2848e9ae3 0x34c427383af0952)) (q (w 0x35de079891c9aeb 0x124a6bcc34719d9 0x19a453e4d7b88ae 0x46c039814c9afb) (w 0x32ee08d8cba9aff 0x1a226c0c6550559 0x18e433485a50d6a 0x361610785ca9b07))) (q (q (w 0x196a6c3c1ab0ad1 0x2fba6c4c6330d66 0xa8a5f7c54d0966 0x18ec2364d8b85ea) (w 0x1adc4514d8d89be 0x6fc1544d8f89be 0x3cc32182869b23 0x8c016814a9b27)) (q (w 0x365e15b868e9b2b 0x195402380491989 0x36661d68512808f 0x9e26cdc6551465) (w 0x7cc4764d9d84ae 0x994320828683e7 0x3686043814c9b3f 0x367a609c5091825)))) (q (q (q (w 0x227414c4d9f833e 0x124c1c08c669b47 0x26f26d2c6510922 0x31dc14c82db016a) (w 0x99c1414da7852a 0x8f447b4da9833e 0x36ae32982a491ef 0xd6a6d6c445090d)) (q (w 0xea26d7c02d08d6 0x30026d8c3c1093a 0x194c4cb4c018ca2 0xb941738908932f) (w 0x15a410781b29b67 0x163c2a64db58aca 0x19e41dd83909b6f 0x1eaa6dcc5950822))) (q (q (w 0x39c3774dbb82ee 0x130c4f34dbd81a6 0x37060ff80ac9b7f 0x1bc622a80ed0de1) (w 0x251e26c8457128d 0x370e212842f0761 0xa5a656c9391959 0x371e0858dc5913a)) (q (w 0x1a240fe82b703c5 0x1bbc6d84dc98d1a 0x19f413c867b002e 0x740ea4db184ee) (w 0x7c0ea401d804e 0x1dec13c40278056 0x35e631f8d788ef7 0x321e3268457190d))))))) (q (q (q (q (q (q (w 0x32526e5c65f12d5 0x9f412c825d0036 0x12426e6c46104f2 0x13744744dcf823e) (w 0x349e693872a91d3 0x178a6e8c1ed0cfd 0x9da6e9c22707fe 0xfc2434dd19ba2)) (q (w 0x25626eac10f0532 0x69a6ebc2e109e6 0xbcc6424dd981de 0x377625989729bb7) (w 0x377e32180f51665 0x373a486c1231219 0x3bc59b4de18a0e 0x379617989369bc7))) (q (q (w 0xb0c0de80c3024d 0x1d4c3c24de7854a 0x239647284849bd3 0x35da6f5c0470299) (w 0xa1a6f6c63d09be 0x16c43454def8c5e 0x11446914df189c2 0x173c3258a069a47)) (q (w 0x8dc0bc830a9be7 0x37de1de83909beb 0x1ab26fcc6371215 0x12626fdc5b709d6) (w 0xc926fec6b10c4e 0x13cc34e4dff82fe 0x132c2934e018cbe 0x381620c85269c07)))) (q (q (q (w 0x36a632082c51b51 0x2a52703c1670279 0x335c56a89e31106 0x335e4bd85ca952b) (w 0x17c2704c0710289 0xd1c23a4e0b8b6e 0x9ac1524e0d8c7e 0x2e762608b9c9c1f)) (q (w 0x2c2a708c17b0649 0x21c0a34e138baa 0x38561f7853a828f 0x26a270bc6650c21) (w 0x181c4c649a989e6 0x32fa70ccbf107b6 0x242a70dc64f05ea 0x1ec0a74e1d8c66))) (q (q (w 0x2b2e2708aca9c3f 0x1aaa710c4511609 0xf2c6d74e238cba 0x31063198c409b5f) (w 0x34b248ec6351239 0x1ae46924d2d88a2 0x37ce35a8df29a4b 0x35da6c4c6451b11)) (q (w 0x1afc59e4d778c86 0x34d62288d34967b 0x358a67ac63f19e9 0x19146794d63878a) (w 0x245e31e891699e7 0x1d8a486c6551219 0x19a444b476389b6 0x30ce3218c32912f))))) (q (q (q (q (w 0x33125e0c4cd1781 0x346674cc58caa 0x317e3348c5e999f 0x2d02492c6b91249) (w 0x184c5ae4b418d6e 0x308e3278c2296bb 0x2a525bfc64d16fd 0x1b0460a4a958d82)) (q (w 0x2d163668b44982b 0x2fea61bc63d186d 0x13e41f54bfb83ce 0x33be3278cee87d7) (w 0x10fa5ffc64b17fd 0x3fa21fc4410756 0x145207dc0fb0016 0x30ca07fc511075e))) (q (q (w 0x1acc62f444188aa 0x14562668c188a23 0xfaa60cc4f310f5 0x1d400743eb880e) (w 0x29d605d8a749867 0xea262fc19717ad 0x2e4a712c4b50982 0xf542d84b9381aa)) (q (w 0x389e0c8827a87ab 0x18c2714c6b71301 0xf343474e2b8a86 0x113408284869c5b) (w 0x1cba718c3651c5f 0x96c34e86eb0b82 0x152c13d860904ba 0x2f4411d4e338b26)))) (q (q (q (w 0x81c4c785669c6b 0x15641ac498f8412 0x190c4988d31005e 0x1c40074e3781e6) (w 0x38ee1b285649c73 0x42c09c4e3d8a7e 0x19a432786309c7f 0x16a4168868e9c83)) (q (w 0x391627083b09c87 0x182c2324e4789b2 0x392e01b81b29c93 0x16c2726c1050909) (w 0x2407e4e4f878e 0xdac4c14e51801a 0x21fc24181051ca7 0x1cf43b684fc9cab))) (q (q (w 0x39662c8854c9caf 0x11c272dc60b065a 0x98414c4e5d9226 0x83c2e64e5f821a) (w 0x266c1ee83969cc3 0x3a40a4499b86be 0x5fc0a74e638232 0x278c0dd8d749ccb)) (q (w 0x52c18b8ae903aa 0x24321814f1a02 0xb34132862300f6 0x22b4079819d0502) (w 0x149a456cddf0c5e 0x132c20c8d7582de 0x39a611081d49ccf 0x19fa735ca430fa1)))))) (q (q (q (q (q (w 0x33043ec4e6d8996 0x39c673585229cdf 0x2a82739c1b903a9 0x39cc0f1498b9316) (w 0x9a4007807111ee 0xa0414382cb058a 0x39ce45680f30c86 0x1f743ea8aff16a5)) (q (w 0x161c45c84b30316 0x11cc698819f06b2 0x39cc45682850c5e 0x39c257fc64301e6) (w 0x16c408e8aff175e 0x1c42c381650296 0x3c1ac84b319b6 0x9a469884731172))) (q (q (w 0x3cc32182850c5e 0x65c0cf87d3115a 0x10743ec4aff9ce6 0x39aa738c5270f26) (w 0x189c31084eb0d56 0x1214265884c9ceb 0x12cc45c84431cea 0x31344264e779ce2)) (q (w 0x38dc2218e75090a 0x1f4c08e8e770b0e 0xc340bd8165059a 0x52c080814f0636) (w 0x3cc7398aff03a2 0x11042c38e7095ff 0x2bfc508800f0966 0x7440a7816502f6)))) (q (q (q (w 0x22b43e98e73033e 0x5bc3c948ad81e6 0x192c537856e9423 0x107420c882a94df) (w 0x385670a853495ff 0x38de32685070931 0x39c624f84a30a41 0x39ce102820f0be9)) (q (w 0x2aea73ac5030761 0x7a43bf4e77837e 0x320a73cc5f10bea 0xec0894c8382e6) (w 0x1102089c297052a 0x1242530c0ed14c2 0x124273dc04f00a6 0x29ca73ec0450092))) (q (q (w 0x1a7273fc65106f2 0x1a7a740c66509ee 0x1d5c1b84e839136 0x13dc27c89089d0b) (w 0x1a4e12d86929d0f 0x10ae219842b0761 0x3a2629283b70a45 0x2422745c4a90a1d)) (q (w 0x4042424e8d880a 0x1bac39181b49d1f 0x3a4e25485129d23 0x3a5637587230365) (w 0x3a5e21082331211 0x78a74cc4171045 0x18a433682a9036e 0x1b7c3794e9b8c3a))))) (q (q (q (q (w 0x1bac38b4e9d80ce 0x3a86040814c9d3f 0x3a8e395871f0365 0x1a8a752c4170be9) (w 0x1c40a64ea789e6 0x2594755c00f1d53 0x3abe29f8cf09d5b 0xfa2758c1711899)) (q (w 0x305616686b9182a 0x2c5a759c4a90761 0xb9c4c84eb5882e 0x4842494eb7835e) (w 0x38b275cc4590caa 0x19ac2724e2d8796 0x32fa75dc68b0d1e 0x1fc0074e139c26))) (q (q (w 0x255e31489569d7b 0x233275fc17f0a75 0x233608e8e7b1cfa 0x18bc310811f054d) (w 0x366e08f8d9a9d83 0x9dc13c8017111d 0x2d9404680a69d87 0xf742f84ec580ee)) (q (w 0x120a763c5bf0d3a 0xb4a764c4f906be 0x9da765c1dd03c2 0x13b43ae4ecd831e) (w 0x8242e44ecf89e2 0x2c740db89989da3 0x39450e49998546 0x24e43584ed389a2)))) (q (q (q (w 0x3b5e19589829dab 0x293c23180e301a2 0x3b661b3835f088a 0x11ba6c8c6531b21) (w 0xe8276dc34901e2 0x3b761a4846f003e 0x3b7e12c810b052d 0xdc2770c1bf0add)) (q (w 0xaa2771c75d0ea6 0x2ec0a74ee5823e 0x186424c4ee7829a 0x329e2dc8ca69dd3) (w 0x15aa775c0df0271 0x165c4844c2f985e 0x3bbe3068e3a9ddb 0x3992778c69b0535))) (q (q (w 0x3c40a74ef381e2 0x3bde0798a369deb 0x1aa277cc1810a75 0x42c6d14efb8c96) (w 0x3a163778e849dfb 0x3bfe14c860f13f5 0x1212780c44d0c21 0x192c65f4f03821a)) (q (w 0x3c1e075800e9e0b 0x2a3a784c17b0299 0x3ac0a54a8f809e 0x47c0a64f0b8232) (w 0xb405e800e9e1b 0x3c3e1ee8982805b 0xa52788c2d91df5 0x2e1c4fd4f1393ee))))))))) (q (q (q (q (q (q (q (q (w 0x11446c64f158216 0x18ec2288d009e2f 0x25142494f1989be 0x3c7613282a49e37) (w 0xa8a78fc0170325 0x221443d4f21823e 0x3c9630d82a49e47 0x1c0a793cd3b1ae5)) (q (w 0x40415647038dc6 0xd945464f2985b2 0xdb40878ab2951b 0x64c38a872a9567) (w 0x184c31182829e57 0x327616c8c9c9e5b 0xe126a0c0531a81 0x197c33d4f2f80a6))) (q (q (w 0x3cce2c78bc69e63 0x354279ac4f31981 0x1bac3914f3785c2 0x9f279dcdb51e73) (w 0x182c71d4f3d8316 0x13cc2904f3f90f6 0x37c5af4f41882e 0x18bc6ef83589e87)) (q (w 0x164c2c889089e8b 0x3d26035814c9e8f 0xe127a5c44308c9 0xcc4233404d809a) (w 0x3d3e0658c7a9e9b 0x2ac27a8c103026d 0x13cc6714f538986 0x3d560d58a8099c7)))) (q (q (q (w 0x32262a88c890a99 0x1a727abc25b04ed 0x2d7a7acc4f50b8a 0x3d7606f8f5b8662) (w 0x309a7afc4f71305 0x120a7b0c3310976 0x3d8e1b2844b09ee 0x108a7b2c25d16e5)) (q (w 0xeec29347658eca 0x149a7b3c40f0732 0x2fa6207832d17d2 0x8ec030805d17a1) (w 0x3da616e8c0c97a3 0x19e27b5c20f0e61 0x22927b6c661093a 0x2da27b7c87f025a))) (q (q (w 0x3dc62918525096e 0x36da7b9c6630cf5 0xc127bac53f0662 0x7a42f84f77846a) (w 0xc1a7bdc5f51ef3 0x13042934f7d82ee 0xe401b8efe8983 0x1c9c38e4eff8216)) (q (w 0x3e0664180669eff 0x165433c83b70be1 0xf741f083909f07 0x3dfe7bf81b49f0b) (w 0x3e1e17182dd0e5d 0x11ba7c4ca971125 0xf8c1d44f8b8046 0x3e3e30285669f1b))))) (q (q (q (q (w 0x312a7c8c5b914ca 0x43c3724c4b898e 0x2ace0d88ab29f27 0x3e5610582130acd) (w 0x44a7cbc0f10295 0x15c61d4b7196e2 0x3e660c581d49877 0x234a7cdc4030741)) (q (w 0x183c4d148d38662 0x12f439e4f9d945a 0xf9c1ee85f49f3f 0x3e8e0b98b2e9f43) (w 0x2d8a7d2c10f0ddd 0xdb42434fa78d6e 0x18427d4cce70dde 0xf8c4704fab8942))) (q (q (w 0x3ebe0b980669f5b 0x4f25dcc6531771 0x198433e4fb182d2 0x3e27dac4bb1f67) (w 0x3ede5e78bd70056 0x1be47dcc16700cd 0xcc419d8eff0752 0x224471f8cfd0776)) (q (w 0x27ec1f0846508ce 0x3eee085887f088a 0x1ac27dec2e10d3d 0xe3466e4e0b9c16) (w 0xe3458b4fbf802a 0x121c09c83e1002a 0x3f0e00a813c9f83 0xeec43f8cfd1f81)))) (q (q (q (w 0x3f16222846508ce 0x3f1e74185630535 0x21b27e4c2370bed 0x3f2e15486530c9e) (w 0xea2131c6eb04c5 0x4146738cdd06be 0x63c13e4fcd8212 0x1a8c2508f8c9f9f)) (q (w 0x12863758f870d42 0x37c19d8fcf19ce 0x3e3608481050776 0x4e409b80391f5d) (w 0x3ebe37c8ce7090e 0x4e409b80391f71 0xea437c8ce7090e 0x33f423283bb09f2))) (q (q (w 0x37c23383310676 0x2efc1b84fb9888a 0x1d7437787530172 0x238432f83e30752) (w 0x19a465940b9807a 0xccc1af8982977f 0xb3436683269fa3 0x128637784a09fa7)) (q (w 0x24b27eac5fb0db5 0xa9a7ebcf9115d6 0x301630e865d180a 0xbce17782f303c5) (w 0x16346054fd9854e 0x260a5f0c68f17c2 0x302e07184bd099e 0x21e47edc2651295)))))) (q (q (q (q (q (w 0x5f43c94fdd9012 0xf6c1f185f09fbf 0x3f8e19583a89fc3 0x32527f2c6650751) (w 0x3fa605a8fe781c6 0xab23afc75f0c21 0xf042d14feb8c9e 0x133425d875c9fdb)) (q (w 0x119c1dd8cdc9fdf 0x3f8c2314ff188ca 0x1f745df87d89fc7 0x3b663308ed8977f) (w 0x21e43fa8bcf1015 0x193c49c8b629fe7 0x32cc34488050b5a 0x21527fac6390cd2))) (q (q (w 0x18927fbc6b70d6a 0xcfa2d2c5a51e7a 0xd9c7e84625872e 0x19ac1d84ff98656) (w 0x1f245dc87d69ff7 0x1b2c4094bb98d6a 0xef42fb4ffd8d92 0x1dfa7ffcb690752)) (q (w 0xbd45cc5001877a 0x200440a8b998c9e 0x4016366885aa007 0x401e35c86b71025) (w 0x40168039005103d 0x3bea803c10d090d 0xbd43554efb8b9e 0x44424350098c9e)))) (q (q (q (w 0x1c1d4870707c2 0x34c07384451b7a 0x1a5c2dc875e800f 0x27bc4b28af28ebf) (w 0x21e43208265034e 0x1fcc3e188631012 0x1f8c33490089b7b 0x302a805c7f50fc2)) (q (w 0x1ae4805500d81a2 0x38a2805c7f50fc6 0x2dd2807c64b0bb6 0x441cc4b75821a) (w 0x207c0bf828aa023 0xa2e80287c510b6 0x404e0bf81ef0645 0xec280ac15d060d))) (q (q (w 0xa2c3fa50178bb2 0x406612f86108517 0x5c41d483b50a4d 0x184280dc0190dde) (w 0x2d464a501d851e 0xc9410e89e2a03f 0x4086361817f2026 0x1eaa80cc6632031)) (q (w 0x40843565023917e 0x1b4c56841ef83de 0x40860808ac295a3 0x3b52812c2df0e5d) (w 0x36cc72b502795ba 0x40ae8068466a053 0x1a2421a842f0b61 0x1adc33488c90a62))))) (q (q (q (q (w 0x2b744c2502d8c7a 0x19a44f782851daa 0x1ffc42d82650c9e 0x193c610502f8c7a) (w 0x308635b86691192 0x1192818c5d513c5 0x40ce3d5844501b2 0x40d636186c110a9)) (q (w 0x38c068836d0dc9 0x2f04232875d090e 0x37c3e35037888a 0x11143d584652073) (w 0x40f606f8464a077 0x1f6481fc5870f99 0x410e3ee8f532083 0x410c822c96d0fb9))) (q (q (w 0x408c54a87d8a087 0x2292823d0450256 0x410c8235049818e 0x9646ea5043a066) (w 0x412e07287c6a08f 0x1f7c3e588a52086 0x40c68188320a087 0xc9c826c2cb1105)) (q (w 0x278c66a504f864a 0x3356827823d048e 0x3ad62938b9d1d69 0x3352827c57d0fa9) (w 0x3643d550518d86 0x40e681c87aaa0a7 0xc8c19382471105 0x18a42c68e0aa0ab)))) (q (q (q (w 0xa1c2ad830f0c46 0x67c3208d110c2e 0x59428f8cd50faa 0x118c19480191d6a) (w 0x13ac22284f109da 0x5fc0f74e0b818e 0xca43b841ef8d86 0x67c320861708c6)) (q (w 0x1114705885110b2 0x7be27580c703de 0x412c0f7904f0fb1 0x1dc20f7d0432066) (w 0x1dc60cf86410c2e 0x7be45281ef0fbd 0x2c5632789391629 0x23da0f7c1ef0f95))) (q (q (w 0xa04142892504ce 0x23da492c63d059a 0x23dc1924e0b858e 0x415416782c71106) (w 0x415649d90438d72 0x229282bd0491249 0x415c3e3905981ca 0x394145505783de)) (q (w 0x37c282dc12b018e 0x23dc4958da90cda 0x3f4c47d823d0e8e 0x23da3a3c63d059a) (w 0x37c6193832305de 0xb1c58588f71685 0x416c2324b439be2 0x111481990571486))))))) (q (q (q (q (q (q (w 0x24ba0f7c7cb03de 0x2c9a7e9c63d15f6 0x379a82bc62304ce 0x193c4cc81e304d6) (w 0x1b940878bbc9bcf 0x416e16f8b750612 0x41765d28bfd0e5d 0x2f0c6da505fa0b6)) (q (w 0x418e2a58194a0c3 0x3b3c13b8dd10e2a 0x19fc33e83bd0c12 0xc2c1038306a0cb) (w 0x19fc404505da0ba 0x6482f87dca0cf 0x5c4452844508c6 0x13c476787590f92))) (q (q (w 0x200282fc1ef09da 0x19fa3b8c8090ee2 0x41a62228463077a 0x41a44318581105d) (w 0x417c835c3370656 0x1f6282fc44508c6 0x25b4820506d8b0e 0x367c3ee87d51376)) (q (w 0x2294063844520be 0x41be3048276a0bf 0x417c3e390650fb9 0x229422284630032) (w 0x41964fd87aaa0bf 0x417c72b83e10f92 0x129433e5071888a 0x41c63ee9071094b)))) (q (q (q (w 0x25b44e485871009 0x229406387710a8a 0x1dc622284630652 0x4174839c1650291) (w 0x40405a810f0dd6 0x6406383e1090e 0x4176452844508c6 0x1dc482e8fb51cad)) (q (w 0x41c43ee905f03de 0x111483584628ee3 0xf8483247718ee2 0x15c4401505d888a) (w 0x20041f083e70aca 0x181413b854b1cae 0x419c33e8fb50c12 0x1dc4231905f0fc2))) (q (q (w 0x152c7615065888a 0x96433f8dd104ee 0x118c23280d3208e 0x1dc483287c7088a) (w 0x79c1825065a0d2 0x6d2833c2771d86 0x3943f950698ac2 0x11143b8846520ca)) (q (w 0x41962c387be8ee3 0x21542ba903710a5 0x15e481b8866a0d7 0x344c41450718b0e) (w 0x20ac35f9037112e 0xf84240906b20e2 0x26ec82f830309d6 0x2294063896d088a))))) (q (q (q (q (w 0x344e3b8864f03de 0x2bd4414858710cd 0x4046c8894b0356 0x26ec1328d13090e) (w 0x252e3b8896d088a 0x252c418858710e5 0x1f5422289bb12da 0x1dc445280c71b3e)) (q (w 0x37c3f544a5894a 0x129481d47eb8f72 0x344e837867c9297 0x1fc281bc67f0a96) (w 0x15144e1858712da 0x12943e35037a06e 0xd43a68624a077 0xf740ca84870e2e))) (q (q (w 0x395c6e8827707c2 0x19f47da80070c12 0x40dc81d867f077a 0x64252894b0256) (w 0x417c22288a508c6 0x1e3ee8771051a 0x176c2ec8e451b91 0x19a43258e2916c6)) (q (w 0x16ac1d844a58d6e 0x62c591830a8c4b 0x95c306825f050e 0x34482d901b1baa) (w 0x31c003863d02e2 0x13b427888a50032 0x7bc23183371d9e 0x121a3b8c7c9088a)))) (q (q (q (w 0xed40878b1706ce 0x5c406885272036 0x20140b88eb49297 0x1dc44a588010afa) (w 0x13b445284630032 0x1dc60f7844509e2 0x21c51b852f0741 0x15143e987cd205a)) (q (w 0x1f32297c35d018e 0x252e24381011a42 0x1f7c06384450a5e 0xca43b8800709d6) (w 0x14be45290330662 0x118a3b8c53f0aa1 0xa1a297c4450a5e 0x2c8e0cf863d20ae))) (q (q (w 0x2c8c30b86830ab5 0x1f5431e819f1a22 0x31c27587df0606 0x14bc23284630652) (w 0x7be00381ef088a 0x14be334864f204d 0xa144f789851cd6 0x13ac23c88a5018e)) (q (w 0x3f4a30bc2650c7a 0x4124146902f0d6e 0x118c6908b2c8d07 0x25a482484451b3e) (w 0xa3430b8de30d06 0x1c275903303de 0x7be19b87d4800f 0x185e3e6857b0fb1)))))) (q (q (q (q (q (w 0x1114003904b08c9 0x1a0e2db86ac800f 0x1f5a591cbb90fb1 0x16043e64bb98af2) (w 0x406e46287ca9d6b 0x395a813c4c5000d 0x12743e484cf20ba 0x1f32816d027000e)) (q (w 0x28dc0a280571336 0xa4c5978bbe9337 0x1f5c45a856b0faa 0xb24593864b090e) (w 0x1f2c31e86b711e6 0x5940bf8fdf0fba 0x414440e4bbf888a 0x4044cd501ba036))) (q (q (w 0x266e22283e1090e 0x2c9c1d886211ab9 0x14dc1e382c902a6 0x18f435b86890d1a) (w 0x266c07487dd0cd2 0x1f4c5df901b0606 0x395c1ec83e107ce 0x13ac3e484d1099e)) (q (w 0x409c003849d0966 0x409c3e9499ba05a 0x6ac2b587d6977f 0x36b408082a91b22) (w 0x127472b83e107ce 0x9943278007099a 0x406e49c8c849b5b 0x36b64cd90271b59)))) (q (q (q (w 0x2efc6d68c210fb9 0x266c27580070966 0x46c491499b8f8e 0x90412581e29247) (w 0x308613990388497 0x36b67dd810b1f89 0x1adc3e590090f91 0x1f2a7ddc7dd0cd2)) (q (w 0x1f243ee90279732 0x40be116830aa05b 0x57c0f5877b0116 0x1b9437d870d02a2) (w 0x5a4349827d0036 0x121c0848105205a 0x1eac2338e5707c2 0x146424e84eb088a))) (q (q (w 0x13444cd80e5177e 0x205a37dc007099e 0x13ac7dd470d8ae2 0x3eee5df800709a2) (w 0x159416c8b2f1645 0x1adc1f083e716c6 0x1f7472b8fdf0c9e 0x59428c84eb0f92)) (q (w 0x12747dd8a2d0c1a 0x13444cd86fb177e 0x14d237dc007099e 0x1f5a591c8090d6e) (w 0x121c2b281011b22 0x2c8c72b83e107ce 0x1bec51682570c1a 0x13ac22284d1099e))))) (q (q (q (q (w 0x266c003849d0966 0x1842003cbbf0a32 0x96451646fba0d2 0x1e4cd80071647) (w 0x266e320819f1399 0x36d2003c0070fbd 0x40443f4bbf8a7e 0x40b682187ca9f77)) (q (w 0x40ce0808af90f95 0x6401e8f6f1929 0x2d423184830a46 0x1314222887f114a) (w 0x91c6f34f6f800e 0x379e17a8321047a 0x21fa81bc0e7203d 0x3dbc81dc7ab0216))) (q (q (w 0x384c1904f6f800e 0x412632782f504a6 0x1a9a825c71d177d 0xe241fa905b87ee) (w 0x31c8398522a0bb 0xfec287505f914a 0x2662834cb63140e 0x40482f49999272)) (q (w 0x3dbc82fc4c510fe 0x65c4e64f6f800e 0x120c01e9036a0d7 0x41ce06c87aea0e3) (w 0x21fc3e490330f8d 0x40ce003903b000e 0xe22828c17f20a1 0x14ac1d080510af2)))) (q (q (q (w 0x31c0a4452b8a12 0x1f2c45f88a520eb 0x216283bc87f0202 0x12cc462905109a2) (w 0x41e62ed8a06a0a3 0x40cc83b90510f95 0x1f92828c0071ede 0x28dc33e84831db2)) (q (w 0x134422288a5018e 0x24ec3f190550fe6 0x3dbc003903320a2 0xf406c901e8fe7) (w 0x118c49dc0190906 0x1c43f88a5088a 0x266446487dc9db3 0x21fc08084d10f92))) (q (q (w 0x1c76c84b30fa6 0x1c81d87c71ede 0x11940958fe89db3 0x81414a4fe9888a) (w 0x1cac7f482df060a 0x19847e88cdd0b3a 0x19fc33e83bd0c12 0x2e9405a80e30dca)) (q (w 0x120c01e846508c6 0x1f5a1dec87f088a 0x13441de4cdd8aea 0x1f344dd87d4877b) (w 0x407e2b8886a9fd3 0xd94819c5710fad 0x11143e68fe920a3 0x119424180c71a42)))))))) (q (q (q (q (q (q (q (w 0x3b64222887f0202 0x2bdc4354fe9800e 0x3f7441781ab037e 0x36f609588091b7a) (w 0x36f435b8fd30f91 0x1f4c43f81011a42 0x1c7b787f3077a 0x2ce47ee4dbd9db2)) (q (w 0xd742414fdd9012 0x6e40ea821b00aa 0x9fc4c2800f00e2 0x3bc7ee863d11e6) (w 0x21fc0808dbd01d2 0x3fa43e984b3088a 0x3dbc3f98ed9077a 0x3f448154055800e))) (q (q (w 0x1f3426784bd06be 0x3fe26dec4451a42 0x161c7e8c7cd097a 0xe842c08e4e9fbb) (w 0x8ac0ea4e4f810e 0x3f4283bc5f720ab 0x119c1948fdd1c9e 0x23243448dbd018e)) (q (w 0x1f74334863d0d6e 0x434087848306ba 0x1f4c02a887f0202 0x1fcc76c83bd088a) (w 0x3fa425980071ede 0xd7c7fc902a80ab 0x1f1a1dec4bd088a 0x15c4428405580aa)))) (q (q (q (w 0x161c21e47f390a6 0x2e0448f443d8742 0x3674464c1010f96 0x1c43f80e50f92) (w 0x36f6003903b00aa 0x120c01e80df206d 0x1c43f84451c9f 0x40bc0334ed980aa)) (q (w 0x1bac7e786f50e5e 0x4f400d8fbf0dc6 0xef40b4825b04fa 0x407c3574f6f945a) (w 0x3f462b887d49f7f 0xeec3d581051edd 0xf476c846508ce 0x36f443f84450906))) (q (q (w 0x1c81d800700aa 0x3b6607280549b7b 0x37327b7c4e1202d 0x11947eec03d0256) (w 0x21fc241844508ce 0x111476c8dbd000e 0x2c2a003c7df00aa 0x364202acdf1042e)) (q (w 0x8bc184421784ca 0x8dc1854dbd85be 0x3b6610581b49be3 0xea272fce5f16ea) (w 0x2df47448ce707b6 0x13cc09680dd0a4a 0x2634279887f0f56 0x153a7f4c445000e))))) (q (q (q (q (w 0x3fa437050178b1a 0x29643d54fe9888a 0x40ae05d800ea03f 0x1ee43e190231955) (w 0x1ec2817c0c701b2 0x1f22817d02f01b2 0x1f745e790379122 0x1d1a83dc1652046)) (q (w 0x1ee43e187478d9a 0x1ffc5e78858a0fb 0x41fc65587dca0ff 0x32ae83d907d1b5a) (w 0x1b34757903f16b9 0x3f643e987d50fae 0x266c0c580bb042e 0x9945eb8c5f1f6e))) (q (q (w 0x1f7481b82cd08ba 0x1f726d6c1652046 0x36b4757c7d30e8e 0x3fa480f902f1956) (w 0x1bea655c7c70f96 0xa5c14c869905ce 0x36b60d58f908df7 0x18f41668aaf1231)) (q (w 0x3fa602b81d4955f 0x3aba80fca85000d 0x407c00384f3117e 0x40343778fe29d5f) (w 0x3abe7578caa9fc7 0x3f8e07180d11fc5 0x3abe3e38eaf0f95 0x3abc655905f117d)))) (q (q (q (w 0x40bc7dd8148a05f 0x3aaa7ddccab1d5e 0x752755c87f0202 0x23dc0dcc1b900e2) (w 0x3a40778eaaa06f 0x3abc655902f1f76 0x6a2655c7c70f96 0x118a755c1d50afa)) (q (w 0x1d5419c8371077a 0x1c74391873d0dc6 0x158c107803f036a 0x11142438e830536) (w 0x119c0088394877b 0xccc76b4eaf8666 0x119c20890109daf 0x1e2419c83710b92))) (q (q (w 0x1c9439e86e30eaa 0x83c0da871d0e46 0x3c4c33283e30ac6 0xb84477810d0d46) (w 0x21fc2228483007a 0xcec7d74339800e 0x1bba477c44508c2 0x3f027ddc0cd01ba)) (q (w 0xcc47e248ef91de 0x40462c088009f83 0x22941dd88ef0751 0x1c27c84f708ce) (w 0x414c2338fc1088a 0x23be65584450f56 0x3f0a7e0d0110ff1 0xeec1d48faf02d2)))))) (q (q (q (q (q (w 0x3ebe45284671dae 0x3eba7e1cd9f0fa9 0x1eac082810901b2 0x13dc655844511de) (w 0xef2477c00709f2 0xb845ba84f909ee 0x15c43dd43bd800e 0x170434f4faf8f7a)) (q (w 0x1f5c4b18216a05f 0x121c01a839492c7 0xdb44b1505f86ce 0x252e59b894b0066) (w 0x403482f87dd0f92 0x1c27c844508c2 0x1f224b1d01f11de 0x118c7e1c3311f86))) (q (q (w 0xea2806c44512c6 0x367c4a586ef03de 0x40343ee87c9088a 0x258c231801901a2) (w 0x1c27c84f7088a 0x34820f7d01f11de 0x252e59b87cd12ca 0x119c7e187dd0f92)) (q (w 0x23bc222901f03de 0x261410c81d483df 0x266c0388923037a 0x1f743ea800f033e) (w 0x6ca4b1c0ef01d2 0x18142b5889305c6 0x200c1b28db50b72 0xcc2be88050ae2)))) (q (q (q (w 0xcc44b189c9001e 0x119c07780e90716 0x2cba019c445018e 0x5947ef87d905b2) (w 0x3c6bf85871246 0x258e3e487d30f9a 0x1d643918a4f0066 0x3bc45284670776)) (q (w 0x11140f780c701d2 0x13e427b84f31956 0x119a0f7c8ef000e 0x2dd42228ed71fc6) (w 0x43c655800705c2 0x3f8e69088269b6b 0x1f640b28b2f1fbd 0x161c043814d201b))) (q (q (w 0x4046da87d30f9a 0x23bc0f782e1077a 0x32ac27984f709f2 0xf47f341ef800e) (w 0x111443f80b50906 0x119a1dec1ef0256 0x23be22283bd1f86 0x293c0198f9f0e39)) (q (w 0x119c45283bb1d92 0x23bc0038445018e 0x34843fc40339956 0x2e2477cfe31b3e) (w 0x34844e440b98976 0x293c4a587dc949f 0x23bc2a2833b0172 0xeec22284830202))))) (q (q (q (q (w 0x11141de88a508ce 0xcc00381ef10fe 0x3bc68689628173 0x32ac01980b901d2) (w 0x85c3de4033800e 0x2d460540b98f5e 0x21fc01e846708c6 0x1c2228ec90906)) (q (w 0x98c3ad8e16877b 0xccc1988ff919ce 0xd9405c83bd020a 0x120c01e810117ca) (w 0x32ac0f7887f088a 0x119a05cc033000e 0x98e019844520a6 0x98c43f84451275))) (q (q (w 0x24dc4c243bd83de 0x547d887aa91df 0x1bd47c08fb09277 0xf437184a1192a) (w 0x24ea250c4450906 0x22941dd84a10066 0x7bc43f80b9077a 0x2e613180071956)) (q (w 0x21fc05c81050f55 0x7bc19c81ef0066 0x2c7a019c7c71956 0x9da05cc033088a) (w 0x17ac18241ef83da 0x19ec4d98f870d3e 0x3b4418242638cbe 0x10a429b43398d3e)))) (q (q (q (w 0x17cc21143bd8d92 0xd40b6869b072e 0x7ac243815f060a 0x3fe40a881ed03ce) (w 0x97412d81951dae 0xcc2228a2d04fa 0x1cf43b3846109e6 0xea438c873f0e1e)) (q (w 0x1c27c84f70776 0x20720a8c3310666 0x40ca0afc6d30d92 0x1b3402a81011586) (w 0x5443ea87cb117e 0x1f7427984450662 0xc120a8c00709a2 0x3e1c74381eb9756))) (q (q (w 0x96c00d8b171f9e 0x1f2c516827d0c12 0x13443ee81511a9a 0x12cc23083bb0eb2) (w 0x13e427b84eb0066 0xcc82c80b9000e 0x1f2400384f30fa6 0x7b400d906282a3)) (q (w 0x17ca211c67b04fa 0x40f43d544a18b82 0x229600d827c8e1f 0xcc7dc8fc519ce) (w 0x13dc1dd83a908c2 0x2e43d5800709f2 0x1c3a49dc1510173 0xcc0a8893b088a))))))) (q (q (q (q (q (q (w 0x39c3728fee82a3 0x1c3e233846301a6 0x11847f787150845 0x23841f1870f0cbe) (w 0x25cc2228483007a 0x544019800710fe 0x1c3e01e8c948847 0x111443f8e4f08cd)) (q (w 0x373249dc1510066 0xf41dd84bd1f9a 0x111424183310666 0x252e019815110fe) (w 0x3e3408288a51fe1 0x373401e8461088a 0x1c4a58963807a 0x21fc22284830066))) (q (q (w 0x1c3453f494b82a2 0x15467490228e1b 0x3efc38686cd097a 0xe2c1998ec906ca) (w 0x40428c83bb08c2 0x3a1202ac4450906 0x205419d8e331fc2 0x1ec408288170ae2)) (q (w 0x120c01e8033000e 0x2e6a386c87f088a 0x3e4453283a90416 0x1c386892d06d6) (w 0x120c49d83bb08c2 0xba2386c151088a 0x199c527c7270e82 0x1a743518bad03d2)))) (q (q (q (w 0xf6c1f18fe10bea 0x12f48208fd71dc6 0x120c01e894b00aa 0x1c222887f0202) (w 0x24ec1dd842302a2 0x252e0ca827a80ab 0x15d40b2852510a5 0x15e44294a7f848a)) (q (w 0x3f742414b17904a 0x544019844510fe 0x33a47d74b9b9276 0x3b241b287f3096a) (w 0xccc19884450906 0x258c24147f38776 0x29fa4b1c87f088a 0x205c435886707b6))) (q (q (w 0x3e541744a7f9dc6 0x27c4306825b13ee 0x1d148328e550036 0x15e453f836b1c4a) (w 0x1f4c25a87cd007a 0x258c43f84450906 0x15400387f30846 0x54449d83bb1736)) (q (w 0x2c2c36a44238066 0x8ac49b8325063e 0x1a8c2fa816505b2 0x3b8c1ed83e30a4a) (w 0x108c2f3870d1fae 0x19644b187d3096a 0xf408083bb0d2a 0x1fcc43f84450906))))) (q (q (q (q (w 0x24ec02a8b9b0066 0x1563e4800702a2 0x40f40a8907110fd 0xcc02a844508ca) (w 0x1844766875a80ab 0x82c34c82e50e4e 0xa6414b871d0e4a 0x111424083650df6)) (q (w 0xedc1c8415184b2 0x1bbc76b83a9076f 0x5442438eaf021a 0xcc02a8445208e) (w 0x54600384f909ee 0x1d54308856106e1 0xa6414b87230d32 0x108e27c84810df6))) (q (q (w 0x9ec1dd801b1305 0x121c08680e508ce 0x13dc27c81510846 0x1c222904704b2) (w 0x2c7a003c0550066 0x4ac003887f1b9a 0x1540198445208e 0x1c05c903a800f)) (q (w 0xcc22289a100aa 0x1560e8814e800f 0x1f6a05cc2fb1b91 0x3f645724151800e) (w 0x278a211c26513de 0x13ac57746d59bb6 0x1c362618a268df7 0x20c23adc5770fad)))) (q (q (q (w 0x46c07c47f38b12 0x7d207cc0bb0012 0x1b5243fc285130a 0x1acc46146d584ca) (w 0x24ee26184649187 0x1ab24b1c1791c09 0x289e36082532062 0x32ca53fc3b90721)) (q (w 0x16e454b4aef8d92 0x2e6e0bf8746963f 0x26ea605c169026d 0x32563e6844509a2) (w 0x1f72655c3651729 0x27844e84c95992a 0x343603d8e389967 0x32546dac57f0fa9))) (q (q (w 0x32560a8858902a2 0xeb41e385170a61 0x37363c586890756 0x1f341b28b950fb1) (w 0x385e0b889ac9c0b 0x149a712ca2b10bd 0x16e47004e3382e2 0x36de29f8db69c9f)) (q (w 0x3a72ac5b91c75 0x99c47a4eaf8166 0x21f247ac2850502 0x6bc2b34ed189e6) (w 0x16547764f818b7a 0x2fbe5f784629ddb 0x3a427c6c20f0d3d 0x2ba46ca4f9f9ce6)))))) (q (q (q (q (q (w 0x17643258e289f63 0x12a625484e49f73 0x184423382750aa1 0x7ae17181ea84eb) (w 0x163c19889e11541 0x3f0e4e9867a9f7f 0x4e27e2c22f0941 0x254a7e6c10900ba)) (q (w 0x334476b41cb8396 0x3f7638b819492a7 0x20a27f1c01b16bd 0x3a7f3c5770b12) (w 0x12ec4844fef950e 0x152423344bb899a 0x280650087dc9fe3 0x383e47b83131c1d))) (q (q (w 0x2cc27fcc4310a75 0x1f52598c14d1dce 0x42c3e4501f9e9a 0x40ee38f8ecea063) (w 0x26f2729c36d1ca5 0x1c4c37a503d8362 0x41661f883b0a08f 0x417e42b8a9b1059)) (q (w 0x4092831c5af0761 0x10c41d8502585b6 0x9f2838c42920cb 0xbcc190507b8026) (w 0x379a83ec2530b52 0x1b143e94de78cd2 0x1d6a83fc151192a 0x11142c487cd1832)))) (q (q (q (w 0x1acc3ef815120fe 0x20aa60cc151192a 0x3a8a64ac5850b12 0x19745f7507f846a) (w 0x1114198853f04ea 0x403c26c8dc884eb 0x12963348b63094a 0x30646da863304e9)) (q (w 0x9d62bb87d70066 0x23525f7c0751d79 0x864495427584ea 0x12140808fd69257) (w 0x349669288829833 0xfec5b1500f8d56 0xa8a5b1c6690d52 0x3fec3c550818442))) (q (q (w 0x420e2d488829ff7 0x542759c3d11d65 0x8f4190415184ea 0x42162ed8f0484eb) (w 0x36aa843c6b90fbd 0x9940df8c5f05e6 0xb3c4419084a113 0x317c17950859616)) (q (w 0x42363028a64a117 0x4da847c0450111 0x2d8c759509182ca 0x424e2d481e29d67) (w 0x32b284ac5a70761 0x2a2a2fcc5a90bf2 0x425e350869d05ba 0x3e1a503c5e3140d))))) (q (q (q (q (w 0x10243bf50998eb2 0x42761dc877ea137 0x1e2a84fc25b1211 0x2d8c50350a1878e) (w 0x428e15b82d2940f 0x1a22852cb631ce9 0x39d429a50a1a142 0x429685286aaa14f)) (q (w 0x14425c5c0291715 0x9946ef45118c66 0x42a632388e29bbf 0x304a6ecc2651bb1) (w 0x193c76a4c138d6e 0x3c6e32a8f1a9dab 0x39722fcc5fb0bf1 0x1b0c80945fb8c86))) (q (q (w 0x415e1329056a027 0x41f2297c1dd0a5d 0x6bc4c7507d8d96 0x30163148c04931f) (w 0x397a464c28d1191 0xb946064e5f800a 0x379e35c8de6a157 0x1a340fe85830b61)) (q (w 0xf342aa8d0306b2 0x137c344862108da 0x1b143198a690c3a 0x3b160bd8ec48d8b) (w 0x149a464c6951191 0x59458450ad898a 0x42be0fc868a9613 0x64a84ed09d0be9)))) (q (q (q (w 0x19b48494e9f9d3e 0x4f2849c68d0d1e 0x13646e650b180c6 0x16e47424dcd8cd6) (w 0x37a42e44e858b7e 0x2e365c688ec9bd3 0x1732835c98520d5 0x385485345cd938a)) (q (w 0x391c2848ca0938b 0x20b482f89c5938a 0xbf242bc8570d6e 0x3b2c82fca07056e) (w 0x42ce2d58776a14f 0x85a47ac98511e9 0x18b415350b58202 0x378c4b4461f8c3e))) (q (q (w 0x18f447a4de3851a 0x26145c481e291eb 0x7647614b898c7a 0x42de0808d6683b3) (w 0x3f3c13e81910ef5 0x42e6335878a9f9f 0x22da85dc2f516c5 0xac23750bda10a)) (q (w 0x30162798c04a17f 0x18ec33487871145 0x33a4225898c8f0f 0x43060308405071e) (w 0xc1c13c82d91441 0x430e70c85249443 0x13cc2448e8511c9 0x7b40f385f69d0b)))))))))) (q (q (q (q (q (q (w 0xc8c4958326a18b 0x76e0ed82ec9257 0x17c210cc21903c5 0x5443e742ed8822) (w 0x302c7948306a18f 0x8d47c34f2982d2 0x3ca66ce8f28a193 0x255a865c63b0f9d)) (q (w 0x4336314862f167e 0x433e0df86531e51 0x432618390c90615 0xbb2867d0cf0f8d) (w 0xbb674083a90b22 0x170413e818f0ef5 0xbb60848ce705da 0x64471383351251))) (q (q (w 0x43461e183589253 0x1e4a867d0cf0f95 0x434e09e87cd00c6 0x1b345a28b4302ca) (w 0x383c79e81d4a1ab 0x4e40b280571686 0xfac1764e0f826e 0x1f343ea8b811252)) (q (w 0x383c08082a30fb2 0x15d43e381bf0ca6 0xbb686785710af2 0x1f22707c0150aa1) (w 0x9e2176c7ab05da 0x18b46d54f3d84b6 0xd742db82d90ade 0x121424488e5110a)))) (q (q (q (w 0x2a8c24150cf8ca6 0x2a8e35188850b6e 0x1f1a86bc44d1d21 0x435a176c2ed13ae) (w 0x371c6d1848505ce 0x79c18550d78216 0x2a6c1d850d984fa 0x437601f8488a1b7)) (q (w 0xc1a86fc10f0532 0xfb41d850e182ca 0xbb606b82eca1c7 0xd021a6c34d0761) (w 0x40457550e58e92 0x439e1da839495d7 0x435a176c2ed0f8d 0x435e0858da321ba))) (q (q (w 0x1d723bcc77908dd 0x2ca42258e5b06be 0x1f3286ec4850912 0xeb428750e98af2) (w 0xaec169450f8756 0x13dc2258484a1d7 0xbb617687aaa1db 0x2f52781c44d1e05)) (q (w 0x2f56744852516f6 0x3c44b28d9d1b21 0x53a877c2ed018e 0xb641838165146a) (w 0x194c0df8dab1976 0x137c238862f08aa 0x43bc17687d30c76 0x43c63298cba946b))))) (q (q (q (q (w 0x18bc8788d95001d 0x43c66588b0508aa 0x43ce2758d4d0f95 0x43c408090f5890a) (w 0x137c8778b050886 0x3a51aca3505da 0x43c607590ef81e2 0x28d63e38a350fa5)) (q (w 0x1f223c7ca6b0f1d 0x275c4024a6b93ae 0x1f646f88fdea1ef 0x31c5354df182ca) (w 0x11546ca8e38a1f3 0x43e45828cb10296 0x29a6cac2ed146a 0x1b3449540a7812a))) (q (q (w 0x36566ca87c69257 0x2c1422a84790251 0xf0c82c50fba1f2 0x13ac6f885328787) (w 0x13c2b783c3090a 0x18ac22990fb00a2 0x2c1465886210886 0xbb426f8a3521f2)) (q (w 0x9e2028cd950202 0x137c06390f3113a 0x110c87a43c38202 0x137c02883c3160a) (w 0x1f1c6ca810105da 0x1d8c83240518fa6 0x137c2c3853b1c2a 0x15d402843c38d92)))) (q (q (q (w 0x70e17981c280a3 0xec251ac3591b19 0x87c5854d959c2a 0x42ea82cc325064e) (w 0x38471350bb8c9e 0x41a426d878aa1eb 0x193c5cc82f50a1e 0x11b2287c6690c76)) (q (w 0x43e631d84db08a6 0x342a87dc0d71121 0x43f63d5828d2062 0xc8245bc4db116d) (w 0xd62841cbaf2106 0x11cc2be8fb10b0e 0xa3431d89d7018e 0x420c1868e130c42))) (q (q (w 0x31a431d82532086 0x420e3e590fd08f2 0x193c8348e13116d 0x18ec23c8b810f92) (w 0x22de84186950a32 0x3404841c9651331 0x18ec26d84530f0e 0x22de45b87caa1fb)) (q (w 0x121413c84431745 0xb343e34ba3913a 0x44060cb8282a1ff 0xc02881c049012d) (w 0x384a882c1dd03be 0x18c2709c2cf1106 0x1e1c2a182d30572 0x41a426d84531b06)))))) (q (q (q (q (q (w 0x1a34334863b1be6 0x19a431d906909b6 0xb4e0ee89ec8573 0x27b615281ab15ed) (w 0x1e5a6c1c0d70279 0xf34237510780c6 0x19a431d88a30f16 0x442e0bf83c2a213)) (q (w 0x11b27e6cfcd0ef5 0x24e415c510d8c4e 0x594502510f8c9e 0x18ec5a38be0a223) (w 0x2d1e48c8627059a 0x34625f0cb0b2125 0x15d432b509385ee 0x2c29e82710c62))) (q (q (w 0x11d419483590a9a 0x32bc2c68279018e 0x18ec1d6866b08a6 0x180a138c1e109be) (w 0x9c41d885a70862 0x1eca138c2530b0e 0x9e406b87bd1c7a 0x9c42db85d10b0e)) (q (w 0x2f84885847904b2 0xa3434a863b09be 0x17460b38d4484e3 0x9c63e382710fa9) (w 0x9f40c789291f99 0x29b48478eaa8caf 0xbcc0db89370b0e 0x24a60ee8253168a)))) (q (q (q (w 0x2f8449482710f91 0x11e4885863b09be 0x1d8c84a847684e3 0x32be63483b088ef) (w 0xec428b84310a61 0x161c26f8763195e 0x3cc23b4caf88f2 0x3a4414c447789be)) (q (w 0x1534306853f1f9b 0x32477f84750652 0x4dc09d80c701aa 0x3fa409e508f8216) (w 0x445638f8784a227 0x1e1c28490a30d59 0x137c31d88f30ba6 0x3d1465851178fbe))) (q (q (w 0x3d1626f88b901e6 0x440e2009103070d 0x1ab41de81830446 0x10a41d783ab0a12) (w 0xef67218b890bae 0x339c7d484a31651 0x1e0c3c487850e7a 0x22d419a832d0b96)) (q (w 0x14fc1b2854d1c62 0x219441887c510da 0x180c2c68575077a 0x2e2410182410bae) (w 0x10a41ec85e708f2 0x137c88b8f451c86 0x28d2120c5870756 0xef626f863b1a02))))) (q (q (q (q (w 0xebc1d580992205 0x2ca66fd8a54946b 0x4422443c17f110d 0x35326fdc4df01e6) (w 0x363c2d584df1cea 0x357445c90ea9ceb 0x18ec26f88f308a6 0x37346b183b09abb)) (q (w 0x137c31d817f0a76 0x3c03580a69b9b 0x43ae0bf8e14814f 0x428a849c5dd2125) (w 0xfc46af88951172 0x4282881c5090a62 0x137c31d88871cea 0x1140934e758cd2))) (q (q (w 0x2664512858b0a56 0x287c3f8452b8c9e 0x33442258982a22f 0x442288ccac31c62) (w 0x44643f28a9b2222 0x2f1c559854d0036 0x1fb485e87ef0a7e 0x16340859117143e)) (q (w 0x137c3c583b3118a 0x1fb66c7863b0cd2 0x3ea43a786570679 0x183c12e81910a9a) (w 0x9e413e87d50c1a 0x2e6232bc15101ae 0xf343c38b430a56 0x150c6c786690f16)))) (q (w 0x14ae26f863b217a 0x80c29586571005 0x163423c90bd1616 0x1e2c1d988f31b1e) (w 0x1fb431d866909be 0x1fb429587e10f56 0x1eac26f88c508f2 0x767))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(14,96768164470917),(19,96768164536453),(22,108312298430598),(25,5839167540),(35,968374535467376775),(38,1035941177416278159),(40,9335092949921024442455),(42,90720447963284),(75,539804728798110070748749037703),(83,435807790236709231395010084996),(92,633902378470293668717298966711),(124,954863736451145863),(125,116560313385109),(127,139653010940118),(137,84023517582450822507331602),(163,905311496300576916),(168,16979255381),(175,1157557610485874752),(211,1031423832416747653),(220,792729752691744903),(225,1040437629076996246),(229,9076622325469475291268),(236,3689614556260338909190),(237,4648863265240792809516),(245,69827176177711),(247,59926940893229),(249,633902378470266619079974944941),(250,76171329511625752231428244),(262,30239925592079),(264,990909029768831124),(267,127005875413142),(268,105015844151468),(288,42540427911503047814804624650150068311),(290,1139543209829392544),(293,16174760113),(305,1819524076835577921),(311,626472017819337755739647475859),(312,2854839792378200246457136837319452661983993943),(314,1153027620231151791),(320,103366241058964),(325,628950009975867557095984758808),(337,104465886920854),(341,1107989974220185750),(348,348491518001465399849191168227942816268468),(361,105565935550637),(373,4648867771589467684908),(374,1139537711398584407),(377,106115691372716),(412,906210496653181138926179983422),(422,1031444175731146949),(443,7674777890300112208007),(468,224306412503116),(473,348491518001470351307264478337570763374679),(475,418877101442646084),(478,76472970819349935096955080),(481,1139543211977121952),(490,1080994217999040653),(498,38387453479846891496267846),(500,1153054008711561404),(501,572019280922140745),(528,33853243727977340482420752),(529,76775866442592144233513108),(533,123709689569425),(542,554659404806737431020709216392),(543,1080987069898621072),(544,1026937826452086931),(551,14351972260597132320786),(567,120960574849172),(571,5192923329040788656944156111184025),(584,122060220711062),(587,1013428127551529110),(592,572019282331172911),(594,633902378470275654319527960798),(596,1008928926910283980),(597,74357940935342691024781490),(605,37782363340203724858834988),(608,436895898468458528),(639,4649007398023202455628),(647,42540468506036442949183450917614657719),(648,1148557009912176828),(650,68725181653069),(663,9408979010355669123247),(672,213861857525859),(675,4501496501875354517541),(720,37480832969667857997201445),(722,633901773564567414845756317716),(742,38085258954455229361668140),(744,40133852315665),(764,1148557009375568055),(765,990909030104211590),(779,15368847432),(783,124807321936022),(786,1139541013222342862),(825,74357940935341591244529842),(827,37782953708079925550268453),(833,1153061707239112815),(839,1153060608667254972),(841,46733204037657),(854,1153061708313116862),(855,9298185943824139460677),(866,139104932864213),(874,1107991623890297013),(879,213856219611140),(880,53332018872340),(881,216055242866692),(882,218254266122244),(883,563009333559468052),(884,213858904293420),(885,222652312633348),(886,3318039),(887,224851335888900),(888,959366236768223379),(891,3318025),(892,3350793),(893,9408965512751395758175),(894,3318029),(895,3318031),(896,3186967),(897,3172948079714691497988),(898,3252503),(900,1153060608666992819),(901,3350807),(902,4686035998007800537120),(903,2619680866042317520900),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(911,3252519),(912,3285287),(914,3350823),(915,216057927548972),(916,14646976032994075500562),(917,217707194990636),(918,213861052039244),(919,222105241501740),(920,224854020571180),(925,167681563672652),(926,216060075294796),(927,220458121805900),(930,3350847),(931,1139534413736353952),(933,3252549),(934,3318085),(937,3252551),(938,3318087),(940,222657145061452),(941,2039910),(942,217709342736460),(943,1000293939306824141793743487026),(944,3318111),(945,9445872508950864896200),(946,33853465129440271045066768),(948,54429382639636),(952,56631627382820),(953,8449568160240133120050),(955,140202833862860),(956,8117526769663684526214),(957,1955562061586669551620),(959,37480722248671019093557292),(963,9445881522747256512685),(965,633901773896676373164203933900),(966,77380587588826834210037908),(967,9372026958920956649616),(1013,8264952076524132671509),(1017,139654687866952),(1067,77078356169914583492591688),(1085,463922444504809545),(1086,69827377741886),(1087,73751559406503730701779092),(1088,563009333223923780),(1089,140200686117036),(1090,69825297276990),(1091,9408852908468268966041),(1092,46732935602201),(1093,1148536116574019782),(1094,1747451633954234372),(1095,3689546993467687747588),(1096,391843406298685460),(1097,572024230469492798),(1098,1153061708313116883),(1099,1148555906575147156),(1100,12483518613),(1101,67624126308374),(1102,51682885394454),(1103,34088551882774),(1104,1148557009912430812),(1105,9445881522748330311893),(1106,37936708091909),(1107,1148539965200285846),(1108,99516071190662),(1109,135802303979668),(1110,1008923427472842905),(1111,3557179417),(1112,5570469913),(1113,9445872512251077689564),(1114,60480052568134),(1115,5192928284428313553059570969477173),(1116,990909030104211609),(1117,1157494381789249600),(1118,192970331111500),(1119,106113677860960),(1120,689133215487361088),(1121,9408979025203170083004),(1122,1148557007965921461),(1123,9408852909568585900192),(1124,1148518522239320087),(1125,123705863905344),(1126,8191322753158112985223),(1127,54432134520902),(1128,100063611781174),(1129,454910297179234340),(1130,2039880),(1131,983112),(1132,136902083379264),(1133,105561170149440),(1134,110511119958040),(1135,1040449725517078678),(1136,69827377872990),(1137,139104933036257),(1138,572017632124526614),(1139,968384434159108228),(1140,9003024534998502449353),(1141,69827377872958),(1142,9445881522748867313852),(1143,9334908289142364741782),(1144,4686035998007800373303),(1145,9408979022453115945148),(1146,139100369043604),(1147,12953534641),(1148,30240126828564),(1149,1153054008711544992),(1150,96113661366432238636785710),(1151,7379386762146062336052),(1152,139104663568468),(1153,139104663273524),(1154,9371635122109512581172),(1155,8855126288044705611828),(1156,3320765255823988736044),(1157,140754200461527),(1158,118209782366343),(1159,140754200461495),(1160,1098995419684708499),(1161,117110136283270),(1162,1107986125593690175),(1163,9335178524913699397813),(1164,9445872513898734166197),(1165,1108020212937572502),(1166,1121517267924459668),(1167,1148522370866495638),(1168,1148524020133937302),(1169,104465886814343),(1170,1148557006153883796),(1171,1107989974219931795),(1172,5132046384832781599632940196028568),(1173,76473561115164140952322208),(1174,572019281996005438),(1175,1098981675453816980),(1176,959382182505652377),(1177,9445872508950931939516),(1178,100617327526020),(1179,104465886994582),(1180,140200551833772),(1181,563003285440184340),(1182,7822144650911939199040),(1183,7895931627206777421888),(1184,76473782561664169179316385),(1185,69825498669118),(1186,116010759012502),(1187,1139534415481462938),(1188,9445872500154973159629),(1189,88255274419400942658158596),(1190,46733808001044),(1191,140204444647617),(1192,1148557008301629628),(1193,2292167330482734923580456246067206),(1194,9002993009801110864020),(1195,1153060608667254963),(1196,572008835561537558),(1197,968358042658717828),(1198,118207768879236),(1199,84122774044758),(1200,968374537145335958),(1201,436899746289295377),(1202,100615582834820),(1203,572010484829126688),(1204,9371635123209427206198),(1205,8389607521),(1206,68727060865116),(1207,905311496300576913),(1208,14832083066),(1209,8523849820),(1210,571992890495352870),(1211,9482747966750613733440),(1212,5570469908),(1213,201766424133708),(1214,33854018585810625662386222),(1215,572008834085085206),(1216,9445881522749001547998),(1217,3320765255821304053764),(1218,139100905971886),(1219,3691421732),(1220,178676679950412),(1221,563012083076866084),(1222,572010484829143110),(1223,56628540219439),(1224,34088551882790),(1225,59380406575172),(1226,486444291267928132),(1227,75566866777478066511241399),(1228,140200014872726),(1229,125906699346101),(1230,69827377856604),(1231,571992890495377446),(1232,50583239802933),(1233,53332018872373),(1234,16712114228),(1235,8412616123095850721344),(1236,4685909894469454929945),(1237,8855464076159572877366),(1238,508960090381426720),(1239,140204578291884),(1240,4685909891719534927897),(1241,68727664943149),(1242,4686036011753440526385),(1243,83015275585544),(1244,508960090515308561),(1245,454914145604223049),(1246,2140029502323630850052),(1247,508960090381090833),(1248,8855464086055177527368),(1249,8412616116498780954676),(1250,77380661434348273527234720),(1251,83015275585556),(1252,8412616117598292582454),(1253,563017029805252677),(1254,1098981675453816996),(1255,127006076666023),(1256,563017031214735452),(1257,8254824468),(1258,563000536660877337),(1259,3691421716),(1260,454914145604149268),(1261,508960089106333764),(1262,37783101264013718066831385),(1263,72543961396629103543132180),(1264,67627213692996),(1265,106115557138606),(1266,8389361747),(1267,68725651447876),(1268,4169401060404647960601),(1269,454910296977907782),(1270,609123930057148818479163039817),(1271,1098977826827509908),(1272,382835108740366361),(1273,508960089911664672),(1274,900799097895395409),(1275,69825297104947),(1276,436895898602676292),(1277,391858252256043033),(1278,53332622876704),(1279,572025879736918108),(1280,9297595910147929448473),(1281,122602056810528),(1282,81915763957782),(1283,633902378470275652120437309614),(1284,328780366661976069),(1285,30240126844950),(1286,1098995421160382485),(1287,139103053717710),(1288,9664471073),(1289,391851654179504150),(1290,47833453846550),(1291,391851654179504153),(1292,238708374114467845),(1293,8389361715),(1294,68725651185684),(1295,3691421721),(1296,74355690090206353730830356),(1297,1031445275242299525),(1298,75566940623001156706558099),(1299,9408924967160811864245),(1300,1040437078246555702),(1301,508960089911664705),(1302,5704687666),(1303,17046675548),(1304,33854018585804027250196524),(1305,1108007568553975958),(1306,323987033116837066767744060425900089770129),(1307,110511657263252),(1308,67626274054214),(1309,131956697178221),(1310,131947905556553),(1311,131954817900625),(1312,508960090515800137),(1313,139644487065687),(1314,563012082338439233),(1315,68725987065873),(1316,120960574455877),(1317,1098996520874180756),(1318,4362469401),(1319,2361467000100808409132),(1320,68725315903541),(1321,60480052420678),(1322,495452589698629654),(1323,9445602264933125587089),(1324,68725315903513),(1325,9445872513349582291125),(1326,954846694020915332),(1327,9445881489759759761553),(1328,117111411613843),(1329,508946894765105169),(1330,572024230469492830),(1331,68725181661204),(1332,140754200477909),(1333,12214247444),(1334,117657945956485),(1335,77077544414117043620905126),(1336,9076811512392852299974),(1337,1108009218089869510),(1338,1108003719121903763),(1339,118210789040275),(1340,454910296507842580),(1341,968374535333134468),(1342,9408965501208202059959),(1343,490934695480574020),(1344,60480052568102),(1345,8389607509),(1346,8523849813),(1347,1107994922022486151),(1348,633901470742785174533928779980),(1349,38387490413869084560539692),(1350,463922444504735782),(1351,91819959591047),(1352,572019281996062758),(1353,9002826357370088792197),(1354,1148550409084117152),(1355,67627347927110),(1356,9445746396615486808224),(1357,9445872500153832251552),(1358,9445818456959444705440),(1359,9445818456958974943392),(1360,68727664943205),(1361,609136323133165828765366542398),(1362,9076838540034976899143),(1363,105011884302430),(1364,563012082606833700),(1365,87971199107205),(1366,9445602264932722991264),(1367,9445872497404247711892),(1368,563005484933226569),(1369,56630687752199),(1370,463922444504735766),(1371,109408319979558),(1372,9445602263833748177041),(1373,1148524020133937318),(1374,103366240837765),(1375,9445872513900143747260),(1376,8855401035659521876039),(1377,463918595878494230),(1378,508946894630887441),(1379,968391031027835033),(1380,77380661420849018577494191),(1381,9445872500153832145056),(1382,1013430327111630998),(1383,1148541614467629206),(1384,8892344059559316725920),(1385,1040432131183132807),(1386,9445818439364506919072),(1387,495452589698654246),(1388,1144019871287713966),(1389,9445881521099733713007),(1390,1108016912255041711),(1391,9445881522744773197999),(1392,1107986125795221654),(1393,9335183005420965167254),(1394,628947897897755379059177734292),(1395,1148541614467727510),(1396,117659959222405),(1397,100609542119447),(1398,572019282331623472),(1399,9335178533710396661980),(1400,508966136420106257),(1401,1148518522441531542),(1402,56631627399206),(1403,463926292795432998),(1404,1148524020133961878),(1405,9445881522745175892149),(1406,1121530462734917815),(1407,1080973868241920017),(1408,116558434312327),(1409,9076653868811560345735),(1410,1139534415078768788),(1411,1148555909729329329),(1412,1153045214429700129),(1413,139101174472878),(1414,68725181661237),(1415,9002970490149545255045),(1416,77380661420849021329326279),(1417,77380587633871626845257925),(1418,9445881516150320717996),(1419,123152148201544),(1420,309519165997544756919897989124),(1421,1121499673590669476),(1422,1148518522240204950),(1423,572024780225306694),(1424,4612194980715517452305),(1425,5704704053),(1426,8486403092793753395252),(1427,633902378470275642222282490038),(1428,633902376145341804362129260566),(1429,8855473082259450224692),(1430,9371972920119111884869),(1431,508942496181780497),(1432,824246703007793284),(1433,1098977826827305093),(1434,1098978926540259461),(1435,1139511323186593925),(1436,100616522317956),(1437,950360136756641924),(1438,1148550411231920335),(1439,42540427933790804778730348264128422098),(1440,77078356133923176916361426),(1441,1153060605781270688),(1442,1139534413736370321),(1443,633901772789732091311504392293),(1444,131400163344446),(1445,98410451886102),(1446,7047444454062500708488),(1447,1098981675319574661),(1448,14315051745353585434628),(1449,563009333827960868),(1450,3136320334185749331972),(1451,454914145604149273),(1452,508960089106317320),(1453,53332018757657),(1454,77380587620358628872519861),(1455,46733808017428),(1456,140754200223957),(1457,9445881522749001294014),(1458,106115355779217),(1459,1787959290313760772),(1460,1837530776884428881),(1461,508967237811044429),(1462,1130538760830238870),(1463,17593863831557),(1464,212944427136656475319624056836),(1465,3173083187703512612868),(1466,47832917008403),(1467,34088551653395),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1471,633902378470248625024578281678),(1472,106115690905654),(1473,1080994217999442092),(1474,1148540514956067020),(1475,45633893752854),(1476,9445872497403442348204),(1477,13221855373),(1478,77380661434362020106969276),(1479,1148536116574019785),(1480,1139528917520589001),(1481,222652782518278),(1482,572019281996062790),(1483,69822679752751),(1484,1148557008100139191),(1485,1139534413736353945),(1486,508960089911697440),(1487,563003285440167968),(1488,69827377897573),(1489,73752592523203215375114262),(1490,8389361723),(1491,9408965508355497582782),(1492,118209782145156),(1493,69827176046639),(1494,69825296998447),(1495,9408979022453853921468),(1496,1040453574143418569),(1497,25390246441303524050518020),(1498,25390246441303524251942918),(1499,9408979023553701462238),(1500,1646694),(1501,9408924967160811806901),(1502,30239858483222),(1503,10847149441632870776838),(1504,68726255427661),(1505,56631425687559),(1506,56631627227183),(1507,59380540940324),(1508,30528771529027799841030148),(1509,463924644064911433),(1510,463924644199129120),(1511,1139516820879220884),(1512,2271810629665761341908344792809481),(1513,59380540940356),(1514,14610393316863263711264),(1515,1139516820879220900),(1516,9482446177196128600118),(1517,55531578957860),(1518,27203708975691972105781252),(1519,787368252881775604444546121774),(1520,77380587606848379209392302),(1521,77380587498735597255950484),(1522,69825297129531),(1523,1157494381789184064),(1524,3726683708984293662752),(1525,56631627014151),(1526,9003002018100078477460),(1527,13490077833),(1528,572024229395554336),(1529,68727664844845),(1530,69823350923296),(1531,68726725320772),(1532,108312969494662),(1533,68726255132717),(1534,563000535318634528),(1535,5172638446277990141194655717916862),(1536,1040449725718405270),(1537,968378385771700374),(1538,9261089766205899415639),(1539,74357129229057801099329671),(1540,118207567093831),(1541,35735805804564),(1542,69826370846779),(1543,1135030266232520901),(1544,76171329655755785862004884),(1545,9408979023553701355727),(1546,1148557009375207605),(1547,9408979022454189686972),(1548,55313042229327396019560530),(1549,1148557009375109293),(1550,999917328870596740),(1551,968389382095954055),(1552,83568588398613),(1553,9408979020803646873781),(1554,9076798001594171441302),(1555,50583642480708),(1556,9408947495606255362220),(1557,454903699236519941),(1558,34088820334614),(1559,8191322725117680476198),(1560,73752887671172173986431108),(1561,110510717608068),(1562,53332488609824),(1563,77380587633869974691815598),(1564,74357129229057802105979026),(1565,108311089848390),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1148557009912430780),(1569,563012082606932016),(1570,121502545199136),(1571,77078245480477032680317118),(1572,563003286044188704),(1573,563003284902903825),(1574,68725987065888),(1575,1130537659036631188),(1576,9076798001593969074199),(1577,9297978721614351212598),(1578,4612194980717128228932),(1579,981902929958609095),(1580,968391031363379333),(1581,9002970490152766840979),(1582,633902378359595187678180262094),(1583,1139516820879220909),(1584,7674750867053080666247),(1585,126452360945775),(1586,999917328266616967),(1587,118211661054084),(1588,9445881522748665798861),(1589,436892599463739424),(1590,68725181661209),(1591,3800484178484821090336),(1592,563005485335814217),(1593,1067478469435760772),(1594,12027664488512367419431),(1595,463906499438460975),(1596,463901001544548359),(1597,2089231806845254059076751080964100),(1598,56631426162767),(1599,9799082121),(1600,14462814868921438027822),(1601,35737148006417),(1602,1107989974220161199),(1603,140202431144134),(1604,10773353456489376153604),(1605,454914145603756037),(1606,1076486768202145926),(1607,131405062922374),(1608,1013431426489106636),(1609,123709890928846),(1610,16711024712),(1611,436900845800595473),(1612,53332622876737),(1613,69823350890528),(1614,100616454529047),(1615,104465885880343),(1616,9445746397715132653728),(1617,572025879736934494),(1618,140204444647649),(1619,4686036006804967432240),(1620,905323041642455173),(1621,4685981958111746515017),(1622,9445881522748464226476),(1623,77380587593328783764602967),(1624,1139534415078654100),(1625,4612194984565687418948),(1626,68727060865092),(1627,454910296508121096),(1628,609136020865038158979241525385),(1629,9076622340863711936647),(1630,9076798001593969991833),(1631,9408979023553499766974),(1632,508960090515644448),(1633,139104933036225),(1634,968382783818088601),(1635,905307647540011140),(1636,1035950523265114246),(1637,609136020496080754009288392838),(1638,74357424376962982666748038),(1639,9187514494832574906515),(1640,508963389319012425),(1641,84122572750871),(1642,1153061705292882080),(1643,38085295888482371839295534),(1644,968361891083649159),(1645,87971199090823),(1646,1974374),(1647,959370086871089300),(1648,55312156700034667538595903),(1649,55313042283370591749333065),(1650,1108003720128938134),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1653,1008927827197329615),(1654,1098999269787607236),(1655,9445881505702342967468),(1656,454917444139032612),(1657,9408965514402811355326),(1658,1031445275242807497),(1659,9445872506202488479932),(1660,563003285842878496),(1661,9445818456959444656288),(1662,52232909922324),(1663,609133602644441514852180181126),(1664,1098999269653364869),(1665,1121517267790217349),(1666,53332488618009),(1667,9002898420463094104198),(1668,29139205824534),(1669,53329870921750),(1670,10268852361),(1671,9445818456959444811977),(1672,125906699329684),(1673,68725651185700),(1674,9445881521099398504670),(1675,8302025743298712903840),(1676,9445881514501254799550),(1677,8449545644995674964101),(1678,75321446023236),(1679,1040449725517054102),(1680,110511187476628),(1681,1031442526463664276),(1682,1148557008569901247),(1683,3689610048812018343940),(1684,9445746397715132317841),(1685,1108003719927685270),(1686,1121518367436087446),(1687,76775866352539395421782166),(1688,1098995421161300116),(1689,1148544913002610895),(1690,9408960992110882447510),(1691,1121499673456427156),(1692,131398552535110),(1693,1108007568553951367),(1694,1080994217999245484),(1695,1121518367436087431),(1696,1108003719927357575),(1697,9335137999112780685444),(1698,328780366661992465),(1699,633902378359608698477062373582),(1700,9999654962),(1701,138003609215111),(1702,9335065933273747693721),(1703,4362584089),(1704,572025879736934462),(1705,1031445275242733716),(1706,968373436022988947),(1707,4362469393),(1708,77380144857966262831538351),(1709,69823350890544),(1710,631425892895655804092420554905),(1711,1153061706366836926),(1712,9445872510601273245907),(1713,1153060607123661005),(1714,571992890495352854),(1715,571992890495377430),(1716,508967235931873297),(1717,1108007568822427783),(1718,6510092350),(1719,8228180212511533465736),(1720,64987400661665223802036359),(1721,609136020754357694537387278470),(1722,53332488618001),(1723,990910129817165977),(1724,1031445275377049801),(1725,1108007568822427798),(1726,9408979012007084171447),(1727,905324141154082951),(1728,7932955736241568268438),(1729,29139205824520),(1730,13503584177088541343783),(1731,91816133935174),(1732,17114833145),(1733,1148524020133838998),(1734,1139534415078768836),(1735,1148557009039925461),(1736,127005875388566),(1737,959366238378950809),(1738,9445746396616359248032),(1739,9445872506202152755387),(1740,1144037465621381325),(1741,999917329071923353),(1742,12012920852),(1743,125906363785364),(1744,110511657263254),(1745,423386197419933718),(1746,1040453574142902404),(1747,2089249138005804045390101610545156),(1748,125907034923189),(1749,1040435979809603750),(1750,752170964343382110),(1751,125359158239381),(1752,309521885564075998830773026822),(1753,38386715538020300621275180),(1754,2039908),(1755,563012082741321796),(1756,4612235519709502054470),(1757,83569393803297),(1758,508942495712141344),(1759,68725986992196),(1760,71636529450430094686429326),(1761,123709689569481),(1762,423386197889835030),(1763,423386197889835033),(1764,77380587633871626241040558),(1765,8523849825),(1766,348491351847951067525263610429365032591513),(1767,999917328065290393),(1768,563000534513369133),(1769,131957436235919),(1770,391858251249369095),(1771,4685909891719199383574),(1772,1031424932129742981),(1773,1107991623487602863),(1774,14832099453),(1775,117110270763141),(1776,9408852905718818726041),(1777,76776124422288497506967678),(1778,106115154436246),(1779,77078356016810342667968664),(1780,12064675088394053337134),(1781,7932924198398115102855),(1782,9335065929424987136153),(1783,1098994319703179412),(1784,1080987616432824385),(1785,1148557009375518910),(1786,62128917061649),(1787,490936345016475718),(1788,140754200223925),(1789,5192928284428276727195795161784473),(1790,631423777755100336306609701014),(1791,9445746381771072995481),(1792,572025879535558743),(1793,68725986951200),(1794,8855337945131960279127),(1795,13745237663752),(1796,720660063086346375),(1797,139101174472881),(1798,8449599694789079015572),(1799,454917440850173957),(1800,9445602264932789985425),(1801,9408979023553701093565),(1802,1153045214430617760),(1803,508960090381426753),(1804,4685909891720273322016),(1805,1148557009173881015),(1806,140754468937943),(1807,87971199090821),(1808,1139534415213011092),(1809,9445881518899099844731),(1810,72543961342588656793755713),(1811,454892702778163205),(1812,9408979023553500029150),(1813,75566940623003356736667826),(1814,1153060606586691772),(1815,47833453633555),(1816,463918595274121235),(1817,53332488618049),(1818,277313379838514083846355468292),(1819,9408852905719624155286),(1820,84122438541444),(1821,495452590436966473),(1822,495452590638293065),(1823,391843405828882440),(1824,77078356151936474907336882),(1825,9445872508950931742893),(1826,1139534415615705294),(1827,139103322218702),(1828,54432000286740),(1829,1324087980348203017),(1830,423386199231766547),(1831,4686036006804967399511),(1832,116560313360519),(1833,31133160660864922755940356),(1834,4685981958111545188425),(1835,4649011904371877331020),(1836,508962289807368260),(1837,508962288800735305),(1838,9003002017000365400198),(1839,1324114371378864147),(1840,13503584176538181550119),(1841,968373436425642131),(1842,1013416029299310728),(1843,68725986893841),(1844,1076457079710187656),(1845,139652338819167),(1846,8389492833),(1847,1080917243191697440),(1848,53332421533776),(1849,62127776063527),(1850,5192928284428276713678398740242585),(1851,1148544911525994674),(1852,307043285955912527111399260236),(1853,122060220457095),(1854,122060220211335),(1855,1040455223679312073),(1856,69826371084375),(1857,572017629976780822),(1858,2576145823432301823178280070594564),(1859,38386900045993434027507756),(1860,53332622811168),(1861,1008928926910300366),(1862,240187571441019956135555612716),(1863,83019436843090),(1864,3763342978061292322820),(1865,1144037465621504206),(1866,1992455546985175367684),(1867,18611017558423014092934938014148599854),(1868,7896107245602079424593),(1869,1139548706716352662),(1870,2656412220204165152772),(1871,1918659562391570792452),(1872,87971199107217),(1873,2140065532221906542598),(1874,508967237542551600),(1875,572017632325853246),(1876,87971199107207),(1877,72844422252376046773010564),(1878,824246703007875204),(1879,8993669139),(1880,68725987065921),(1881,633902378470275650470700359870),(1882,1876040),(1883,572013781216305199),(1884,122060220588179),(1885,633901773675279406685503455420),(1886,110510717608070),(1887,9445746396615688069273),(1888,968389931113570457),(1889,3689587533012904591366),(1890,58337533764408135539343493),(1891,572024230469533775),(1892,572004986935435337),(1893,105565801316527),(1894,55528894382125),(1895,1783478785128718412),(1896,572025878663061566),(1897,8389304373),(1898,9408965508355497320620),(1899,27203967239142594794635270),(1900,1324114369768120326),(1901,990909029500002437),(1902,8117526773515532419205),(1903,391847256133115929),(1904,9076870067985174806711),(1905,30830929165428868883472390),(1906,9076766458802244731033),(1907,87971199082632),(1908,9076901588234025877654),(1909,382835107062530056),(1910,37783101318059662709833774),(1911,495452589698654259),(1912,4685972946511357853718),(1913,8301994206003068993669),(1914,959354691828908165),(1915,959377233696522393),(1916,9445746396615688069265),(1917,9445881521099398504638),(1918,423386197419933721),(1919,391843405828792327),(1920,549493036447842323),(1921,51682885427219),(1922,9408979019154983493822),(1923,959350843269759108),(1924,869278850789548168),(1925,968391028141875336),(1926,968374535937269896),(1927,28715308994614063085436932),(1928,9445881521099197177919),(1929,572008833883758630),(1930,391851654649405465),(1931,1139534415213011140),(1932,1139534415213011077),(1933,999917327058518166),(1934,1107989974220185766),(1935,1315079681447600149),(1936,968378385771577497),(1937,4685936917166730846270),(1938,1108020211259728038),(1939,74357424408490929508958408),(1940,74355690162263947768700948),(1941,2140056525022651785220),(1942,135802303979684),(1943,1035941177416278183),(1944,8523849836),(1945,563012082741321764),(1946,4685981954812271992864),(1947,4686036006804967137335),(1948,162179173105668),(1949,31133455732196810258694148),(1950,3959857172),(1951,495452590168531017),(1952,4685981954812607651913),(1953,46733808017433),(1954,626466576952114665015452541081),(1955,34156176249234388490338350),(1956,720660063086321799),(1957,116004651442196),(1958,454910297112125460),(1959,17114986961677228093904426061900455940),(1960,247715573369307155),(1961,563005485268770889),(1962,91816603738213),(1963,3959857188),(1964,572024229798355023),(1965,454910296507981844),(1966,454910296507981849),(1967,314465485176787228646323568644),(1968,563005484866117705),(1969,572013783632502857),(1970,25993897608793307228454916),(1971,436891499951816712),(1972,69826370871355),(1973,1842033274382549031),(1974,68726725271643),(1975,77078356129421226556498138),(1976,15053106176229332729888),(1977,8389492795),(1978,4612194981816908292169),(1979,62126769553453),(1980,508967236401504301),(1981,62129789599789),(1982,53330676531225),(1983,3763397025106856566790),(1984,508963389318815791),(1985,563017031214809165),(1986,52232104517700),(1987,1819524072808636460),(1988,4685981961960171290686),(1989,990909025943101573),(1990,572024227046481959),(1991,67627347927078),(1992,572019281996005414),(1993,14647106637931078631428),(1994,56631426015279),(1995,959350843336884357),(1996,96768164429861),(1997,905332389907071057),(1998,6510256181),(1999,34155917900213722808369156),(2000,62128782958640),(2001,508942496181723153),(2002,15089828495700107870212),(2003,9408979023552627589310),(2004,123616465476733266517180420),(2005,441403896880578610),(2006,572025878461669447),(2007,83569729634328),(2008,963878634367688837),(2009,8389361755),(2010,8389353557),(2011,76472380379407893694447762),(2012,9408979015306290381007),(2013,1842018978516606982),(2014,572024230267854903),(2015,563012082606973001),(2016,100062269603894),(2017,68726724927508),(2018,572019282331312175),(2019,4685936904520669257750),(2020,508966136890007569),(2021,6752310062980900307046),(2022,252556392589118862280223670276),(2023,454892702509727750),(2024,1892452),(2025,9445881522744773222548),(2026,9482770504547410116800),(2027,6752183940748373975134),(2028,9076667379610442629270),(2029,1148518522441482390),(2030,1819509227992162308),(2031,123705863905296),(2032,62129655373895),(2033,382835107867820037),(2034,1837538475210555468),(2035,16710942792),(2036,96768164659209),(2037,9408695262138332397718),(2038,13429788191944442880044),(2039,9076694401208206639236),(2040,3726688205987186515988),(2041,76773910655343426886090804),(2042,633902378470199081030495633462),(2043,1157565308946219104),(2044,9445818456959310471328),(2045,633901773675297423283573080268),(2046,1157564208629153856),(2047,123314603001751481291939888),(2048,37480722248671019093499948),(2049,77078356079876674463203382),(2050,1157564200911634496),(2051,391858252256043027),(2052,9445881521098123124919),(2053,76472749255711228795732020),(2054,8855450553817697361982),(2055,633902378470293669817414828225),(2056,110513133223990),(2057,77077322904563873509220500),(2058,51131653275669),(2059,130298906689572),(2060,563003834994483255),(2061,9408947463717465219244),(2062,4501446951832817950759),(2063,1026867449788178452),(2064,680100174420918345),(2065,106113677393944),(2066,1819489987813892140),(2067,1148557008100057152),(2068,237713202851774116047855476780),(2069,83023128215684),(2070,140204712394816),(2071,572024230469156911),(2072,100061396803607),(2073,1876070),(2074,1157565304919687264),(2075,7121280978200852373639),(2076,98966247743509),(2077,1328615222764298316),(2078,255033179546521786635035754500),(2079,1974344),(2080,917576),(2081,140204712665248),(2082,138546049228892),(2083,2400521),(2084,9445881522748665634999),(2085,14462711280079942893574),(2086,1148524020670898357),(2087,1974372),(2088,125899920449607),(2089,10201243669),(2090,91270472073265),(2091,77380661434346623454322867),(2092,9445872482559699771552),(2093,77380661420849020725223623),(2094,633902378359595182179548192902),(2095,42540468506038256780661740131931570350),(2096,10847149439983603335191),(2097,1139541012484047021),(2098,1085491219885859022),(2099,30225543846347628920061958),(2100,633902378470275643323539177662),(2101,9335151480223573590189),(2102,1646704),(2103,8254824484),(2104,132506252427473),(2105,819738700769837077),(2106,87971199107093),(2107,6125057697584834773072),(2108,77380661434359820211175599),(2109,29138400387077),(2110,9335137999112310849719),(2111,279794096063130213722599251974),(2112,1076464776828543126),(2113,1148518521837396100),(2114,1148557008704118973),(2115,141304224292990),(2116,1139537712271253685),(2117,1139516821416108213),(2118,572019281996046430),(2119,332152148205393238565787895305069924712473),(2120,88512363937812),(2121,9445881507353221144751),(2122,1139543212782469326),(2123,314473646016437503046470606892),(2124,38386715538020300755558444),(2125,2515298598248603998723620597235756),(2126,2515298598551167508531403343396908),(2127,27203708975707367282163756),(2128,633901773896676373164203933905),(2129,864796144500637868),(2130,633902378470293669817146245310),(2131,42540468506038256780661740131931570356),(2132,139104932864215),(2133,69826370822199),(2134,53332018855968),(2135,77380587633871624093409445),(2136,328780366661976081),(2137,9408979018605093724383),(2138,127005875413015),(2139,680113367083835445),(2140,633901773675297423283573186764),(2141,9445881522746383933623),(2142,9408979022453518598337),(2143,990909029164556421),(2144,2576106208444350366860598569017353),(2145,4685909895568966672416),(2146,62127776047141),(2147,16980279383),(2148,1819524076029878304),(2149,16980549716),(2150,633901773675297423283573137587),(2151,69822218338743175975985174),(2152,1026935627428962436),(2153,900799092458987540),(2154,76472860026284505225699348),(2155,38387158331941710465277956),(2156,292763115857379348),(2157,77380587521267340966174880),(2158,34155881069802362142638084),(2159,423386197420032007),(2160,10805059646),(2161,119860794851527),(2162,14315123807345938309124),(2163,364833905914200072),(2164,1892424),(2165,9445746396615620960409),(2166,69825095983126),(2167,959350843269857414),(2168,117108257235078),(2169,9335065932169738969152),(2170,55528894382085),(2171,1080963973643673620),(2172,139102919499972),(2173,391843407708028953),(2174,77380661434344975596183705),(2175,139101174472756),(2176,1098981675319574701),(2177,42540468436705755566625186876199633049),(2178,139650796011693),(2179,6715263401312416636937),(2180,633902378470248623924932419732),(2181,9335137992516583301273),(2182,1130537661654278340),(2183,348491518001453015310494641666400537968812),(2184,88520685461526),(2185,6494001601646006837268),(2186,3006759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e4063855508e9 0x2952295c63b04b2 0x1fbc59286ad0b6e 0x42c29590bd1106) (w 0x14ae46287870c76 0x1ab413c85b71ddd 0x42f444180d71006 0x18ec295900b0ff2)) (q (w 0x23143c386950606 0x140c67a87ab1732 0x39d41d9862508a6 0x2aba295c4df1b1e) (w 0x195e3fa87472222 0x3b45ae8b03001d 0x422c62f8ddf15c6 0x3fcc166891904ca))) (q (q (w 0x1fb633a87f51016 0x24640cf86290505 0x424c5854b25859a 0x3bbe26f863b11e6) (w 0x429c0e0825503a9 0x3c0be8ecb0352 0x3c407581430c42 0x23cc8848b410a76)) (q (w 0x18ec33490a10f0e 0x4fc851891f09be 0x37ec86691090a76 0x19a4850878711e6) (w 0x1e320a1c4df0c76 0x20640b48137018e 0xb6434142558216 0x1a0e0858f1514aa)))) (q (q (q (w 0x11d27f9c4250a61 0x2ec07b50a78c42 0x137c8758dcca19b 0x44042d88cf69b9b) (w 0x137c3c58629059a 0x6dc58551098c76 0x358c31383bca22f 0xef626f863b2142)) (q (w 0x18ec3358b1321f1 0x18946b08d8c9627 0x358626f863b069a 0x1e1c8518ecb140d) (w 0x446626f863b11e6 0x2e227dcc5091f71 0x13ac244511b9c86 0x35b2341c10b0d06))) (q (q (w 0x37ce3eb8df305b2 0x2ad443d82931109 0x5ec3d4511d951a 0x44860b587bca23f) (w 0x103c891c4c90a4d 0x443e88787e0a24b 0xdc2893c53f1799 0x158c10783e31bd2)) (q (w 0x1a8c4fb8295131a 0x375c170810f110a 0x320c4844dd789e6 0x3a245bd8e190842) (w 0x37a62798be50a4a 0x224270cc0c7214d 0x3a043ac50a782d6 0x44a618590c90bda))))) (q (q (q (q (w 0x44ae327893916c5 0xba2896cd7f001d 0xace4968a650566 0x44be53286071831) (w 0x21ea747c4431d1d 0x1a32898ca650c0e 0x2392886c63b221a 0x16e45ca8c1908fe)) (q (w 0x6cc390874288ff 0xdb4105810b0566 0x2e54540892d11ca 0x8d48124c198b72) (w 0xc2a899c30b060e 0x2dbc674513582e2 0x104c8914b6fa182 0x3e967818fa4a183))) (q (q (w 0x1bbc7d2889d21bd 0x13242904fa59e06 0xdac45a51378826 0x13cc86151398b76) (w 0x24b410582b2a277 0x84c2e442b39f22 0xf4771513d8d3a 0x1222771c483090a)) (q (w 0x21ec1b2860b20c2 0x13b425c8522a27f 0x18745818ae2a283 0x335c71d4b0384ca) (w 0x21ec0d7860b0896 0x22dc4365143951a 0x15d43f786cb0606 0x149474484052286)))) (q (q (q (w 0x41d44eb47ef8bce 0x371408087c702ca 0x1fbc0b2832505b2 0x94c3658519115a) (w 0x1fbc88e8cdc8fdf 0x1b2c18188b68fdf 0x1fbc81f4dc58fbe 0x59482187de8fdf)) (q (w 0x275c70c9068a0eb 0x228c3c583ad079a 0x11e433487871106 0x12cc3ef878b8c76) (w 0x14643f790750a46 0x10740bd87949c33 0x38643fa87f12086 0x22b43f790750a4a))) (q (q (w 0x5744eb4e198a32 0x330420b8521223b 0x148c25c8b68a28b 0x421c70c51478a4a) (w 0x3e9487a87d49c33 0x3a127d2c259228e 0x21487a814d0202 0x59450887cd0faa)) (q (w 0x96486f91451f4a 0x1fbc70c87d91e06 0x21628c88ad0f8e 0x33723f7c5b91d01) (w 0x40fc5ea871f227e 0x2d400b870e9c33 0x256413c82770906 0xc9416c89f7110a)))))) (q (q (q (q (q (w 0x4ac6e28e1902ca 0x1f1c12986cb010a 0x21ca05ac519115a 0x410a387c8050a1e) (w 0x2566405879702f6 0x25645a1850f223d 0x1c3e28c870f083a 0x3b6c3d489691e11)) (q (w 0x2f9c418841d010e 0x12cc737870f0d72 0x11e433a85250a46 0x2c2a387d0750606) (w 0x2bc19383250446 0x88e128808102f6 0x1e842bc847f0f45 0x25664dc87970f36))) (q (q (w 0x3b9c0a6804b001d 0x2cc24b4c7f91db6 0x15324dcc8271db6 0x43d434e833d0bd2) (w 0x3b8c30786070c16 0x14945bd872d0e92 0x25a44dc847f1d12 0x944040817b015e)) (q (w 0x12cc73787d912b2 0x430c29285230806 0x120c01e8110867b 0x183c12e889d0e0e) (w 0x57425c82790e7e 0x3d041f58707a26e 0x11fc3eb47498256 0x1f243e687d50af2)))) (q (q (q (w 0x54419e87d90e92 0x1f1c04280b50e1e 0x275a042c519115a 0x37cc3ef40b581c2) (w 0x21420291430f96 0x40fc2928e890bce 0x1c3e0b887ca867b 0x1c3a19ec085067a)) (q (w 0x44542e44749810a 0x83c43d8ec9036a 0x3c4c3518885021e 0x2143e582e112fe) (w 0x1f2a44ec33d0bce 0x21419e889d1bae 0x1bb4088433d8bce 0x2ad401d844d0e46))) (q (q (w 0x446546887b227e 0x1f7c3e4864f0571 0x1c7c7ac875c8573 0x21ec89f86070896) (w 0x4ac0888cdc8e47 0x306c3f14111867a 0x43f41d888b72256 0x207c5f387f718d2)) (q (w 0xae244ec5e70cea 0xc1c16c87df0d6a 0x227415cc51908f2 0x5c41398085067a) (w 0x2566042833d113a 0x1fd435a8787221d 0x3f4c2c387f892d3 0x378c69049b98d6a))))) (q (q (q (q (w 0x3cc4dc880b1062 0x11e429184b312d2 0x22744ac81710a32 0x2276088833d010a) (w 0xc2c18382071d2d 0x179c3e58be516f6 0x44474485252186 0x43ba44ec89d010a)) (q (w 0x21c51b8d7f1dce 0x5940b8880d0fee 0x21419e8111113a 0x1f2a19ece6f0223) (w 0x1d64899489d810a 0x45043ec840912b3 0x44444e8e890a4a 0x9247cc8550913b))) (q (q (w 0x11b440f89390652 0x11fc29f81bd1246 0x3ac40b800f1676 0x25943cc814b0af2) (w 0x20640438edb083a 0x11fe40a880d0fee 0x21c2388e8f0295 0x248e4b2814a8f33)) (q (w 0x1f340438cd31745 0x31c84f827892d3 0xc1c103823512d2 0x1e643e649698616) (w 0x26e607987c68f33 0x1f6420489690f32 0x227419e847f2282 0x14942918e890966)))) (q (q (q (w 0x1d2408880850c76 0x4462be87d8810b 0x21219ec0851982 0x45143ec447f8afa) (w 0x11fc28c88ad0f8e 0xcf619e81710f96 0x219a3a4cd110f8d 0xea4392913f0ae2)) (q (w 0x3a2466084050972 0x1c1a3ccc5250a46 0x9e4307848306be 0x1c1e20b852102ba) (w 0x146444ec8ad0f8d 0x1f8c0798d9e915b 0x1f6438388ad0fee 0x4ac23f879902e2))) (q (q (w 0x16043e6833d010a 0x241c6cf4085810a 0x1fe219ec8050fe2 0x44b43e4447f9b3e) (w 0x21c51b8ee701e2 0x4347c9470782ca 0x6bc5f48cd68f33 0x22b657b8e3d0a7e)) (q (w 0x11e473586b90f15 0x13cc6e2878b8a32 0x37143ec4907810a 0x241c2598527082e) (w 0x241e3e5808509e6 0x241c4b4c89d0f95 0x22b43eb49078a32 0x1f5433486b51a2a))))))) (q (q (q (q (q (q (w 0x13cc27584791cd6 0x2142f384ed09e2 0x1f1c07988f4915b 0x1cf41078c8091eb) (w 0x2562546ce3d15ee 0x2e8e3ec8b3ba24a 0x2e8a640d1251519 0x13c42768907115a)) (q (w 0x241e2be88ad810a 0xe5c1c880150681 0xd94730829899a7 0x1e0c73c8cd30902) (w 0x13cc767873d0e96 0x344620b84ed09e2 0x149c1dd90510721 0x15143ec8d11082e))) (q (q (w 0x96448381510cea 0x1f2a483c085115a 0x241c44e857d1746 0x13b42788519115a) (w 0x409c3e448ad810a 0x13ac23c8e6b120f 0x32043eb4ba3810a 0x1ad468a85e70faa)) (q (w 0x40ec7254c818cd2 0x14fc2de839717d2 0x105c1b28e3d15ee 0x24240c58f5697d3) (w 0x8ac117823503aa 0x62c83b4d118616 0x6fc6888bdb0b22 0x1e4c0408be90fae)))) (q (q (q (w 0x1f6420b8df50a4e 0x13b427887c90faa 0x13c427984eb1902 0x22b45d1808509da) (w 0x23d4132852e9747 0x2e8c297c7c90f8e 0x39ac04284eb115a 0x3b3a456c08508f2)) (q (w 0xeec47accd30e96 0x105c29390510722 0x2140a8857d0fb2 0x40b2456c8ad0a8a) (w 0x22b45d1c16502e2 0x1b8c2269006915b 0xe5c00a80650dea 0x2fa61b28ab30722))) (q (q (w 0x22b604288ad1485 0x149c25985810f15 0x22dc3c987d9083a 0x1f2c0b2817b0d72) (w 0x22b404287cd205a 0x25623c5c51912d2 0x13c481f87d92182 0x1e2c456808509da)) (q (w 0x21423c8e6b1746 0xc0c27982b88f17 0x13ac3c5890704e6 0x3d543eb42b9810a) (w 0x62c0ca857903aa 0x9e413b85b7002e 0xb6438a825b0d62 0x8d41838ecf1212))))) (q (q (q (q (w 0xc2c860822b045e 0x193c27684f109d6 0x1f2404382b90fb2 0x1e2c48386690f9a) (w 0xae604284eb115a 0x14ba383c7070f99 0x21427587070572 0x214735878b115a)) (q (w 0x22dc3ec408588f2 0xae634a867517ce 0x1a0a297c16b0f55 0x32c377468386ca) (w 0xe3c244470781b6 0x1e2e8928ecf0a4a 0x12241ed84b917b9 0x12e629285231d12))) (q (q (w 0x12e476784152245 0x1b8c37a878b00ce 0x105600880c90dca 0x42c09b813b1dfe) (w 0x12e604287ab0a5e 0x3832297c0850f55 0x406c4c246f581ee 0x1e2e327826505a2)) (q (w 0x1592456c9391b55 0x342245bc60b08f6 0x36c74e4969a062 0x121409b813b089a) (w 0x1ae449b8a069487 0x1a5408087cb1702 0xdb45214ba38c9e 0x25a45d18a438912)))) (q (q (q (w 0xae42f38cc1083a 0xbb429784b90a4a 0x1bd43f242b9810a 0x114c6608a6d04da) (w 0x3a2c287893715ba 0x32fc50390690fe2 0x1ae417a90bb2092 0x1f843f1900b0c9e)) (q (w 0x146423c86950572 0xae604282ed0972 0x143e25c87230fbd 0x112c37ac0db17b9) (w 0x1f8e7448485026e 0xae4744850f207d 0x3a0439e450f8fb2 0x1f7c15985b90e82))) (q (q (w 0x1494744850f0812 0xbb43eb82b90972 0x12e43e442b9810a 0x25a6458887a8a1f) (w 0x122420580390fc5 0x102e2928a430276 0x4f4210805f1ca5 0x1f8e1b580d72282)) (q (w 0x4dc24480390829 0x15f441344158276 0x102c08287e29487 0x14bc4b485251d12) (w 0x9e43a288fc8817 0x451c2f6822f1efa 0x102c292830b01ae 0x102e29788b10906)))))) (q (q (q (q (q (w 0x1f8e6f48bad2269 0x1f5c15c840b0f8d 0x418215cc08505da 0x120467380130ed2) (w 0x1c7c06b8137027a 0x13b42788ecf0752 0x241a3b4d0c10817 0x11e473584eb0972)) (q (w 0x132420548b18572 0x102e29782b90972 0x42405280131c69 0x4f486c820704ba) (w 0x3df413e8279026e 0x102c293830b01ae 0x1f52052c52f1162 0x12e43b4440b8b02))) (q (q (w 0x1f1c052852f0572 0x29604282ed0fae 0xae629790310829 0x193c570906b15e5) (w 0x29420a81010572 0x28d215cc52f0c76 0x8942d383b10b0e 0x2f84721868f0cd6)) (q (w 0xb341f482531232 0x6144b38403188a 0x2f6416688fb01fe 0x19d440587f7100a) (w 0x21428c863b08f2 0xfa207fc0a50972 0x1326166908b0d96 0x1a423b4c0a50f96)))) (q (q (q (w 0x3c29f8b03202e 0x266c076818b10be 0x2f3c62f908b17ae 0x12cc3b48819059a) (w 0x3fc6ef863b0a46 0xaca07fc0a50aba 0x12e440591470e8a 0x3a72159c2b901fe)) (q (w 0x122443280391c1e 0x182c226912f026a 0x1da620e8417090a 0x1da40808b390545) (w 0x266c06380ed0316 0xb345e7908b17ae 0x2946ef82b90a5e 0x44bc40f47698a4a))) (q (q (w 0xacc15c80ff0ed2 0x202c39187e281ff 0xae407f8e890972 0xb6447742b38a5e) (w 0x1a423b4cf7d0e47 0x65c571868d1faa 0x196431d8769139a 0x44a2458c3030a32)) (q (w 0x22c440582b32276 0x3a2420a84b30202 0xae407f85250a46 0x3fe052852f0972) (w 0x31c0cb89c71639 0x9943c5892f139a 0x29431d850f0567 0x11e407f8e6b0a5e))))) (q (q (q (q (w 0xae60cf8bd681ff 0x22c600980150aa5 0x44ec8a08b6f0fc5 0x207a3f1ce890a4a) (w 0x65c45648efa19e 0x379c4e688171452 0x1f5a456c2650f16 0x40447748fd81fe)) (q (w 0x23f410b81bf2112 0x21431d8479115a 0x21605280ff0972 0x219c10b81010829) (w 0x22b63c58c168973 0x40410b87e310d9 0x12cc25c88ad082a 0x301434644b98a46))) (q (q (w 0x40410b876910da 0x179c15986db082a 0xc0c29184b30972 0x146432c863b010a) (w 0x29428780ff0a5e 0x2141598e6a810b 0x14bc31d84790a1e 0x216297816b014a)) (q (w 0x3da052c0d71e51 0x42444740bd817a 0x4dc86c827d04ba 0x4f207fc0d704f2) (w 0x35c07f82b3a0f6 0xca42218d8c81ff 0x100c275839110f6 0x137c0bf853b0a6a)))) (q (q (q (w 0x35741d8441586ca 0x1e1c2d584b9a206 0x137c31d8d8f11e6 0x14be673874e8a1f) (w 0x2d046fd86212231 0x3e8c20f46db8d6e 0x1d6439e8f870ece 0x17cc2fa85930b22)) (q (w 0x1d9e3068f94883f 0x1f12287c50f0f61 0x2143e94769920a 0x2c2c1868c848fc7) (w 0x1f2a447c62f0c42 0x22b63f187ab2216 0x1b348758e751b99 0x1f8c23c87cb09be))) (q (q (w 0x223c88648ad915a 0xb341a1910c91df 0x22b43d548fda212 0x1f7c82487c8915b) (w 0x17443c94905943e 0x175c11480990f9a 0xb645f082710356 0x9640858edf0532)) (q (w 0x94c26f86590c76 0x24a43e4409984e6 0x4ac31d847917c2 0x241404c827309be) (w 0x5942c6908e8133 0x245c3a38cf70c4e 0x2f843e38203059a 0x80e04c84df0c76)))))))) (q (q (q (q (q (q (q (w 0x1f22138c9290fc1 0x11e410182710992 0x22b404c8be10256 0x3ff43f184df0c76) (w 0x1f2c2c387d5010a 0x38f434d8ab48133 0x1fe465588048407 0x9c406b90d484e3)) (q (w 0x1fc2482ca1f0fbe 0x2d1a483c7e51956 0x195c48387472222 0x1b341d984df0216) (w 0x1fb232bc6590256 0x3a3f6c6cd09be 0x317c48b80ed1606 0x241c5e7908b1bbe))) (q (q (w 0x241432b87ed04e2 0x1f8c36683b309be 0x9c63ea86590256 0x195e74186992039) (w 0x1a6654d8e151ff5 0x4ac36683b30fbd 0x12045ca43b38cb2 0x1fb63ec81371832)) (q (w 0x23f636684df11f9 0x1a640b287ed0765 0x1e3406384df0c76 0x1f8c3ea82710d9a) (w 0x2663e58099115a 0x3c8c34b847d0c21 0x2b0a138c53f1c7a 0xa4413843b3970e)))) (q (q (q (w 0x2fa2148caf70766 0x3a0a2f6c2370bda 0x396c72b46978902 0xa4c55a8ac30896) (w 0x1bac3cc8c788d33 0x1e6616d90250e56 0x29ac05a80cf060e 0xa3412c8ecd18ee)) (q (w 0x11dc3e340b582ca 0x1b2418182e10482 0x11de1e18165060e 0x2d423b838b207d) (w 0x1a6457b40b58786 0xb8443988312272 0x38f42f6830488ef 0x24b22f6c8731062))) (q (q (w 0x20ac34ccb950902 0x11dc14b85ed04e2 0x43da138c259010a 0x4040a380c70d32) (w 0x9c43ef82e11ace 0x9c605a828d1be2 0x32c40808c3b0295 0x20c43b483650766)) (q (w 0x1a5c49645ed82a2 0x20ac2dc8697972a 0x21423b85ed0522 0x11de17087de8523) (w 0x5940be8b2f0f51 0x17b643987f51dee 0x1a5e3f88b2b0d2d 0x17b434b900d1ded))))) (q (q (q (q (w 0x1b6c138829108ee 0x1f8c04c8303016a 0x90465740b58faa 0x3a7a138c6c90483) (w 0x2f4c18281e70036 0xa466c7858d178e 0x80a05ac0b50f55 0x11de29f836520c2)) (q (w 0x1f3457b8c9f0405 0xb643e487d50b0e 0x13ac83885308bdb 0x137c3b187cd1e46) (w 0x9c42f685870d92 0x2d43f180990606 0x5340758e388bdb 0x1b6c3ef46979556))) (q (q (w 0x17b43f180990606 0x281c3c58eca8d33 0x193c47987871272 0x1a643d787c50d6e) (w 0x137c04c83030c76 0x1a662f680b50fc6 0x35fa36dc1e715d9 0x248c075800f1be2)) (q (w 0x1f2470280871db6 0x2bb23f6c7d509be 0xdb47518f47046a 0x2e5489c8a811d02) (w 0x22b617182dd0b72 0x17b434c87ed0f55 0x2d63f18099016a 0x42c1708fc71e29)))) (q (q (q (w 0x1b2418182408bdb 0x3ce2120c0990fc6 0x38c4101847717d6 0x11de0308c2a8407) (w 0x353c81f83650406 0x2d404c82410bda 0xdb474a42038faa 0x1222120ca81116a)) (q (w 0x393234cc10906da 0x36c7e747ed889a 0x9740658278920b 0x241c4828240920f) (w 0x14fc7ca88b506da 0x302c5c991328483 0x42c559890582d2 0xd947188f3a9247))) (q (q (w 0x21cc7fb825492d3 0x1f8c1818923010a 0x9561018099016a 0x9042db8cad0f91) (w 0x2d426f86b70f0e 0x9063f182550fbe 0x23cc3e3878b0f91 0x9043ef84df0c76)) (q (w 0x2b2120c7e304aa 0x1f243c98cad1ba6 0xc1c115816502e6 0x1e1c85083d5060a) (w 0x18ec3348d8f0d6e 0x3b7c12ac7df09be 0x26405a82030fc6 0x2acc14843d58482)))))) (q (q (q (q (q (w 0x2414439429196ee 0x9540858ab30522 0x2d43f1824107aa 0x9063ea82030132) (w 0x9562f688ad0fb1 0xdb420f8bc520fd 0x32ac7408a81181a 0x1f642dc9139172a)) (q (w 0x9562f6808504aa 0x295207fc16901fd 0x1f52148c10906da 0x2d4101824104aa) (w 0x3bbc29540998132 0x80e32c850f016b 0x5fc4958e0b0649 0x137c101881f0f8a))) (q (q (w 0x40142be863b0fc6 0x349442d4241810a 0x2c4c28b42559026 0x207c3e290eb1a9a) (w 0x90412a84df0406 0x2142be8479200a 0x35741a68cb08483 0x18ec47986b72206)) (q (w 0x1eac6c785ad09be 0x95618189d7018e 0x18ec47986b70971 0x363c2d685ab09be) (w 0x1ebc32790a487ab 0x363c35b85ab07aa 0x24e43d7441f8cd2 0xf542d68255083e)))) (q (q (q (w 0x1f8c3ef83031b1e 0x15aa120c0990482 0x38ea12aca550526 0x107e2dc869f0c0a) (w 0xd943ec85b904a9 0x2642be85810f9a 0x1b3420a44b98482 0x1fdc879912e882b)) (q (w 0x1f3426f84151032 0x1eac04c857d0b02 0x12e63f182410972 0x105640c84151055) (w 0x1a7c3028e3b0f99 0x15f42c084150b72 0x1f8c25c87ab0132 0x2dd483344158482))) (q (q (w 0x12e617082591566 0x3a8c20182350be9 0x15ac275803b0a66 0x20142dc913114aa) (w 0x143e1b282e305ba 0x16e452a8c9f0ad5 0xb641b2850f0fb2 0x4040a6450f8f9a)) (q (w 0xca46c684431586 0x100c1cb839100ae 0xd9479184eb0a66 0x37c428787cd09be) (w 0x15142c084df0972 0x1f8c2be84150482 0x166457642418132 0x3a8c38e82350e7a))))) (q (q (q (q (w 0x15ac01d84158366 0x3a041b283eb14aa 0x12e617182dd0b72 0xa2a120c2410f55) (w 0x54480282030ed2 0x2062101c57d010a 0x2032145c7f11736 0x44c2287c7e51736)) (q (w 0x80c145850f21e6 0x1f8c2be84df0482 0x37ba101c0990b02 0x1da43fa8b05033e) (w 0x107c3ec450f8c76 0x37bc45c451785c2 0x14ae3f288ff033e 0xcf420fc4b9083d))) (q (q (w 0xf54287852b0a2e 0x5442c082030606 0x15f426f82410c76 0x2c92101c0990fc6) (w 0x80c3d542418d9a 0x196405a87ca8407 0x21480280b58afa 0x295219ec7e30fbe)) (q (w 0x42c76f8ab50d36 0x1841cb43d586ca 0x1c7439e86e30822 0x181434f820b0366) (w 0xa447408e3b0ad6 0xf543ec85b907d6 0x15f41b28e31067a 0x2d42c088308367)))) (q (q (q (w 0x195a05ac085200a 0x9544728561116e 0x3b7c14c81110b72 0x6cc05a810b04b2) (w 0x23bc29a433d8fc6 0x13ac3e6834719ea 0x137c36687c9225e 0x2d419e87d90f96)) (q (w 0x2d63f1857d0366 0x3c5452a869b0911 0x9043e341b38216 0x1f8c26f863b0f96) (w 0x2d604c8203016a 0x363c35b90b31fe9 0x21ea120c4df10e6 0x96c0ec433d89d6))) (q (q (w 0xe5c3908e4a83b3 0x395c27e84110ede 0x2b0c305844b0ad2 0xe521eac365156a) (w 0x3f1225cc32f00c2 0x75e0eb822f213a 0x1052287c54501fd 0x143c04c451785c6)) (q (w 0x1b8a287c203016a 0x13f472b876d0972 0x2954244844b07ce 0xd940858ab313f6) (w 0x16ec1ea44b99c62 0xf561b28a550b7a 0x40c44cd8723060d 0x1f1c1ea810102d2))))))) (q (q (q (q (q (q (w 0x15f404284b90482 0x67c3e342418fc6 0x354c23f87e4833f 0x9061208eb487ab) (w 0x105223fc0c71815 0x12040eb8f9117ca 0x75e2dc8e8106d6 0x224c27c82dd0a2d)) (q (w 0x15ac2b28605211a 0x3a041ea847f03ae 0x1f642dc841f0522 0x19d428782410bda) (w 0x1f8c2be84df0a8a 0x1f5c10180b50132 0x9c435b81428133 0x17437590c8816b))) (q (q (w 0x302c09d80110192 0x214028414382d2 0x1a5405a40518132 0x38b423a40b58fc6) (w 0x1a3c0fc86270b62 0x1b341668be3122e 0x1baa0ebc4df0c76 0x302a101cb931412)) (q (w 0x232c66d42418216 0x1104658834f001e 0x1443f180f31e8a 0x1ec4811874684e3) (w 0x1443f1808504e2 0x9c62ba8098810b 0x75c0b290311409 0x2643e590890e8e)))) (q (q (q (w 0x9c404280510fc6 0x1f7a042c0990af2 0x21418187ab016a 0x3c8708cda816b) (w 0x3d142208cb1069e 0xb8402887e30f56 0x1eaa05ac085016a 0x14405a81d781e6)) (q (w 0x3c65d87c8816b 0x32c4310862f069e 0x137c45c8f450882 0x2d402887e30f56) (w 0xc1a05ac05103ae 0x26140b485db1e22 0x75e3ef86690d6e 0x18ec0eb88f30fbd))) (q (q (w 0x1443f184df0132 0x17220ebc0b5010a 0x356c3938789046a 0x83c0da871d0e4a) (w 0x3a0c27c803f04be 0x25fc78a829b052e 0x157408581d705c2 0x6d605a80850132)) (q (w 0x41e20ebc6531e39 0x75c405864b0d6e 0xb4416489cf130a 0x105616c8d4e87ab) (w 0x24bc40543d587aa 0x80a20fc3d511e6 0x50c8648109020a 0x4163fc880502d2))))) (q (q (q (q (w 0x273c082841503ad 0x1f220a1c2d10592 0x6d420f8143125e 0x1f8c26f80990c76) (w 0x2d4042827100a2 0x302c85a880a8287 0x75a0dac3d511e6 0x353c16c8105037e)) (q (w 0x50c0638241036a 0x26431d8271016a 0x21402887e309be 0x2642b880990af2) (w 0x2034898881880a3 0x1cca042c4f3102e 0x1a8204cc23b0dd2 0x178a05ac66705ca))) (q (q (w 0xcc462a410587ee 0x6d608f88de8287 0x189c0ebc507091d 0xa8a120c65514fa) (w 0x1f47cb42719e5e 0x69e07a81a687ab 0x178a20fc4c30cf9 0xbec1fb8c8f0b06)) (q (w 0x1aac353848f1a76 0x1aec65286150c32 0x16c223fc6550a0e 0x14442ab81f90bf2) (w 0x13f657d8b1b1882 0x1a8a287c451091d 0xa8c78d82d909d6 0x145e22c8cb88a23)))) (q (q (q (w 0x243a295c619091d 0x25e423245838c6e 0x1b9425f875c8b33 0x31f41ee88ce8b7b) (w 0x17b60bc85248b93 0x2ab22fcc1af1501 0x1adc5bf4657843e 0x30c15d81528e43)) (q (w 0x7e444c80308e47 0xe7c00781df03fe 0x123c69d85b10736 0x1a3434786130c72) (w 0x10ea1cdc0c30e46 0xe7e1d683af0ec6 0xe7c21a8cf52141 0x18ec22984d90cd6))) (q (q (w 0x1d8e0a887d0873f 0x10d41cd839d0921 0x1d8c22b89470a62 0xe6e26c866b075a) (w 0x54c248800d0709 0xe121cec2bb0e46 0x184c79347699a76 0x1a3a1cec39d0d1a)) (q (w 0x19446bd87230bfa 0x10ec22b8947073a 0xebc298853502fa 0xe6c1d684d90cd6) (w 0x14d22fec1510fa2 0x14c421c85fd0306 0x41f4347476d89b2 0x34ec0618723024a)))))) (q (q (q (q (q (w 0x251c1ce86511af6 0x5441d787b708ae 0x13643b6866b0736 0x17fc190476f8bfa) (w 0x4940a9868f05de 0x35ec69d80c30e46 0x115c4a3839d0ca2 0x1364298866b075e)) (q (w 0x18c19883988f0f 0x1e1c3cf88451046 0x2bbc21c876d0ede 0x136429884030cd6) (w 0x17f61cd85fd02a2 0x1a3c0ef86390b61 0x30c39181530d1a 0x251c1ce86511af6))) (q (q (w 0xe6c2fe876308ae 0x136433583ad075e 0x10e43c381828737 0x1a3c0ef86390b62) (w 0x30c39181530d1a 0xebc1ce86511af6 0x14c429a866b075a 0xe764a3845709b2)) (q (w 0x5f41cfc39f0f9d 0x14d4298839d0bfb 0x14d21cec39b09b2 0xe6c26c85310bfa) (w 0x12c416488988bfb 0x1442298b050fd2 0x1a343e784d90cd6 0xe7426c866b1206)))) (q (q (q (w 0x2f4258439d8736 0x18ec2298b051a02 0x17f41ce82730f9e 0x2f61cd84d90cd6) (w 0x2c1425882bb1131 0x1f3c26c866b08a6 0x19ac05e89010d1a 0xe7a05ec39b09b2)) (q (w 0x14c41cd80bd086e 0x31441cb40bd89b2 0x9647b2439b8276 0x4f413c803500c2) (w 0x1443e7439d826e 0x17f628080bc873f 0xb3c34747238d9a 0x1b345a1476d8b52))) (q (q (w 0x1864447868c8edf 0x1f8e3098f248f0f 0x155e0ea85570351 0x26c11489290bbd) (w 0x24dc536855700ea 0xc3418b8b0b036e 0x194c3468689059e 0x24641d786130c9e)) (q (w 0x1c8c366866b09b2 0x49a3f8c17f0302 0x29b4136855700ea 0x2c2c0db8937054a) (w 0x1a24167830d062e 0x432a2abc9190d1a 0x24023fac7d102a2 0x1fd244cc84b02a2))))) (q (q (q (q (w 0x19ac26c85570e46 0x1fc40bf87230d9a 0x1fc628190088aaf 0x1edc41180d72161) (w 0x136448c87e90f3e 0x594366866b0e46 0x2082391c17f0302 0x1f3a3cfc79d00c6)) (q (w 0x5443ed87f58d8a 0xe7a45bc723115b 0x1c8c45b88cb82a2 0x2f822abc76f0aae) (w 0x137c36684c91252 0x23dc19047238c76 0x14436287da916f 0xdd424748cf8f9e))) (q (q (w 0x3c6407b8b0491bf 0x14147f948ef88a2 0x24060b28d8291ff 0x3c6460e85051ac1) (w 0x404684490388a2 0xc345858937122f 0x1b345a181651247 0x22da15cc2b90fd2)) (q (w 0x1a342d6866d05e6 0x240c3db82b919ee 0x137c46785570d9a 0x245c6c842b98c76) (w 0xb6434f85b9108e 0x197433688f70642 0x379c346884f0c52 0x2d0c0b284df0c76)))) (q (q (q (w 0x1edc39188490d9a 0x1edc3f48923119e 0x233c3668b4302ca 0x422c13a8b888e47) (w 0x1b3439182cd18be 0x38b4884427589be 0x132636682cd0992 0x14141868e2d0761)) (q (w 0x9b40908eb9054e 0x3c5c2648b4311de 0x1b3415c82750caa 0x16345e942758aae) (w 0x20e431386190d16 0x14141ba8579091e 0xca471683b106aa 0x20dc32a85570d9a))) (q (q (w 0xe846328ebc8573 0x141475c842506ea 0x13263cf890086ab 0x8ac2bc8aed1071) (w 0x16bc41d82f30642 0x391c347858d20fa 0xae426483550762 0x2d143668b430aae)) (q (w 0xae63f38d7d1082 0xec472385ab0d1d 0x16ae3cf813c8993 0xd2c6328eb9001d) (w 0x132428285ab06aa 0x5945a285570572 0x1b343f380d71686 0x6dc6ce82a48573))))))))) (q (q (q (q (q (q (q (q (w 0x35c15c830d1616 0x1b345a186550fce 0x3edc0908fd88573 0xae41a5c26518be) (w 0x9d441987b50caa 0x19541a54275919e 0x31417781568573 0x9b422c8121054e)) (q (w 0x418c347434b8caa 0xd5624b84930a52 0x125479785050925 0x2d0c32a855706aa) (w 0x125c2c543558d9a 0x13842d6907d0762 0x189c30c87870d16 0x3f64154830d06aa))) (q (q (w 0x42a432a8d91054e 0xd562ab86cd1686 0x132618689371615 0x18bc26489410925) (w 0x19541aa86290c36 0x22da1aac6cd1686 0x23da14ec26b053a 0x4d2264c3210586)) (q (w 0x7e60fc81d500ae 0x132417983110542 0x5545a181650d16 0x1b3414e81010aae) (w 0x66400e82008b57 0x1a06340801d801e 0xa8434081f90d1d 0x19b447b832105e6)))) (q (q (q (w 0x3645a181650b56 0x16ae09181010d9a 0x3645a1816503f1 0xc44150801d0d9a) (w 0x16ac30a84c905e6 0xd2c0aa8b43053a 0x48c08085570d9a 0xfdc114401d86aa)) (q (w 0x14a424783b107f2 0xf1c1d841f989c2 0xa76247853107da 0x1f921a5c2790f29) (w 0x4d41a5806304f2 0x8a42d385df0af2 0xa74282809b0762 0x26e0fc80d902ca))) (q (q (w 0x255a09ac33117a5 0xa9412b81f90136 0xc5c585888f036e 0x404091801d061a) (w 0x2d1415c80fb06aa 0x11742ab86cd1686 0x766be865504ea 0x1eaa04dc3f70c05)) (q (w 0x1d8c13a401d803a 0x141446f401d803a 0x9d62828ca083f3 0x7600e817f0edd) (w 0x34a214ec64d1c51 0x9c04842b98a0a 0x88c82c8b4d0866 0xc940a782cf1616))))) (q (q (q (q (w 0x1b341288081064e 0x2b341d8422382fe 0x39440a083850697 0x1d1c8858eab0aea) (w 0x1b3411e865703ba 0x13641d8414182fe 0x88c0a0843b1d7e 0x184c45941418d9a)) (q (w 0x1fec4e4839286ab 0x270c1c944338ff2 0x10cc4eb87e50fce 0x5fc3a3801d0ae2) (w 0x125465c835d0806 0x3b9c22c805706aa 0x358c1e380fd0232 0x31c0a084e11d7e))) (q (q (w 0x5060bf86cd0e8e 0x5040a48cdb12b5 0x9c70f414182fe 0x1b3411e86570282) (w 0x2c2c565402782fe 0x9c1d8817f0d9a 0x2722013c6cd0bfa 0x163434584690c72)) (q (w 0x1fe43cb880515e2 0x227c3fd4141913e 0xb6424881010282 0xe4e309852a8283) (w 0x1f941458af10f29 0x1d1c00e83030282 0x385426f84b30446 0x2a7c193822b0646)))) (q (q (q (w 0xfb41c9868b0b1a 0x9c282817f0a72 0x23dc06382c10d9a 0x3c19383231c3e) (w 0x124408c811d1616 0x5fc366853907da 0x7520a0c0270a0a 0x387c015823d0cae)) (q (w 0x464007814100f6 0x14e41f68491023a 0x1b340bf80270a0a 0x9d42fe90da804f) (w 0x1b340bf80270283 0x75e32681d6804f 0x88e26f8a1f0fcd 0x88e1119039026d))) (q (q (w 0x1ed43d6903913ad 0x1f82111c4df0446 0x88c3fd87af1e86 0x1a2c16684df003a) (w 0xe84194835b0aaa 0xe4c6a58e7d0202 0x141424b84df02ca 0x370c1d888ff04ea)) (q (w 0x17f40138c57001e 0x6a40ea42238d9a 0xd1416782cd062e 0x11402783a11c5a) (w 0xdec3668a9b085e 0xb0630e8b6c8517 0xb041aa891b0d11 0xf3403a83a0868b)))))) (q (q (q (q (q (w 0x13841bd828b068a 0x88c00786cd085e 0x88e004812480eb 0xa2e27a85bf0d45) (w 0xd162cb858f1d85 0xd5609d8011026d 0xdb60d8836d142d 0x10ce5fe8ba50e55)) (q (w 0x132632685071f4d 0x4dc09e80351791 0x20c3c9452b9916 0x34c2041c14f0f9a) (w 0xea22abc61b0c5e 0x545aa45ab896e 0x4f42348465006a 0xe42b445df826e))) (q (q (w 0x195e5f5813b006e 0x123a340cbbd0611 0x1fea391c6230c5e 0x20423b7c7fd02a2) (w 0x1e042d14787800e 0x104c5b545a38e62 0x1e5627991308827 0x302a3cfc19903a9)) (q (w 0x14441a47ad81ae 0x440417947e182a2 0x1f9660182650daa 0x2e123f3c9ef0f8d) (w 0xeec1db47e98a1a 0x163c2f78cd2876f 0x22ce45e84fa911f 0x19fa14ec5070539)))) (q (q (q (w 0x125245bc46f0966 0x195408f8d9b1992 0x152c45b48bd88a2 0xd841c848b78652) (w 0x34c41ac48cf98fa 0x19a435a8abe91bf 0x240e2e288b29203 0x96406980e716e1)) (q (w 0x1cde39b823a922f 0x19341fc83ff1bf9 0x6c41b4856a9237 0x24a622484649247) (w 0x2a62495c3ed0709 0x327452a492f89ba 0x14e249bc5b91aa2 0x6524abc6c30a0e))) (q (q (w 0x8e24bcc74f0e32 0x8e24bfc7270e6a 0x2202051c3970146 0x1262440c32b0b2a) (w 0x31d42b249c3824a 0x141c51949c78ace 0x140426b8534939f 0x13444f28a669413)) (q (w 0x1186230867e942f 0x197c17089b51ab5 0xfdc17a86ac936b 0x141c326838519fe) (w 0x191c2474a298d86 0x22062668880946b 0x299e06680dd0dd5 0x11b254cc63f08e5))))) (q (q (q (q (w 0x130c2904aad8c86 0x2b3635e8b60957f 0xc8a571c60713a1 0x2bbe3568325160e) (w 0x2c0e4d9818f20dd 0x120a583c0d71439 0x1482589c44b1eda 0x34ea592c41709da)) (q (w 0x140469d4b2b8a0a 0x231e0bf88c6965f 0xb525a0c607090d 0xbde15b81dd05ee) (w 0x238205ec6b70179 0x19ea5a1cfa10b7e 0x10e477c4b459dda 0x181c4dd4b478da6))) (q (q (w 0x2dae078847296ab 0x99457c804f1575 0x2be65aa86789577 0x2ac25aac0f319bd) (w 0x3944a64ab189a2 0x32c3714a2d945a 0x14fc7ca8c6e96db 0x234e469846296df)) (q (w 0x237e31a88df1261 0x2e1608182032265 0x25a6030805d12d1 0x103c5c3c4c70a4d) (w 0x2e8e0b48d829713 0x1222017c02f217d 0x18245504bc989e2 0x135c26e90e297af)))) (q (q (q (w 0x12425ecc5350a72 0x29c25eec3f707f6 0xba538c65106fa 0x19543f24be19926) (w 0x2f8e3218c5a8fcb 0xc2a5f3c4dd1ff1 0x41c09d4beb83d2 0xb6444f4c0580ba)) (q (w 0x1a5e34b81489833 0x9f25dac0c91769 0x11545f14c1d81ae 0x30ae2cb867e97c7) (w 0xd020fbc1f71715 0x14046bd4c3b876a 0x10a436785309883 0x2dae1a48b6a988b))) (q (q (w 0x190c22a80ed08e1 0x31560f3827c98a3 0xae01580bf001d 0x329430a8b110725) (w 0x141c35d864908fe 0x130c28a852688ff 0x2c4608c84948a2b 0x316e1d583af09cd)) (q (w 0x2992113c2270139 0x1d4c39e8c3f0cca 0x2407b47538ea2 0x31968668c3098bf) (w 0x14d429d850120e1 0x2a7c5f38c9098df 0x5ec0584a9f98de 0x31d66af853898df))))))) (q (q (q (q (q (q (w 0x18c23a9c753138d 0x2ec05f8493095a 0x321c6b58384817f 0x89e1ff8226895b) (w 0x3206030805d0dc9 0xec2642c6551979 0x22544454c879cfe 0x3a8244ac3f107da)) (q (w 0x16e47c44c8b82fa 0x31e65e18c789927 0x2d8e3268d2516c5 0x327635c864d201d) (w 0x126264fc6b916c5 0x13fa14fc62f053e 0x3ef225ac525096a 0xfc751489b9136))) (q (q (w 0x1c8628387209943 0x366203ec07d198d 0x19345db4cad8756 0x27864f086a0976f) (w 0x2ede2e9850d176d 0x1a824fcc32b13f1 0x5dc1854cafa27a 0xe6401c83729963)) (q (w 0x10142904cbb8722 0x24265fc4f5197b 0x4746d04cc783f6 0x337e3268c289993) (w 0x326a67ac3811a3d 0x4841544cff82ee 0x2c3a688c65504da 0x3c47c54b0f81e2)))) (q (q (q (w 0x347e65683589a2b 0x34a669f902b1a59 0x2f9a696c1ab15e9 0x3462f4d3f8da6) (w 0x11b401684b098bf 0x35160ba8d44805b 0x31725eacc3f17a9 0x1ad46344d4d8cde)) (q (w 0x3724112898098d3 0x24726a9c6690d56 0x356e2288d031a52 0x357631d86b51aa5) (w 0x26f22f2c2250bc9 0x357e29f8bc50cae 0xa601483cf06ad 0xcc42c789931e99))) (q (q (w 0xf3e06d8b6c86af 0xa924c9c045001d 0x2db632786b10c52 0x19fc3028c790689) (w 0x9644eb80cf0cfa 0x17261ed85c8868b 0x75415b81f10431 0x2b3c22c81248433)) (q (w 0x2b3e3268507091e 0x286406d801311f1 0x120c30590609433 0xfd46234d678912) (w 0x116c25543838706 0x12ae08d8ad288b7 0x9944f78b1d15c9 0x1ed40a887b693df))))) (q (q (q (q (w 0x20f40a8884a95a7 0xf9c24e897c95cb 0x1a8434f82090bd6 0x197c33d83c1060a) (w 0xee44844c4792e6 0xc2c183867f040e 0x284a6b5cbfd174a 0xae201bc039006e)) (q (w 0x35c70342b98302 0xce41e0897a9427 0x127432f89730cf6 0x21f41f3865f0cfa) (w 0x361445a433991d6 0x4b4183497b95ea 0x273e32689ce9afb 0x148c29284b71d19))) (q (q (w 0x3b6414c4d7f9d12 0x34e43584d83852e 0x32e269cc65d0c0a 0xcbc53f4c6798ce) (w 0x1cbc1db86eb133a 0x19ea197c5c71516 0xa5253fc30503d2 0x11f412f90190abe)) (q (w 0x2dd41d984f7065e 0x11f6559836510fa 0x3c0c43d844b065d 0x2acc23e82e50d36) (w 0xee46fb432f86ca 0x238223ec3b7133a 0x22622afc87d0426 0x1ae485d48998c66)))) (q (q (q (w 0x243e31a890e933b 0x38726c2c6c32125 0x190c4884d8d8d8e 0x2f628180bc9223) (w 0x44026c8c1df1d89 0x5fc4ab4d998596 0x1fc633787f092af 0x2cba1fec3fd1235)) (q (w 0x1164588491b88ae 0x2a662288a989623 0x13f244ac50d1129 0x46c6f544fd8d66) (w 0x237e07988de965f 0x234a5e4c35f1791 0xb7c34048d38662 0x37163298ee08d03))) (q (q (w 0x2721c3ca29070d 0x2a605880a90436 0x1f7210dc1510fb9 0x28a62228151161a) (w 0x1e241d484f7195d 0x7b44c34b0d9fca 0x197c5a24caf9e62 0x198424e867c968b)) (q (w 0x37360a888369b93 0x4f409d81071f75 0x130620784c09baf 0x1743778fbb1ea1) (w 0x153a6ebcdd700c2 0x178c76a4de383ce 0xa926f3c1df03c2 0x1e1c4074de985e6)))))) (q (q (q (q (q (w 0x23ea6f5c81b0f0f 0x220c1f44df38da6 0x4740074df78d82 0x37f607782809bf7) (w 0x381632685071a75 0x20e267bc6c919ed 0x200a705c15100a2 0x10bc1c24e0d8caa)) (q (w 0xeac2988d4b091e 0x3eb2707c6270c3a 0x5744b94e1987c2 0xf7c1ee88e09c3b) (w 0x82c109856a87bf 0xe5c61d83949c6b 0x38f644a85389877 0x390e29a83c50a71))) (q (q (w 0x1f1a3b4c7690725 0xd4c54c4b339666 0x392e2b188e49533 0xda3cccc770f31) (w 0x3b3c8a34037806a 0x37ba726c6e50dde 0x190c0798b0f0042 0x13cc6708f228043)) (q (w 0x3a47f740f386ca 0x313a587c26501de 0x18646f74c4f8c2a 0x257670f895c99c3) (w 0x112476b4def8292 0x39462348465088e 0x2b9a4b0c26512c1 0x3d42729c11908b2)))) (q (q (q (w 0xb3c0f94e619726 0x133430589ba83e7 0x2da45c34e7598e2 0x3dc427884ed0752) (w 0x16762ce8f30970f 0x89a742c4f30abd 0x10e05680b10086 0x17d2056cf6b0f11)) (q (w 0xe5a113c5210df6 0x1e1439e8c8121ce 0x355a2e5c5cb0f06 0x5ec4b74237846e) (w 0x1e0e3968b508df7 0x260a3c2c177173d 0x285414b496f9626 0x28561a7846e9307))) (q (q (w 0x249a3b4c6190ed1 0x26bc358492785b2 0x2fac7984b138bc6 0x3a2e2828dce96a3) (w 0x341268acd151de5 0x3a3620b8d058996 0x265e0f189af132d 0x149a4d7c4050a49)) (q (w 0x2edc5074d6b9ad6 0x8242b54d5d9aba 0x3a3e71a8309040a 0x3a56078807b0295) (w 0x131c29083b90cf1 0x19e67608c848773 0x3bb274bc2df0dd1 0x1847e64e9f89de))))) (q (q (q (q (w 0xe5c5de860f006e 0xd7c7d084871c5e 0xebc6a64bbd8216 0x9861308d829a9b) (w 0x17c42fa81e912fd 0x42c7788efc92ff 0x26f606889bc9d43 0x242026c3f90099)) (q (w 0x90c5a680af0792 0x142454e409183ba 0x90e54d89c4815f 0x38541e380bd0761) (w 0xf2626f8d8f0a76 0x231a1fcca950f8d 0x278c3e349c58a06 0x1d1e3a387c693c7))) (q (q (w 0x1f1a54ac3e10ac9 0xeec4e54a9d9b52 0x2d3602887dc9397 0x2cae48d8b2b0761) (w 0x363e325866f0d55 0x199c12f82e50569 0x25263648948856b 0x36a630c862113dd)) (q (w 0x78a6e6c0511b99 0x2a942fa42bd857a 0x33d40074aa58722 0x2c7e58f8a649d7b) (w 0x11445828f191e0d 0x285626e8a149d7f 0x1f1a67ac11d19e9 0x9946c94897912e)))) (q (q (q (w 0x1b1c52d8b5c9d8b 0x23ea52dccc3059a 0x158c4d842cd859a 0x3b262858d4c96bb) (w 0x8520e3c21f038d 0x8342e381af131e 0x2e5c10a4ee185ce 0x1440a8883a842b)) (q (w 0xa64105903c9dc7 0x35ea773c259113e 0x842777c64d0a16 0x3324007421189ba) (w 0x3c3a654cca91cc6 0x111c00a83b5020e 0x4dc293813d0892 0x3643708b5b13fa))) (q (q (w 0x14aa5adc16b098a 0x341c525452b986a 0x4646904c358c86 0x13ac4fe4cc981d2) (w 0x22bc2658a1a9a0f 0x368608f8da09437 0x2c52778c25d1e01 0xf442da4b158a0e)) (q (w 0x23fc28784e88b6b 0x141420044e98a0a 0xdd42744ef786ea 0x1f1a274c3ab075e) (w 0x1c4204abd957a 0x1f3a780c84f1df3 0x310462b4f03800e 0x3c2632a812114ee)))))))) (q (q (q (q (q (q (q (w 0x1f1a787c5011a1d 0x30dc3e34bbb9776 0x3c460f6827c986f 0x307c72e4f1d9e62) (w 0x37f272ec64308a2 0x382c42341a18342 0x382e3f088429bfb 0x2112791c1150271)) (q (w 0x32c7614dcd9b9a 0xd441d84f2584f2 0x3c9e2818d8e86a3 0x432257cc58f15f1) (w 0x13ac2924f29987a 0x2d5e2688b569e73 0x3af257ec63515f9 0x7144a24ebd9752))) (q (q (w 0x7ca0e2cebd001e 0x163c4c541f385ea 0x28060a88a009317 0x3af613480ed0511) (w 0x33b2659c58f1965 0xb6c1834ced8c6a 0x43c1b384889e77 0x3d1625b8520821f)) (q (w 0x1f727a8c03b122d 0x3d4414a4f558ec6 0x88a14ac259052e 0x176468c400b8016) (w 0x18de31b865a8447 0xef626f83bd0a75 0x1f1a32dcdfb1b49 0x4646d24c35986a)))) (q (q (q (w 0x413452b465b8cb6 0x130c4ff4a5794be 0x2fdc45b898a94bf 0x34dc3e34d198b1e) (w 0x3696261896c9a6f 0x1f427a8c6b31aa5 0x19944594f658216 0x203c0a888109ed7)) (q (w 0x176428689809ee3 0x1f6452f87dc8bb3 0x1b927c4c7cf0faa 0x2bfc3d24f8b96ee) (w 0x3bb62df8eec95ff 0x14ae0b584c50a55 0x14ea7c8ca0f2179 0x60415c842b1c8e))) (q (q (w 0x3e4e5d087d48857 0x43927cbc0df13b1 0x7bc33d4f998e5a 0xe4c82d876883df) (w 0xfc45444fa38c2a 0x353462e86a70756 0x25cc0ae82789f4b 0x3a8a7d3c2591936)) (q (w 0x9e201fc03f040a 0x2a22230cbf708c2 0x1f62544c3af0756 0x2f5c2304fad8b0a) (w 0x3cdc3e444618b1e 0x27fc26387529f6f 0x16e432f853f1eb2 0x3a5e16d8e968ea7))))) (q (q (q (q (w 0x35327ddc64714e5 0xb42384fc78c9a 0x3f3633584db0c76 0x11b252bca570f8d) (w 0x417476e4fd3869a 0xeb61d690b89fab 0x15dc32285031a99 0x2e3c2838c5c9fcb)) (q (w 0x334a7f9c6190c2a 0xa0a7fac58f0b2a 0x3a920d1c1a30596 0x136c1d64ff78456) (w 0x222c1fb8980875b 0x1d72445c64d0a1a 0x37543728ec30b36 0x181c33080cf01c2))) (q (q (w 0x374433e89d70cfe 0xf6c51c498184b2 0x248251cc9810cfa 0x2d3c3e34dd584da) (w 0x18543138472969f 0x3fee5c9872e9ff3 0x42ac27c82e71689 0x3a0674088e111d6)) (q (w 0x27c26b8c3751ae1 0x37c306860b1fe2 0x17045d685f49fe3 0x2d465a88f86975b) (w 0x252244dc2e11135 0x356435444318862 0x13c44d74d598baa 0xebc28584ac9ffb)))) (q (q (q (w 0x9a613487c6895b 0x2852802c4b70a45 0x38bc7af500781e2 0x17d2717c47d0912) (w 0x3c927afc5c11756 0x197c4d9825b1742 0x1cac48386e4a017 0x38bc1c78f5f2016)) (q (w 0xfac02e865f1366 0x1db6365876c920f 0x26320d9c3650365 0x38be75388850ac6) (w 0x4362576c1ed15d9 0x41ba753c16901ae 0x2fac185867b03ce 0x272c2088398a01b))) (q (q (w 0x255c3618894a01f 0x30405d8ae6a02f 0x65e0cb87c6a033 0x1f1a141c2830f8d) (w 0xaac3e34287850e 0xa1614287c68557 0x1f1a162c2c50f8d 0xa243e342cb8596)) (q (w 0xa0614087c68513 0x3f207bc27301ed 0x3a43e340fd84e6 0x3b607687c681d3) (w 0x1f1a077c0ef0f8d 0x18f43e340f581ea 0x190e32187c68c7b 0x1f1a320c6410f8d)))))) (q (q (q (q (q (w 0x9943e3419d833a 0xb5e13982d684cb 0x1f1a133c2670f8d 0x9cc0d442c98592) (w 0x9fe13f87c68353 0x1f1a168c2d10f8d 0x27343e348b99172 0x2c6e58d87c6939b)) (q (w 0x1f1a56acad50f8d 0x2b1c3e349319262 0x7d60fa87c6958f 0x1f1a4c2c9850f8d) (w 0x2bcc3e34afb95f6 0x2b8657087c695e7 0x1f1a549ca930f8d 0x300c3e34b37966e))) (q (q (w 0x2f3e5e787c69807 0x1f1a611cc230f8d 0x11043e34c1b9836 0x231646287c68883) (w 0x1f1a489c9130f8d 0x35543e349199232 0x37e66fc87c69aab 0x1f1a6f6cded0f8d)) (q (w 0x364c3e348a99152 0x1bc637887c69b27 0x1f1a62ccc590f8d 0x35dc3e34d9f9b3e) (w 0x22ae45587c69aef 0x1f1a2fdc5fb0f8d 0x29843e34e639cc6 0x3ee13980fa94c3)))) (q (q (q (w 0x1f1a6efcddf0f8d 0x37643e34f2d9e5a 0x3b2e1398eca9bb3 0x1f1a809d0130f8d) (w 0x108c3e34fdb9fb6 0x1fae13987ea8847 0x1f1a513ca270f8d 0x1b543e3501ba0ae)) (q (w 0x85e10b87c68dab 0x1f1a755c2731d55 0x266c3e3487f90fe 0x335666a87c69337) (w 0x1f1a568cad10f8d 0x24943e34aaf955e 0x305660a87c6924b 0x1f1a5cdcb9b0f8d))) (q (q (w 0x9cc8514b5596aa 0x36666cc87c6a03b 0x1f1a3c5c78b0f8d 0x23f43e35027a236) (w 0x1f963f287c691fb 0x1f1a27ec4fd0f8d 0x9cc17645838b06 0x40b613990cc85db)) (q (w 0x1f1a477c27311dd 0x31443e348df91be 0x2ab655687c698a3 0x1f1a5f1cbe30f8d) (w 0x9cc63249119222 0x2aee55d87c698cb 0x317a4f7c9ef0f8d 0x69c3e3427384e6))))) (q (q (q (q (w 0x25864b087c6834f 0x1f1a627cc4f0f8d 0x2cd43e34c5f99c2 0x2c3e58787c6966b) (w 0x1f1a010c0210f8d 0x32a43e34ce19d8a 0xb3616687c69953 0x1f1a72ece5d0f8d)) (q (w 0x3af43e34da99b52 0x6860d087c69d7b 0x1f1a664ccc90f8d 0x18dc3e34a5b94b6) (w 0x68e0d187c68c6f 0x389a3e3c2e11a9d 0x27c24a6c33b129a 0x5400984670c1e))) (q (q (w 0x20f42bb88389d8b 0x3f763ac8fdca073 0x21f481dc3e71165 0xe5a81ec65f0d3e) (w 0x9f2824c3df1c32 0x284a7f1c0e71fc6 0x163409a504d80c6 0x1b0c63a50518d16)) (q (w 0x420a284c50905ea 0x1fc40f883b1200e 0x1b0c2848323064a 0x1b345658d948a13) (w 0x260626589808fe3 0x26042788a390a41 0x32d43df49818996 0x23543e04a398f76)))) (q (q (q (w 0x1f3a63ac38b1597 0x5444234d958ec6 0x417c4765057a072 0xe841ad855516c6) (w 0x141c56780091cfa 0x1c841fb84250756 0x89435b864d1fe6 0xa122aac4c9053a)) (q (w 0x8dc3d04acf8c5e 0x2b7656e85e296c7 0x33ec6e18e7f1f8d 0x3f4a67dc5070a72) (w 0x30927e3c4510c7e 0x63c7994c258c9a 0xdec61983a09e67 0x11445c74c33801e))) (q (q (w 0x288e0788a22971f 0x163c1568dad10b9 0x410443e8f3105b2 0x41b2156c6550716) (w 0x35e41564dad9946 0x2ec22888e90c36 0x29d41bc8eb909d6 0x4102156c2110caa)) (q (w 0xab4431886b172a 0xd745c88d790716 0x84432a8a7506f2 0x21b469682a8855b) (w 0x186c6bc82ad10ca 0x1144474861514fa 0x29d41bc835d0176 0x22ba156c2110caa))))))) (q (q (q (q (q (q (w 0x29f443287c517ae 0x3b6c6808c590c2a 0x35e41c59041001e 0x34025ebc451183e) (w 0x3c43c8a7d0c2a 0x742288c1f17ae 0x3b745398dc297af 0xde45ca886a9a5b)) (q (w 0x218c8208d2d06ba 0x19546bc838b001e 0x2f5c00e8451183e 0xe2c7c990409dbb) (w 0x3b745eb8d791fa7 0x2f5c1568f0897af 0x13ac6d687d6855b 0xde45c887df0fba))) (q (q (w 0x3ae453b8f090a0e 0x36b65c887dc97af 0x941eb858d1f85 0xd0c55680c7001e) (w 0x10bc1088dad08a2 0xf5e2288c1f17ae 0x2ac3008de70dad 0x3b7629885330306)) (q (w 0x379c0c186d70a69 0x27476e8435086e 0x7c012815303c2 0x185423785010962) (w 0x34041a48f190762 0x7e460f8d031db6 0x2f5c15684510caa 0x114460f800f07ae)))) (q (q (q (w 0x7e41eb8c8717ae 0x1f5a156c4510caa 0x29c43eb43d79cfe 0xf5c1d8443788a2) (w 0x264c1d043d7886e 0x30041bc8d2d0176 0x84447486130fae 0x11441eb842f0686)) (q (w 0x10de6308ce487af 0x31c55682ad14d5 0x264e108834308a2 0x29ae51980bb0249) (w 0x40b424b802d0761 0x1144309861d1a02 0x7dc141402d9326 0x12c30080ab198e))) (q (q (w 0xdec73e86230922 0x3c0fbc4351656 0x343c29986d30306 0x190c2758993086a) (w 0x31442288aad18b2 0x1f546db87dc8c03 0x226a5ebc0750fb2 0x1f2c3ec8c018b72)) (q (w 0x12440808bd70fbe 0x1f24275800f06f6 0xca4300800f1c0a 0x114462c8aad18a2) (w 0x18061eb82ad1af2 0x1804139802d14d5 0x1252300c2ad09d6 0x2cac0928c4118ae))))) (q (q (q (q (w 0xdec24b834a94d7 0x1b4c0fb81828697 0x264c21a8d0f0a66 0x7de228846d1a02) (w 0x1f643ef8ca30fb9 0xaec69e86910a67 0x14ca0a9c15303be 0x87404b818300ea)) (q (w 0x345c77b85e103ba 0x54c25883b11b86 0x1234022804b03ee 0x11b407b800f0696) (w 0x184c30e864d1a02 0xab46bc845114d6 0x18044c983d70aba 0x14040168d7a812f))) (q (q (w 0x314405d84970762 0x3604b8993001a 0xd2a016cb2b001d 0x3b6c075800f023a) (w 0x1de2006c00d1326 0x3423886131656 0x12c204bc99308a2 0xec42808d7b0186)) (q (w 0x184c30a81f9012e 0x11444c9800d08e2 0x25e4b987dc801b 0x12cc5c780bb8fbe) (w 0x137c26e84d70762 0x138462b400d801a 0x12fc48140c389b2 0x54e4b988eb10fa)))) (q (q (q (w 0x54e0a984d312e5 0xa120efd0c71065 0x378a0fbc63d21fe 0x296c41e41e983d2) (w 0x2e9400d8f2a843b 0xab62c78b531966 0xd2e35383150d61 0xfe21ebcdb311d5)) (q (w 0x142c35344b182f6 0x3c5a26cc64d0cde 0x3467b8f191a86 0x1b94744875c89bb) (w 0x1f2a299c0db025a 0x1f743e987c9003a 0x85a2f0c2e305ce 0x1c8c14346019752))) (q (q (w 0x188c14347798726 0x141c71e49038c26 0x7ce35c81f29327 0x141c4ab83c5118d) (w 0x230e31988c2918f 0x19f433d83c10b3d 0x29ae61e8d7e94b7 0x2c2231bc9030c6d)) (q (w 0x3a5c4464b098966 0x83c1098990911b 0x198c2c78d268427 0x2cae33e8dd10cfe) (w 0x220a5ebce990a4d 0x7fc0184c61832e 0x139a0d2c1a50ab6 0xf1c2d941ff878a)))))) (q (q (w 0x321e2658a1c8b67 0x382a1bbc42706ed 0x3d943fe442789be 0x114c1d84cf7a062) (w 0x343e134863088a7 0x3bf44d88e4b21ad 0x345e06d84f30216 0x377c696c0ed001d)) (w 0x3b41434d3d9b3e 0x1be03783769a87 0x1bbcba91805 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(5,100065759912069),(6,123709488275657),(14,139103321989303),(16,959350842464444468),(19,1139534415212847257),(20,116561655931021),(21,98417364869254),(22,74357239909522245839634564),(23,120960574595205),(25,5839167540),(27,47832446869511),(31,2619698896935246463015),(33,8818480512723420586124),(35,968374535467376775),(38,126457260597391),(40,139102516093015),(42,90720447963284),(55,932355636938809479),(58,76472860093842898354847876),(62,110511187443849),(65,720660062951505936),(66,594280739471172763566899650624),(72,477902587829124466117000102020),(75,16912474204),(76,4132331908230449299472),(77,77380144848943670346965168),(81,6166050611981872510118567300399137),(82,9076622334260735811609),(83,435807790236709231395010084996),(84,62871743399174749788635270),(86,1652882090032988199),(87,9445881516150522241184),(90,69825297080375),(92,633902378470293668717298966711),(93,17047715932),(94,140204712927451),(95,609140252142318315476731732115),(97,9335065932723656401095),(116,84122639949876),(118,117107988783156),(119,84122639835188),(121,6752080344761731047497),(122,117107988668468),(123,684629066775560245),(124,954863736451145863),(125,116558434312245),(126,954845044417790005),(127,450407795855368217),(130,1080995317645107374),(135,423386198628032519),(136,1876080),(137,84023517582450822507331602),(154,486445391383535689),(160,9445872500154503340192),(161,4612194980717128228937),(163,905311496300576916),(168,16979255381),(169,4686036001306939408446),(175,1157557610485874752),(203,11611185204),(206,11074052148),(207,15369281588),(208,846771847970201652),(209,9003042538399747907636),(210,604183958513249633632395526277),(211,1031441424602669108),(212,1026915284114505781),(217,4685936913317500477465),(218,8523364151435908800665),(220,792729752691744903),(225,1040437629076996246),(226,8523364136589078970500),(227,1035932929870848134),(229,9076622325469475291268),(235,1148541614467727558),(236,450392401886986246),(237,4648863265240792809516),(239,139102583947348),(244,55531914272813),(245,69827176177711),(247,563017027187785773),(249,9408979022450968158381),(250,76171329511625752029855796),(251,1139516820543406132),(252,9076811512392852299977),(255,1135030266232520913),(257,14942191480071398768646),(262,30239925592079),(264,1013427027905683604),(265,61026586763311),(266,38387453335714109019439118),(267,127005875159092),(268,860291443818004616),(269,8322211925),(270,76473413482649907813318708),(273,9445881510652964102334),(275,5172633493306766826251792895574064),(283,7583834129),(288,9408852905718818807991),(289,9445881522747591958688),(290,1139543209829392544),(293,16174760113),(298,4058747614811174461495),(304,10847144912741254455302),(305,1819524076835577921),(306,12282388532),(307,12550823988),(308,12013690932),(311,626472017819337755739647475859),(312,69520835587228885514117270),(313,83572884037685),(314,9445746393866841956512),(319,103914923008052),(320,103365100077108),(321,1098981675118133300),(322,1098981675118002228),(323,1098976176620339252),(324,9002857882567748780084),(325,572019281593229374),(328,495452589698260999),(330,25995041347460474903658517),(334,1148557009174143191),(335,74357129229051205103542439),(337,104465886920854),(341,1107989974219931700),(342,37783101282031963457568812),(345,238708374114566149),(346,69822948237338),(348,9445746393866841890961),(350,138001394286764),(352,138003139313814),(354,106115557187636),(356,139100906020916),(357,106115557072948),(358,9445872508949119631412),(360,139100905906228),(361,105565935550637),(363,1135011022429847605),(373,4648867771589467684908),(374,1139537709519003701),(377,106115691372716),(379,1148556456263917743),(407,314474553005990649944881946668),(412,4686036006255144214590),(414,1004359347591594057),(418,4612194981816304066613),(421,77078245480485829779923105),(422,1031444175731146949),(424,1031444175261311109),(426,17593863946245),(427,4612194980716322824212),(438,463918594066161671),(443,968378385771298868),(449,631424986976031819071848169606),(451,42373807876989526996551201573250941062),(457,134705074331846),(461,4990022472863264430258459691393032),(462,3173168772590046748692),(463,139096341798996),(468,224306412503116),(470,77380587606847829990662357),(473,3800421132488084480022),(475,51132458672198),(476,563017030140936269),(478,633901773527669425848630968480),(481,1139543211977121952),(484,9445881522747592056992),(487,1769943792292634630),(490,959377231817392261),(491,314474552969038610054706028588),(495,69827377635407),(498,38387453479846891496267846),(500,1153054008711561404),(501,572019280922140745),(508,1148550409083945012),(510,9408807865323961368719),(517,1646692),(521,508967237811183693),(522,12818325529),(527,68727664812117),(528,33853243727977340482420752),(529,76775866442592142153121844),(531,9335047914476721348704),(533,77380587521267341570089105),(536,1139543211977195725),(537,14610384306913283522592),(539,609131486950461216205479379079),(542,554659404806737431020709216392),(543,1080987069898621072),(544,1026937826451808308),(551,14351972260597132320786),(553,117112150016204),(557,74357940935342691024519315),(560,563012082606972981),(567,120960574849172),(571,454903699236659205),(574,572025877320769606),(575,1148554809278390455),(584,122060220711062),(587,1013428127551529110),(592,572019282331172911),(594,633902378470275654319527960798),(596,1008928926910283980),(597,1040432131183157383),(598,9408947489558740263112),(600,9408924951215208538164),(602,2555823798538430366061444473651232),(604,38084963779533401053650969),(605,37782363340203724858834988),(608,436895898267099168),(612,1148557008301646014),(620,1153061708313092311),(622,9335137992516717682876),(628,77380550722358634616578249),(638,1148557009911996468),(639,4649007398023202455628),(644,631417429972079537683868942489),(647,1108007568553976006),(648,7932924201696448471150),(650,563003285440143392),(651,609136020865038153478327918729),(661,454916894382825492),(663,1463717709329129476),(665,16118796218247631296296920847959080966),(672,213861857525859),(675,4501496501875354517541),(682,42374274409554657715039705481042378904),(683,117111747141780),(687,69827377741871),(705,140754199961652),(716,50583239565332),(718,69827377799213),(720,37480832969667857997201445),(721,37480722248663321169739820),(722,633901773564567414845756317716),(725,15053106167432971141196),(729,1135039063399211180),(730,1135037413527888044),(734,37782363308677425270931460),(740,56630687965263),(741,20937612838337926415639070233078210578),(742,38085258954455229361668140),(744,40133852315665),(748,77380661434359820211380431),(751,27808430148951556166459412),(752,572025328839942191),(754,1144046262788145343),(758,436900846270685201),(764,495452590638030895),(765,990909030103826484),(766,1153060607929049303),(768,1040449723704574004),(779,15368847432),(783,124807321936022),(786,1139541013222342862),(795,1153058404811571252),(798,16980549684),(800,16443547700),(801,16443416628),(811,3800484196624749502471),(813,1040453574142926980),(825,74357940935341591244529842),(827,37782953708079925550268453),(828,999917327528419481),(832,292764215503224854),(833,77380660758732454326886425),(839,1153060608667254972),(841,46733204037657),(843,117108727029910),(844,463922444504342535),(854,1153061708313116862),(855,9298185943824139460677),(866,139104932864213),(874,1107991623890296884),(877,4685981960860659458085),(879,213856219611140),(880,53332018872340),(881,216055242866692),(882,218254266122244),(883,563009333559468052),(884,213858904293420),(885,222652312633348),(886,3318039),(887,224851335888900),(888,959351393092788276),(890,27203708975707365537128454),(891,3318025),(892,3350793),(893,905329638242435217),(894,3318029),(895,3318031),(896,3186967),(897,3172948079714691497988),(898,3252503),(899,1842001386330562566),(900,1153060608666992819),(901,3350807),(902,4686035998007800537120),(903,12885696545),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(911,3252519),(912,77078356133924276428005582),(913,122060220711091),(914,3350823),(915,216057927548972),(916,14646976032994075500562),(917,217707194990636),(918,213861052039244),(919,222105241501740),(920,224854020571180),(923,14610325736477352624144),(925,167681563672652),(926,216060075294796),(927,220458121805900),(930,3350847),(931,1139534413736181812),(932,125906699059252),(933,3252549),(934,3318085),(937,314474553079777633937912414280),(938,3318087),(940,222657145061452),(941,2039910),(942,217709342736460),(943,1000293939306824141793743487026),(944,3318111),(945,16980295765),(946,33853465129440271045066768),(947,56629077106735),(948,74357977846845786440712392),(950,1139543211641413805),(951,1139528367697477686),(952,56631627382820),(953,8449568160240133120050),(955,140202833862860),(956,8191322751509583790132),(957,1955562061586669551620),(959,37480722248671019093557292),(961,27203930345656096844718084),(962,4612122914325856264217),(963,963886881375723584),(965,1148557005885464628),(966,77380587588826834210037908),(967,9372026958920956649616),(970,4685981958111478079561),(972,2089303610390326816050881071562756),(975,792728653314195589),(982,35737684877334),(995,69823350890521),(1008,1139533859148005463),(1009,134702926586022),(1010,9002979488005300076596),(1011,1098976177224319028),(1012,140202699579596),(1013,8264825944947502260245),(1014,51682885181459),(1015,572019281995980887),(1016,76472860116370242340880544),(1017,139654687866952),(1018,139104932864084),(1067,77078356169914583492591688),(1085,463922444504809545),(1086,69827377741886),(1087,73751559406502081165688884),(1088,563012081533165641),(1089,140200686117036),(1090,69825297276990),(1091,9408852908468268966041),(1092,46732935602201),(1093,9445881522746920943823),(1094,30225543850852327656562692),(1095,6571810230749138735093132105924657),(1096,391843406298685460),(1097,572024230469492798),(1098,1153061706769506511),(1099,1148555906574876724),(1100,139104664338552),(1101,572017630178107414),(1102,1008923427472613428),(1103,34088551882774),(1104,1148557009912430812),(1105,9445881522748330311893),(1106,37936708091909),(1107,1148539965200285846),(1108,84122639843380),(1109,135802303709236),(1110,139103321391191),(1111,3557179417),(1112,59380405968901),(1113,3542202753600629358668),(1114,60480052568134),(1115,7858979576871375118373),(1116,990909030103982132),(1117,1157494381789249600),(1118,69521167687169556727668870),(1119,106113677860960),(1120,689133215487361088),(1121,1148557009912299708),(1122,1148557007965921332),(1123,9408852905719288570009),(1124,1148518522239320087),(1125,16979533911),(1126,8191322753158112985223),(1127,463924642991120452),(1128,100063611781174),(1129,454914145604149284),(1130,2039880),(1131,983112),(1132,136902083379264),(1133,105561170149440),(1134,110511119958040),(1135,616563056195096252046170423348),(1136,69827377872990),(1137,139104933036257),(1138,572017632124526614),(1139,968384434159108228),(1140,9003024534998502449353),(1141,69827377872958),(1142,9445881522748867313852),(1143,76472860093849492673151029),(1144,4686035998007800373303),(1145,9408979022453115945148),(1146,2028481149447986733830678185058374),(1147,12953534641),(1148,30240126828564),(1149,1153054008711544992),(1150,626470203840308021488631947316),(1151,9445746396616157946057),(1152,1148557009375502524),(1153,135800693096500),(1154,4169256924872385413126),(1155,21104030014086741649686830087330144260),(1156,3320765255823988736044),(1157,140754200461527),(1158,118209782366343),(1159,140754200207543),(1160,117110606028852),(1161,117107988676660),(1162,1107986125593690175),(1163,212951378718396210410770571270),(1164,9445872513898734166068),(1165,1108009218089869447),(1166,1121517267924459668),(1167,1148522370866495638),(1168,1148524020133937302),(1169,495452588758982663),(1170,1148557006153613364),(1171,1107986123714617407),(1172,50583239294995),(1173,1035942826683719814),(1174,572019281996005438),(1175,9445746392767196111008),(1176,959382182505422900),(1177,9445872508950931939516),(1178,100617327526020),(1179,453136229485999194528797089862),(1180,140200551833772),(1181,563003285440184340),(1182,7822144650911939199040),(1183,7895931627206777421888),(1184,76473782561664169179316385),(1185,69825498669118),(1186,116010759012502),(1187,1139534415481462938),(1188,9335137992517187403981),(1189,88255274419400942658158596),(1190,454910295165534213),(1191,140204444647617),(1192,1148557008301629628),(1193,2292167330482734923580456246067206),(1194,9002993009801110864020),(1195,9408852905719489896601),(1196,34155475169369098644021280),(1197,968358042658717828),(1198,968361891083772052),(1199,84122774044758),(1200,968374536339898420),(1201,436899746289295377),(1202,100615582834820),(1203,572010484829126688),(1204,31133455808768451700531209),(1205,8389607521),(1206,68727060865116),(1207,2535568621801959056138523656634372),(1208,14832083066),(1209,8523849820),(1210,571992890495352870),(1211,9482747966750613733440),(1212,1463724857429893124),(1213,110621361578704934185582662),(1214,33854018585810625662386222),(1215,34156213048132648741224464),(1216,563003285574180917),(1217,391851654649405462),(1218,139100905914420),(1219,3691421732),(1220,178676679950412),(1221,68727060865060),(1222,572010484829143110),(1223,56628540219439),(1224,34088551882790),(1225,9445881507353758130336),(1226,486444291267928132),(1227,631423173033954123608812273836),(1228,140200014872726),(1229,125906699345972),(1230,1148557007093506231),(1231,571992890495377446),(1232,50583239802933),(1233,53332018872373),(1234,16712114228),(1235,8412616123095850721344),(1236,4685909894469454929945),(1237,8855464076159572877366),(1238,508960090381426720),(1239,436900846203641888),(1240,4685909891719534927897),(1241,68727664943149),(1242,572025879736623159),(1243,83015275585544),(1244,117108257234996),(1245,454914145604223049),(1246,25691813696313193794682884),(1247,508960090381090833),(1248,8855464086055177527368),(1249,4990022472863264961743147158880390),(1250,9408852908469007163545),(1251,98531513046213137300832328),(1252,8412616117598292582454),(1253,68727664648261),(1254,1098981675453677620),(1255,1148541614467752086),(1256,563017031214735452),(1257,8254824468),(1258,563000536660877337),(1259,3691421716),(1260,454914145604149268),(1261,508960089106333764),(1262,37783101264013718066831385),(1263,72543961396629103543132180),(1264,4685959439013628117054),(1265,106115557081140),(1266,8389361747),(1267,68725651447876),(1268,4169401060404647960601),(1269,454910296977907782),(1270,609123930057148818479163039817),(1271,74357940782199408342237236),(1272,382835108740366361),(1273,508960089911664672),(1274,900799097895395409),(1275,69825297104947),(1276,436895898602676297),(1277,391858252256043033),(1278,53332622876704),(1279,572025879736918108),(1280,436896998315434009),(1281,122602056810528),(1282,81915763957782),(1283,633902378470275652120437309614),(1284,9445746396066402181280),(1285,30240126844950),(1286,1098995421160382485),(1287,139103053717710),(1288,9664471073),(1289,29138735996936),(1290,1013427027905249413),(1291,8389304340),(1292,247727118711201797),(1293,68725986730009),(1294,68725651185684),(1295,3691421721),(1296,74355690090206353730830356),(1297,1031445275242340485),(1298,75566940623001156706558099),(1299,9408924967160811864116),(1300,5839167541),(1301,508960089911664705),(1302,5704810549),(1303,17046675548),(1304,33854018585804027250196524),(1305,1108007568553975958),(1306,1121518367436062918),(1307,110511657263252),(1308,8855464059666898124824),(1309,131956697178221),(1310,131947905556553),(1311,131954817900625),(1312,508960090515800137),(1313,132504573739080),(1314,563012082338439233),(1315,68725987065873),(1316,120960574455877),(1317,1098996520874180756),(1318,4362469401),(1319,2361467000100808409132),(1320,68725315903541),(1321,60480052420678),(1322,495452589698629654),(1323,9445881489757880590388),(1324,68725315903513),(1325,13429792702691701194796),(1326,954846694020915332),(1327,4686036006804833181781),(1328,117111411335220),(1329,508946894765105169),(1330,572024230469492830),(1331,1824004580007124998),(1332,140754200477909),(1333,67294743462145358904603691075447914528),(1334,117657945956485),(1335,77077544414117043620905126),(1336,1040455223410835663),(1337,1108009218089869510),(1338,1108003719121903763),(1339,118210789040275),(1340,454910296507842580),(1341,968374535333134468),(1342,9408965501208202059959),(1343,563017027993190445),(1344,60480052568102),(1345,8389607509),(1346,8523849813),(1347,1107994922022486151),(1348,77380550627781392973037775),(1349,38387490413869084560539692),(1350,2555860939762476901350322098241609),(1351,91819959591047),(1352,572019281996062758),(1353,9002812836675132104756),(1354,495452590437032015),(1355,67627347927110),(1356,1031442526463230085),(1357,9445872500153832251552),(1358,125907034923060),(1359,9445818456958974992544),(1360,68727664943205),(1361,609136323133165828765366542398),(1362,4990044759106894406187790411268144),(1363,105011884302430),(1364,563012082606833700),(1365,87971199107205),(1366,990909030104334388),(1367,9445872497404247441460),(1368,68726255427657),(1369,56630687752199),(1370,463922444504735766),(1371,109408319979558),(1372,9445602263833748177041),(1373,1148524020133584948),(1374,103363288014900),(1375,563003286044188752),(1376,8855401035659521876039),(1377,463918595878494230),(1378,508946894630887441),(1379,968391031027605556),(1380,77380661420849018577494191),(1381,83570937364504),(1382,1148554808607285441),(1383,1098994320172810292),(1384,8892344059559316553780),(1385,1139528367697231896),(1386,9445818439363969941556),(1387,495452589698654246),(1388,1144019871287713966),(1389,9445881521099733713007),(1390,74357793419941843433873586),(1391,9445881522744773197999),(1392,1107986125392363572),(1393,563012082607030355),(1394,1139547059529613432),(1395,1148541614467727510),(1396,117659959222405),(1397,100609542119447),(1398,4685981958108189401125),(1399,77380661425339424266764448),(1400,508966136420106257),(1401,1148518521837371444),(1402,56631627399206),(1403,463926292795432998),(1404,4612194980716792684617),(1405,9445881522745175892020),(1406,1121520016569147575),(1407,8855337954478413062225),(1408,116558434312327),(1409,563012082606710829),(1410,1139534415078768788),(1411,68725651185689),(1412,1153045206041075745),(1413,139101174472878),(1414,123315119578146137243762764),(1415,9076694401206528942132),(1416,1108003719121936531),(1417,5172623587974540044265836049186988),(1418,77380661380305078736838828),(1419,123152148201544),(1420,309519165997544756919897989124),(1421,1121499673590530100),(1422,1148518522240204950),(1423,572019281996005446),(1424,4612194980715517452305),(1425,5704704053),(1426,4169401060405856100425),(1427,633902378470275642222282490038),(1428,633902376145341804362129260566),(1429,309519165370188809832652644356),(1430,9371972920119111884869),(1431,968374535937269895),(1432,824246703007793284),(1433,1098976175546474548),(1434,1098978924325543988),(1435,1139511320971878452),(1436,100616522317956),(1437,279803768650386851059879829536),(1438,1148550411231920335),(1439,42540427933790804778730348264128422098),(1440,67625804152854),(1441,572025879736737840),(1442,38388006967739144835907630),(1443,1085491220019945617),(1444,131400163344446),(1445,98410451886102),(1446,117106310848599),(1447,1098981675117879348),(1448,14905541237433833087008),(1449,563009333827960868),(1450,959370086669557812),(1451,563005484463366169),(1452,508960089106317320),(1453,53332018651161),(1454,314470321470447071964445335577),(1455,46733808017428),(1456,140754200223957),(1457,1026899887461793857),(1458,106115355779217),(1459,1787959290313760772),(1460,1837530776884428881),(1461,9002970490153102155909),(1462,9408911456361728368806),(1463,463926291318824992),(1464,212944427136656475319624056836),(1465,3173083187703512612868),(1466,47832917008403),(1467,34088551653395),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1471,633902378470248625024578281678),(1472,106115690905654),(1473,1080994217999442092),(1474,279796514173028354265251504134),(1475,15053106176229332672544),(1476,563003284903239712),(1477,13221855373),(1478,77380661434362020106969276),(1479,1148536116775346377),(1480,1139528917520589001),(1481,222652782518278),(1482,572019281996062790),(1483,69822679752751),(1484,1148557008100139191),(1485,1139534413736124468),(1486,508960089911697440),(1487,563003285440167968),(1488,69827377897573),(1489,35737684877320),(1490,8389361723),(1491,9408965508355497582782),(1492,118209782145156),(1493,69827176046639),(1494,572019281391910959),(1495,9408979022453853921468),(1496,1040453574143418569),(1497,25390246441303524050518020),(1498,25390246441303524520402950),(1499,1148557009375387855),(1500,1646694),(1501,9408924967160811806772),(1502,2292164853695851285129792976248857),(1503,10847149441632870776838),(1504,68726255427661),(1505,56631425687559),(1506,56631627227183),(1507,59380540940324),(1508,436896997912944662),(1509,463924644064911433),(1510,463924644199129120),(1511,1139516820878950452),(1512,2271810629665761341908344792809481),(1513,59380540940356),(1514,14610393316862055751712),(1515,64684910555972235048960032),(1516,9445746397715535290528),(1517,55531578957860),(1518,131406069620886),(1519,787368252881775604444546121774),(1520,1013427027972497541),(1521,117111142899764),(1522,69825297129531),(1523,9445818456958840709280),(1524,31133049948873632765902864),(1525,59927746158624),(1526,9003002018100078477460),(1527,13490077833),(1528,572024229395554336),(1529,68727664844845),(1530,69823350923296),(1531,68726725320772),(1532,108312969494662),(1533,68726255132717),(1534,563000535318634528),(1535,5172638446277990141194655717916862),(1536,4685981958109330333718),(1537,968378385771446324),(1538,328793011515498503),(1539,74357129229057801099329671),(1540,118207567093831),(1541,35735805804564),(1542,69826370846779),(1543,1135030266232520901),(1544,76171329655755785862004884),(1545,9408979023553701355727),(1546,1148557009375207476),(1547,9408979022454189686972),(1548,105007051874326),(1549,1148557009375043636),(1550,3557064729),(1551,968389382095954055),(1552,83568588398613),(1553,9408979020803646873652),(1554,9408839394920943370390),(1555,50583642480708),(1556,9408947495606255362220),(1557,68727060791341),(1558,34088820334614),(1559,8191322725117680476198),(1560,73752887671172173986431108),(1561,7933036810931673383044),(1562,7933059321779763331124),(1563,77380587633869974691758132),(1564,74357129229057802105979026),(1565,97926681115942210632744964),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1108009218089869462),(1569,563012082606932016),(1570,9187564039927511089359),(1571,572025878998425662),(1572,563003286044188704),(1573,563003284902903825),(1574,68725987065888),(1575,137999716352052),(1576,120960574447668),(1577,9297978721614351212598),(1578,29140346839060),(1579,981902929958609095),(1580,968391031362986036),(1581,138553499295951),(1582,633902378359595187678180262094),(1583,116009483796532),(1584,1148524020670701620),(1585,126452360945775),(1586,4949472508331970144641943371546677),(1587,4990042282926392553294461639114884),(1588,1148557009375371469),(1589,436892599463739424),(1590,68725181661209),(1591,62871263855890825760309384),(1592,563005485335814217),(1593,1067478469435760772),(1594,110511120121880),(1595,463906499438460975),(1596,463924641380319239),(1597,2089231806845254059076751080964100),(1598,56631426162767),(1599,9799082121),(1600,1787969185918369801),(1601,35737148006417),(1602,999917328870596761),(1603,68725986730004),(1604,10773353456489376153604),(1605,123705327009937),(1606,1076486768202145926),(1607,131405062922374),(1608,1013431426489106636),(1609,572019281995808830),(1610,16711024712),(1611,436900845800595473),(1612,53332622876737),(1613,69823350890528),(1614,77078356178959722744570049),(1615,9408979014206107541697),(1616,2619698896935045136423),(1617,572025879736934494),(1618,140204444647649),(1619,4686036006804967432240),(1620,968384431541919796),(1621,4685981958111746515017),(1622,139653010940109),(1623,572025875844210733),(1624,53330676416537),(1625,563012082607030340),(1626,68727060865092),(1627,454910296508121096),(1628,609136020865038158979241525385),(1629,98531217821736868141146180),(1630,436900847076106313),(1631,572010485164662857),(1632,508960090515644448),(1633,139104933036225),(1634,968382783818088601),(1635,112162870763652),(1636,968384431072108596),(1637,609136020496080754009288392838),(1638,74357424376962982666748038),(1639,9187514494832574906515),(1640,508963389319012425),(1641,97926681115946059326627910),(1642,1153061705292709940),(1643,38085295888482371839295534),(1644,968361891083649159),(1645,87971199090823),(1646,1974374),(1647,9408924967162288283820),(1648,959367336950964276),(1649,55313042283370591749333065),(1650,1108003720128938134),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1653,1008927827197329615),(1654,1121517267924459716),(1655,9445881505702342967468),(1656,454917444139032612),(1657,9408965514402811355326),(1658,1040449725516685447),(1659,117659958190103),(1660,563003285842878496),(1661,9445881507353758081184),(1662,52232909922324),(1663,572010483352526873),(1664,1098999269653364869),(1665,1121517267790217349),(1666,68725986951193),(1667,122602056753184),(1668,29139205824534),(1669,53329870921750),(1670,10268852361),(1671,75566940623001156504936500),(1672,118209782268051),(1673,68725651185700),(1674,8302025742198261358725),(1675,38386973832958183657906197),(1676,959348092879904869),(1677,8449545644995674964101),(1678,75321446023236),(1679,76775202269755489650253956),(1680,110511187476628),(1681,1031442526463664276),(1682,1148557008569901247),(1683,3689610048812018343940),(1684,9187478466036428349572),(1685,1108003719927685270),(1686,959348643239854132),(1687,76775866352539395421782166),(1688,1098995421161300116),(1689,1148544913002610895),(1690,9408960992110882447510),(1691,1121499673254854708),(1692,77078097798420454123036742),(1693,1108007568553951367),(1694,1031441424938221620),(1695,8892344070555909496992),(1696,1108003719927357575),(1697,9002970472558433034292),(1698,436889297707253777),(1699,633902378359608698477062373582),(1700,9999654962),(1701,138003609215111),(1702,77380661402831324217852123),(1703,4362584089),(1704,572025879736934462),(1705,77380661434359821083853020),(1706,968358592548855860),(1707,4362469393),(1708,633902378359595188228338614447),(1709,1121518367771648213),(1710,77078356160951921304854741),(1711,2089338270595290063989420543066116),(1712,77380587539285588571758798),(1713,1153060607123661005),(1714,571992890495352854),(1715,10847149437785721061430),(1716,508967235931873297),(1717,37782510945688110338940960),(1718,6510092350),(1719,8228180212511533465736),(1720,7933032307332046069895),(1721,609136020754357694537387278470),(1722,53332488618001),(1723,990910129816936500),(1724,1031445275377049801),(1725,1108007568822427798),(1726,292768062317453333),(1728,7932955736241568268438),(1729,10847144912743133528070),(1730,1148541613930717359),(1731,91816133935174),(1732,17114833145),(1733,1148524020133838998),(1734,139104932782273),(1735,9445881510652762874046),(1736,7121222419309793493125),(1737,959364588171894836),(1738,16980295892),(1739,9445872506202152755387),(1740,1098984423897276468),(1741,999917329071923353),(1742,12012920852),(1743,125906363514932),(1744,968384433085481113),(1745,423386197419933718),(1746,563012082607071317),(1747,2089249138005804045390101610545156),(1748,7785390790849267400756),(1749,1040435979809603750),(1750,968391031631978620),(1751,125359158239381),(1752,309521885564075998830773026822),(1753,38386715538020300621275180),(1754,2039908),(1755,563012082741321796),(1756,4612235519709502054470),(1757,83569393803297),(1758,508942495712141344),(1759,68725986992196),(1760,71636529450430094686429326),(1761,123709689569481),(1762,1071983720075411639),(1763,423386197889835033),(1764,8389386331),(1765,8523849825),(1766,1139536064412590180),(1767,999917328065290393),(1768,563000534513369133),(1769,131957436235919),(1770,1148524020133707923),(1771,15089819498398605377561),(1772,1031424930250530868),(1773,1107991623487602863),(1774,14832099453),(1775,117110270369844),(1776,9408852905718818726041),(1778,106115154436246),(1780,9076667379610442629286),(1781,1117010369560707136),(1782,9335065929424986906676),(1783,118208238657684),(1784,1080987616432824385),(1785,1085491218207965344),(1786,62128917061649),(1787,1148550409084174508),(1788,140754200223796),(1789,968358042658816132),(1790,1139537163924217958),(1791,9445746381771072995481),(1792,572025879535558743),(1793,68725986951200),(1794,1148541614467727495),(1795,13745237663752),(1796,720660063086346375),(1797,1139533865389334624),(1798,1112515566226948150),(1799,633901168695811224612172914893),(1800,9445602264932789985425),(1801,9408979023553701093565),(1802,1153045214430617760),(1803,508960090381426753),(1804,69827377619015),(1805,1148557009173881015),(1806,69827377242133),(1807,87971199090821),(1808,1139534415213011092),(1809,9445881518899099844731),(1810,72543961342588656793755713),(1811,454892702778163205),(1812,9408979023553500029150),(1813,75566940623003356736667826),(1814,1153060606586691772),(1815,38387195238944507204976679),(1816,463918595274121235),(1817,53332488618049),(1818,56629546967087),(1819,9408852905719624155286),(1820,84122438541444),(1821,495452590436966473),(1823,391843405828882440),(1824,77078356151936474907336882),(1825,1153045214564819104),(1826,1139534415615705294),(1827,139103322218702),(1828,54432000286740),(1830,279803768539697356875224891396),(1831,4686036006804967399511),(1832,3394583758416736583686),(1833,1148541614467260563),(1834,4685981958111545188425),(1835,4649011904371877331020),(1836,508962289807368260),(1837,508962288800735305),(1838,8117535783463566106676),(1839,1324114371378864147),(1840,14942110415278106107910),(1841,968361891083739188),(1842,1013416029299310728),(1843,68725986893841),(1844,1076457079710187656),(1845,139652338819167),(1846,8389492833),(1847,1080917243191697440),(1848,53332421533776),(1849,62127776063527),(1850,563005484463398985),(1851,1148544911525994674),(1852,307043285955912527111399260236),(1853,122060220457095),(1856,4686036006805437079607),(1857,572017629976780822),(1858,572025878663061551),(1859,38386900045993434027507756),(1861,8302003220901925413017),(1862,563012082338439193),(1863,463909248888594464),(1864,3763342978061292322820),(1865,1144037465621504206),(1866,117108257243269),(1869,1139548706716352662),(1870,2656412220204165152772),(1871,2576175538829759720132764454305838),(1872,4685972942113311342617),(1873,2140065532221906542598),(1874,508967237542551600),(1875,35737685041177),(1876,87971199107207),(1877,72844274660405758038933557),(1878,824246703007875204),(1879,8993669139),(1880,68725987065921),(1881,633902378470275650470700359870),(1882,1876040),(1883,572013781216305199),(1884,122060220588179),(1885,633901773675279406685503455420),(1886,9002970478055991173172),(1887,9335065929424986906758),(1888,968389931113570457),(1889,3689587533012904591366),(1890,3136185197056112009221),(1891,572024230469533775),(1892,77380661402831324217827543),(1893,105565801275445),(1894,55528894382125),(1895,1783478785128718412),(1896,572025878663061566),(1897,8389304373),(1898,9408965508355497320620),(1899,27203967239142594794635270),(1900,1324114369768120326),(1901,990909029500002437),(1903,391847256133115929),(1904,572013781216280623),(1905,1139542655241158743),(1906,9076766458802244731033),(1907,255033179546553311831286497284),(1908,9076901588234025877654),(1909,382835107062530056),(1910,314474553079813667132507897902),(1911,140202431144086),(1912,549493036447866899),(1913,8301994206003068993669),(1914,959354691828908165),(1916,1144030862041358423),(1917,9445881521099398504638),(1919,391843405828792327),(1920,1144031967324389497),(1921,14228070487),(1922,9408979019154983493822),(1923,959350843269759108),(1924,8302003219252859297939),(1925,968391028141875336),(1926,968374535937269896),(1927,77380144799410672321093833),(1928,59926940852244),(1929,572008833883758630),(1930,391851654649405465),(1931,1139534415213011140),(1932,1139534415213011077),(1933,999917327058518166),(1934,572025875709927444),(1935,1315079681447600149),(1936,968378385771577497),(1937,688320655740154108318809391110),(1938,3689587533012904648710),(1939,9445881510652964200638),(1940,38387564173826530413649952),(1942,135802303840308),(1943,1035941177416278183),(1944,8523849836),(1945,4612194981816908029997),(1946,4685981954812271992864),(1947,4686036006804967137335),(1948,122602056712224),(1949,35738087776288),(1950,3959857172),(1951,495452590168531017),(1952,4685981954812607651913),(1953,46733808017433),(1954,563003286044237904),(1955,34156176249234388490338350),(1956,720660063086321799),(1957,116004651442196),(1958,454910297112125460),(1959,17114986961677228093904426061900455940),(1960,77078356174465470442488028),(1961,563005485268770889),(1962,14362312789),(1963,3959857188),(1964,572024229798355023),(1965,454910296507981844),(1966,454910296507981849),(1967,572024230469304367),(1968,563005484866117705),(1969,572013783632502857),(1971,436891499951816712),(1972,69826370871355),(1973,38387933104204405648506956),(1974,68726725271643),(1975,77078356129421226556498138),(1976,1139528367697559616),(1977,8389492795),(1978,4612194981816908292169),(1979,62126769553453),(1980,508967236401504301),(1981,62129789599789),(1982,53330676531225),(1983,3763397025106856566790),(1984,508963389318815791),(1985,563017031214809165),(1986,52232104517700),(1987,1819524072808636460),(1988,9298240002418736619617),(1989,14646994047940528488452),(1990,572024227046481959),(1991,67627347927078),(1992,77078356151939223887921345),(1993,125352849416305),(1994,56631426015279),(1995,3726656680789191073817),(1996,30226466282644251840389124),(1997,905332389907071057),(1998,6510256181),(1999,34155917900213722808369156),(2000,62128782958640),(2001,633902378212016725990781411528),(2002,42540468503563585849316579985233526996),(2003,572025876515315765),(2004,123616465476733266517180420),(2005,441403896880578610),(2006,2039920),(2007,83569729634328),(2008,963878634367688837),(2009,8389361755),(2010,8389353557),(2011,6715186868710013722689),(2012,1148557008704381135),(2013,1121520016971980998),(2014,572024230267854903),(2015,563012082606973001),(2016,100062269603894),(2017,68726724927508),(2018,572019282331312175),(2019,8449599697538193727694),(2020,508966136890007569),(2021,6752310062980900307046),(2022,9335052420825128517766),(2023,454892702509727750),(2024,1892452),(2025,125357815488637),(2026,2854842514969544029909340807686408023141564549),(2027,6752183940748373975134),(2028,9076667379610442629270),(2029,1148518521434718260),(2030,30226466255621552416792580),(2031,123705863905296),(2032,62129655373895),(2033,5704687621),(2034,9445881520549575532763),(2035,16710942792),(2036,96768164659209),(2037,9408695262138332397718),(2038,13429788191944442880044),(2039,9076694401208206639236),(2040,454917993894682649),(2042,802222928558244474498941788230),(2043,797199263834316873),(2044,138003005079700),(2045,2140029502324100734982),(2046,436896997912944672),(2047,123314603001751481291939888),(2048,37480722248671019093499948),(2049,77078356079876674463203382),(2050,563003286044237856),(2051,1013427027905290373),(2052,9445881521098123124919),(2053,38388006967722100727685126),(2054,562985691106353184),(2055,4612235519709502054408),(2056,110513133223990),(2057,77077322904563871630131252),(2058,51131653275669),(2059,9408852905719422787737),(2060,1148541614467227795),(2061,77380661434346623454306356),(2062,864796144500572213),(2063,1026867449788178452),(2064,680100174420918345),(2065,106113677393944),(2066,1819489987813892140),(2067,9445872508950931685428),(2068,237713202851774116047855476780),(2069,83023128215684),(2070,684630166488514613),(2071,572024230469156911),(2072,100061396803607),(2073,1876070),(2074,1157565304919687264),(2075,7121280978200852373639),(2076,116556286443604),(2077,4095609582160590848076),(2078,38388006891177951707627582),(2079,1974344),(2080,917576),(2081,140204712665248),(2082,138546049228892),(2083,2400521),(2084,572025877454987272),(2085,14462711280079942893574),(2086,40135731388433),(2087,1974372),(2088,5192923331761572614705250539577417),(2089,10201243669),(2090,91270472073265),(2091,9335088446873300566118),(2098,1085491219885859022),(2102,1646704),(2104,132506252427473),(2105,819738700769837077),(2112,1076464776828543126),(2113,1148518521837396100),(2114,1148557008704118973),(2120,88512363937812),(2122,1139543212782469326),(2123,314473646016437503046470606892),(2124,38386715538020300755558444),(2125,2515298598248603998723620597235756),(2131,436896996301938708),(2132,139104932864215),(2133,69826370822199),(2134,53332018855968),(2135,77380587633871624093409445),(2136,328780366661976081),(2139,680113367083835445),(2142,9408979022453518598337),(2144,62128917159968),(2146,62127776047141),(2148,1819524076029878304),(2151,69822218338743175975985174),(2152,1026935627428962436),(2153,900799092458987540),(2158,34155881069802362142638084),(2160,10805059646),(2161,119860794851527),(2164,1892424),(2165,9445746396615620960409),(2166,69825095983126),(2167,959350843269857414),(2168,117108257235078),(2170,55528894382085),(2172,139102919499972),(2173,391843407708028953),(2175,139101174472756),(2178,139650796011693),(2179,6715263401312416636937),(2181,9335137992516583301273),(2182,9445872497405590012092),(2185,6494001601646006837268),(2187,1139516821281890471),(2190,51130982113313),(2192,1035911484024823841),(2194,53331481927712),(2195,463926293466570784),(2199,6752080350259691896919),(2201,1819516376227176480),(2204,508963389520404559),(2207,10847149437785721086006),(2208,53332421566496),(2211,1837530776884461600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x348e6918c591a59 0x19fc33e85e9152d 0xdac5298482952f 0x2392241c4f10b76) (w 0x1a9405c48e589e6 0x2d4418340b98cd2 0x1da6309876894a7 0x1d14242810b05d1)) (q (w 0x1d164be8b0d0896 0x17b2586c0390ddd 0x13bc80245ed8832 0x34b66e1853096a3) (w 0x17ca6bfc6451ea1 0x378e11a827703da 0x17c255fc417157d 0x101c2f84de7882e))) (q (q (w 0xa5606f82949c7b 0x191c7dd891b0709 0x3d7c7398f8e9237 0x383c8714e4b8b72) (w 0x383e313848f0a62 0x1c9c3028751138d 0x3e3a4e3cc0d0d3e 0x3e82606cbab040a)) (q (w 0x246a73ec3dd1ef2 0x264248dc577075e 0x227a0d6c2e7035a 0x3e8273fc9910076) (w 0x10142cf8521045e 0x1c64374872d0f02 0x27e433f81950e22 0x181c33086631a26)))) (q (q (q (w 0x28740738545083e 0x19863048dd08b3f 0x35b22cfc41f0b3e 0xed42ef466385c2) (w 0x31c14445df88d2 0x39e073894c8513 0xea24a6cf851979 0x32da4fccdd70982)) (q (w 0x3224000801306e6 0xea439e87190ea2 0xdce3058cf1088e 0xf6e1cc83db196d) (w 0x35fa50eca590435 0x3b243198b7f19d6 0x296632385770d66 0x354c2a186731c89))) (q (q (w 0x18f480d85cf164e 0x1934609829d1846 0x2f469646738a0e 0x24ca65bc5070d6e) (w 0x3dbc2aa493389c2 0x32f60068cb7053a 0x25265db89490761 0x17f421a87df0a0e)) (q (w 0x235443b4ceb8d9a 0x33ac65e87de99e3 0x4ac366828d0bfa 0x21040288cf099d7) (w 0x33ac1c5884f02a2 0x11547ea800e99e3 0x84447482730c42 0x2f46c283b11ac6))))) (q (q (q (q (w 0x254446290bd1616 0x19a43668ae509be 0x4ac44c8ca51132 0x1d8c02881de8423) (w 0x33c410887d108ab 0x5fc121421199d6 0xf22121c6cd0f6a 0x90c02887b7127e)) (q (w 0x1b3418185190ec6 0x32f421a89488487 0x1b3401385070bfa 0x10d61218c748793) (w 0x10d40bf8ca510ad 0x14641e482431132 0xeb41d842438716 0xeb62c090eb0786))) (q (q (w 0x54442084df0c76 0x9c0bf884f1536 0xa3410882430f8a 0x137c1d642118d9a) (w 0x3654366817f1536 0x90c31d81de8487 0x14456541df8ec6 0xe2c0ef87b715a6)) (q (w 0x29d45a7807483bf 0x12342458aaf0c52 0x43fc36685291282 0x14a424742438c7a) (w 0x1a2c347861d0c4e 0x77c8118140875b 0x4ca0a0c6cd0a32 0xf0e16081df8202)))) (q (q (q (w 0x1a3406282c702ad 0x77c24a86130c46 0x4ac07d80d70786 0xb0448c40c588b2) (w 0x1fc03a80c50486 0x340a083a100ae 0x138429883cd0bfa 0x1b3454d8165085e)) (q (w 0x84458f87d680eb 0x14c427585a70fb2 0x15e4366842f09c2 0xec203ac07506ba) (w 0xc8203fc6cd0bfa 0x74c2d880c5a20a 0x1a1c1ad83a10b0e 0x10941ba86cd11fe))) (q (q (w 0x2c2c0800d00fe 0xa3403a807f092e 0x50409582110d2a 0x3ee44487ce80eb) (w 0xe4c1d681d3a1fe 0x1b341ba850504ea 0x77e03a800d0282 0x1fc27081d30d1d)) (q (w 0x1b34006807503be 0x23f203acd950282 0x43fc88683470b0e 0x1fe03a84df0d9a) (w 0x1fc12c8d490f19 0x160436680750b0e 0xa3467b909080eb 0x50611e822880ff)))))) (q (q (q (q (q (w 0x14140e9ccf7026d 0x137c70a8165051a 0x40b424841df8d9a 0xfb403f8f190423) (w 0x385487581df0a62 0x1fe06386cd09be 0x114467b80d72121 0xa3470a807f08e2)) (q (w 0x1fe36684df0c76 0x8420efc0510fa1 0x1144298847107da 0x1443db85051e32) (w 0x43ac03f86c50f82 0x1fe36684df0c76 0x1fc108c0271b29 0x9d659187b48487))) (q (q (w 0x1f3a121c24300fe 0x2224121407f80fe 0x16143ed407f80fe 0xd1e7f8854c8487) (w 0xec21d6cb230f9d 0xf0e3668a091a7e 0x22430182211d55 0x9cc8688c7303c6)) (q (w 0x35845a382c7062e 0x13741e18b050bfa 0x1f4478b8f1908a2 0x137c028876d2216) (w 0x1d43668243075a 0x31c4eb43c380fe 0x1f442288b050793 0xf3636287db00a2)))) (q (q (q (w 0xf343e7888904ea 0x1a3433587f084eb 0x8440bf86cd0c76 0xf3603f82751c8e) (w 0x29a108c21104e9 0x114c5b28b0501d6 0x288c6b1843b198e 0x2c2c10883bd0a76)) (q (w 0x5fc72383cd058e 0x1b3403f83c304ea 0x29e5cd807f80ea 0x1eda108c0510fb5) (w 0x2abc063821103a6 0xa343a381650d8a 0x1b3403f84df014e 0x314401641d38f9e))) (q (q (w 0x74c78b8f191c5a 0x137c48c861d0c4e 0x1fc87f86cd0f9e 0x1eac82990d2805b) (w 0x1fc40b2818103a7 0x43fc03a80a7005a 0x9d636685fd00fe 0xa021dec26903ed)) (q (w 0x5940e943cd833a 0x13841d882b90e8e 0x1fc36685fd04ea 0x1d603a80a7005a) (w 0x365203fc5b70801 0xb6016845d00ea 0x29e3e884551159 0x1e64149844d1585))))) (q (q (q (q (w 0xbc4b28da883a7 0x9d667089b91172 0x1a3215cc9b91a41 0x10063348a071d96) (w 0x153c00a85911765 0x2e0c34644258aa2 0x3e344c8442f8d16 0x32c442a443585ce)) (q (w 0x2c72229c8190f7e 0x27345a781971752 0x115631e82650f16 0xa92245c90d14f5) (w 0xb8c743448d8432 0x35446518f831ed2 0x125e32f89b30b72 0xf7c2e284f907c9))) (q (q (w 0x85c6ef848a87cb 0x3e3c449448b84ca 0x7c52544dd8b72 0x14a6506867c89c3) (w 0xe641c880111619 0x56c15a8d268a77 0x10d44eb898701c2 0x56e32f8973195e)) (q (w 0x181c233901508c5 0x1fea21ac2e11f7a 0x130c3e7454d98a6 0x3dcc397454f8fba) (w 0x1a3626287fa8aa3 0x5464208151109d 0x1ff23a3c41d1ae9 0xbf23b1c7fb000e)))) (q (q (q (w 0x5fc70f478b8bb6 0x1845b38bd48f1b 0x1fc609e8137224a 0xeae1d583af09c9) (w 0x215e016801d0ff9 0x22b608a800300cd 0x1a2247ec41b1f91 0x180a47fc6690d6e)) (q (w 0x1ec4b2493f9692 0x2d443ac8a529293 0x37e20bcc1791896 0x39a435449518d7a) (w 0x283607783cc9413 0x1e36077878d0fa5 0x1f4c0bf8e63001d 0x35323c6c7d10f1a))) (q (q (w 0x288e3268cdf1b1e 0x16041ad8d710879 0x1ce039837b0012 0x43fc46283d1175d) (w 0x5fc754435b8c7a 0x1f443c6811d0fa6 0x10f630c8ace87a3 0x1e360748269050d)) (q (w 0x300a0d0c2cb0341 0x2bfa529c11f05ea 0x1b2c16649f593ea 0xef607483bc859b) (w 0x1ac18080950121 0x35ea048c17b0012 0x4fc1d583b10952 0x249482188c506b6))))))) (q (q (q (q (q (q (w 0xe1204ac64d113a 0x1ac424c85db0bba 0x284429143018c9a 0x12bc0ab492589d6) (w 0x278c18789250602 0x3c6aa8459058a 0x220c18f42c59952 0xb141408197039a)) (q (w 0x514038807b0102 0x2543ee84cb12ba 0x5520e6c51919aa 0x73c14142c58a16) (w 0xe042f1430184ce 0xc0430c849906fe 0x19c416182c50d62 0xc7c47b823d04ce))) (q (q (w 0x18bc0d142c58c9a 0x14c2c584990c82 0xc4c0cb81d50382 0x193432c88830d4a) (w 0x9fc18c81b880a7 0x1c402982c513c6 0x3bc074800f023a 0x14e6548cd5039a)) (q (w 0x12420d1c9f50a4d 0x68a0dcc8e71406 0x4fc0dc41cd82ca 0x65c0d082810373) (w 0x33240b28883061a 0x132c029817b039a 0x9fe28c80950fba 0x33240b280ef0371)))) (q (q (q (w 0xc6c18b8a088373 0x6741e68c4f13c6 0x6e4690811d001e 0x734664808704fe) (w 0x1f74265805302f6 0x14e3268519012a 0x12c466f84cb1249 0x30543ee8197012b)) (q (w 0x39ec0e341b980a6 0x59429184eb144e 0x7542ba84cb07f2 0x1f741298a530372) (w 0xf443e88053182a 0xbc43388efa8373 0x3bbc6958157070a 0x46422c8d551622))) (q (q (w 0x19340dc8071001e 0xf4402985870d82 0x68404a41578fa2 0x14c60a87dd02ae) (w 0x20c2029c3d10fa2 0x279443288411376 0x161c2be809592e6 0x146444e84cb00a6)) (q (w 0x234c3ce415787a2 0x1f543e685270832 0x146444e857d0b0e 0x1f74166817b02ca) (w 0x19ac69741a18316 0x246409f861d0c4e 0x99c61b41b9955e 0x754141821f0c52))))) (q (q (q (q (w 0xc840dc84b30342 0x18f487f86cb059a 0x14643e881570fba 0x55e129805307a2) (w 0x1e4a0d0c3bd001d 0x6843ee87cd1cce 0x20403d80710b0e 0x1f3c46987d48343)) (q (w 0x6841e841b98f9a 0x474704415782ae 0xef487f83cd001e 0x73626287ce8343) (w 0x348210fc519113a 0x124213fc3cd1bf6 0x3c4738073195a 0x9fc0bd80ef027e))) (q (q (w 0xef487f889d1952 0x5940bd81a280e7 0x9fe28c8073043e 0x6e20d1ca110345) (w 0x2a7413382830316 0x68c128831f0122 0x146444e90ff0c7a 0x1f941de80ef001e)) (q (w 0x684077800f023a 0x18f41de807304fe 0x28ba039c21f0a32 0x55c03987dd043e) (w 0x14e1e887d100a6 0x20a2039c5890fb5 0x20c441385770ea6 0x19d47c44091905a)))) (q (q (q (w 0x21920abc519113a 0x37e40ab89770286 0x55e28c889d0606 0x55c43b89ff10c1) (w 0xf4402980730122 0x1f6a048c7d90fa2 0x14c04881578afe 0x1f746c687da8123)) (q (w 0x2463e880530122 0x22746c684c51079 0x1f44048854f0a32 0xf4428c889d00a6) (w 0x2b82048c0530486 0x323435841a1823e 0x2444a887da8347 0x3d22029c0530fa2))) (q (q (w 0x10f424a409182f6 0x6e608e814b0092 0x87e6158ba51379 0x90e30a86290509) (w 0x20ec13fc54f12d9 0x1c41a82c5906e 0xc06003883685e3 0xc3e3ec81971bed)) (q (w 0x14c18785e705e1 0x1f745aa82812026 0xc3e142864103ee 0xc82189cd370fb5) (w 0xc5e44181e31592 0x1f6c35e8319832e 0x90c455831304ce 0x1b0418c43138502)))))) (q (q (q (q (q (w 0xc3c455824304ce 0xbc218cc2810626 0xc6433a889d0e92 0x1f7418980532026) (w 0x90c45583170d72 0x65c189830f04ce 0x232c029430f8502 0xc4c44e821c8627)) (q (w 0x8763ee80530436 0x1e54189c75b0fb5 0x1f7c3e988d700a6 0xbc2187c30f0fb2) (w 0x87433a830f113a 0x1f6a10ec74900a6 0x2d5402982f19e06 0x1c4732430f9a6e))) (q (q (w 0xf341878269001e 0x2274781421d843a 0x8742c287db00a6 0xc3c0bf8df2861f) (w 0x5fc51b421d843a 0x29840108e38861f 0x14c36882f11cca 0x15431b4319861e)) (q (w 0x2984178405582fe 0x52402984790252 0xc6402a817f19b6 0xcc0294055861e) (w 0x15444e87ce8067 0x28443e940538066 0x184c59a896480ab 0x8744f18ddb1bca)))) (q (q (q (w 0x12aa029c05304ca 0xcc3e7412984ca 0x33ca019c0531372 0x21ca029c6bd15de) (w 0x3b4c019421d8b0a 0x2c41f9809c85e3 0x5ec0ee824d1b22 0x464667409d80ee)) (q (w 0x2e843ec424d8aee 0xc666c687dc861f 0xc6e178821b0fa2 0xd621decb3f0d11) (w 0x91c06243cd9f62 0x40da1e8c6870b62 0xb3c1638b0b0352 0x3c487883d10d16))) (q (q (w 0xef427183cd08e6 0x226401985850afe 0x1b1c48783190cb2 0x330c32286210c3a) (w 0xc6c3e785890fba 0xb1e18d87ce8353 0x36d218cc7950f99 0x6a62f381a9061e)) (q (w 0x3eb2187c52913ad 0x253c3ef41a98352 0x6a60d482c70c6a 0x399c4028c691011) (w 0x1ffc3cb87f91982 0xec42758d8b11ce 0x229c6a08ce51a56 0x3c08e864d1dde))))) (q (q (q (q (w 0xc440cd81d4858f 0x5343e482a305e6 0x239c749846d06b2 0x35046728d2b195a) (w 0x5fc04882c71a76 0x3c08e814d02ca 0x19543e440919e16 0x3fbc3e440918122)) (q (w 0x244309861b19ca 0x246785800f023a 0x31c04889d70065 0x3c163c11d0296) (w 0x117c33b43119e16 0x2e447e68c568637 0x3a721bdc37b08a2 0x4dc09e8103020e))) (q (q (w 0x80612782008207 0x27dc7de83e71461 0x1784817424f8c12 0x3a9c103877a879b) (w 0x4dc1858035060e 0x285a1e8c0d7027a 0x6dc24643f381b2 0x2cdc5a7801f130a)) (q (w 0x10f60ce82650c7a 0x1eaa22fc16d0f25 0x36ec3e9447382d2 0x12ae00387d0891b) (w 0x1dc3c944af8f9e 0x53c08b800f02da 0x1de0b2814919b6 0x3e40a6806b08bd)))) (q (q (q (w 0x59403b89b91152 0x1de132890c80d7 0x261407cc1971399 0x1ae035847288bf) (w 0x1802258c00d0f9d 0x1372294c655087a 0x258415581ab05b2 0x115421e87df1752)) (q (w 0x1f7429487d70caa 0x1f4c79a88d48a53 0x1f6c27e86c50fbe 0x14a43e88d951196) (w 0x9ba294c7dd00d6 0x27344cd81970a86 0x11645708217130a 0x243421e800f0242))) (q (q (w 0x1f6c46587d10caa 0x18f429487d90b0a 0x23b210bc2650fba 0x305c35a8c231d66) (w 0x9be31e864f1272 0x2e3221ec6c91265 0x1443b745298cd2 0x18448346018ffa)) (q (w 0x2f0c09c46378902 0xcac3ae8e511902 0x11a467e8cd10892 0xe72322ce4908ca) (w 0x19de06f800702ee 0x1eaa35ecdc92009 0x190c75e46c78066 0x1d4e35d8fe48e93)))))))) (q (q (q (q (q (q (q (w 0xa7a3b7cdfd20ad 0x1934764429f8c46 0x1c36386821a8c47 0x12b22ecc64b0bb1) (w 0x18cc6bf44ad8c9a 0x1f96542821a8f3b 0x327244cc5771a8d 0x9946f4489d8cd2)) (q (w 0x235e35f8b14914f 0x272476ca5f0435 0x15dc5ff409d8012 0x17e62e385f891ef) (w 0x10aa05fc0c1017d 0x184c7d140c18bfa 0x8261048c0c8857 0x9d2309c5c11dd9))) (q (q (w 0x220c51142758066 0x7165d481c4920f 0x19ca0f5c65f03d5 0xdac1f246738d6e) (w 0xef631d83bc86d7 0x3b121f2c595111d 0x1874707488f81ba 0x243606f89168c3b)) (q (w 0x90a32bc53f0cad 0x18a430a87e7057a 0x14ae06c852a857b 0xfa2487c64f0fbd) (w 0x9945aa43e985ea 0x24960df82a2922f 0x193428383870a1d 0x156a1c3c00d08a2)))) (q (q (q (w 0x3c7452749338c7e 0x2665d5809892a3 0xa6c12f820f049d 0x37246b5424f852e) (w 0x19f24aec52707ba 0x1b9421949778cba 0x148a219c65716de 0x3ea43c449bd92ba)) (q (w 0xd94546897b0896 0xf8c3a247899c62 0x38044d883b9016a 0x13cc4788ed11d0a) (w 0x2fcc12740b58cbe 0x93e32f82e11f7a 0x12246e383651db1 0x1d7438f810f1b46))) (q (q (w 0x1f72087c10b21da 0x30ec2ce84899196 0x36cc0d98d830002 0x111423d82971902) (w 0x1d2c38f860f089a 0x43c08590ed0eba 0x11160538e0a852f 0x36c09c801304f5)) (q (w 0x1ec688800e889b 0x16ce2ff85b288f7 0x381a2ffc6551dc9 0xacc1e8474581b2) (w 0xf460b482b381ae 0x15dc3de81a9102d 0x1ec03881ca9407 0x28262dd8e3c8397))))) (q (q (q (q (w 0x1d743a7840719a5 0x18402e8c810dde 0x27ec2b08a0a8e9f 0x1f7a2b0c60b0216) (w 0x97c3af4a238d86 0x43c14b8b450eb2 0x1f3404b84d31742 0x1f7474085c10b7e)) (q (w 0x288c3e490ed0fb2 0x33dc3e886cd0da6 0x56a04bc6d10fb6 0x56e3ee87d91742) (w 0x1b343d580330fbe 0x1f2436180970da6 0x25cc25f8b44812f 0x1d7e0758148852f))) (q (q (w 0x1d7a513c07b1de5 0x3454756475f822e 0x12cc3e7817f0ebe 0x1f4432f80070cfa) (w 0x289c7564a2f812e 0x28bc3ee475f8ebe 0x1d7c7804a278d9a 0x1b0c04b817f144e)) (q (w 0xa443068db0944f 0xdac2dc8ca31caa 0x1f643e68e310cbe 0x1f62517c7ab0fba) (w 0x28c63ee85711f26 0x28de4758c630fb1 0x1f4436686d3145d 0x288e3eb8a271446)))) (q (q (q (w 0x22ba513c0012015 0x157c43e8a4f04b6 0x403a517c65f1366 0x18de32f847d0c6e) (w 0x3a1c7ab8a270329 0x1c645d0865f1366 0x232c3ee86370752 0x13dc3e683eb0f56)) (q (w 0xc945188a2294a7 0x106c3c9818104a2 0x294c8178f5f05b2 0x1f4c3ac82630f96) (w 0x11e427b8e6b0c6e 0x197c3d585e70d2a 0x1f341f588cb0fba 0x33a4513890884c7))) (q (q (w 0x3cc227bc65f1366 0x157c1f584f70b2a 0x17a400d839889ef 0x1b9433d80db04fa) (w 0xe664d9872b1902 0x4241cc8be5145d 0x13dc1d290ed021e 0x98c470855f0fda)) (q (w 0x1f743e6865f07d6 0x1ed2087c8cb0f56 0x1dba131c7c300a2 0xbb623c82ed00a2) (w 0xaa416c862d1545 0x6fc86781010546 0x22fc3af43998ca6 0x7ac16e829689ef)))))) (q (q (q (q (q (w 0x1f4c27b87cb188e 0x39ac46587dd0f9e 0xfac23c86950732 0x232c0ad87c8852f) (w 0x1c08782970bce 0x2082087c7d70f9a 0x2bac51b415b80a2 0x1f341b28a550ad6)) (q (w 0x15742f388cb0fba 0x1f2214bc10f0b72 0x16e446587dd1d02 0x652087c297021e) (w 0x3d5c13c8297802e 0xfae389872704b6 0xa8c7608d411999 0x24f227bc11f0caa))) (q (q (w 0x1ec555814b01e2 0x1c4163456b823e 0x6f409182a28bd3 0x339469582708247) (w 0x319a138c65508a2 0x15ac5978b310caa 0x20d449e87fb023e 0x743d746378f6a)) (q (w 0x340478384708cf7 0xe401e81388edf 0x288e08f8d20927b 0x1dba513c1bf0bfd) (w 0x11446998cf5141e 0x2b6c540476f8c76 0x362c49081ab0c52 0x9c2517c2f50c9e)))) (q (q (q (w 0x274c4dc4271823e 0x28c668c8aa1018e 0x338251bc18b20a9 0x2040c44a53833a) (w 0x362a52fc14b0292 0x3462530c11b037a 0x29ee4eb8a75818e 0x2142542cccb19c9)) (q (w 0x1ffc2b88a9b94f6 0x1dbc0a58859023e 0x21423b7c85521e2 0x6ac1ae858115ea) (w 0x1ffc08f8d8b092a 0x20d4072864d13ae 0x15ac0484a9d8066 0x114422e88130ffe))) (q (q (w 0xdde17a83768123 0x21422b5cd3913a1 0x11c24e8c4b31af2 0x30ba4b8c64312e2) (w 0x3f5c28884eb0356 0x11c16345118b72 0x17a2023c4510012 0x2512004c00908a2)) (q (w 0x6d608f81b5037e 0xb1e4968c091925 0x3dfa2f4c353158d 0x67c1434aa3841e) (w 0x2abe77a8b309557 0x2a121fac3f51e5d 0x1246724a8588a2 0x138601184e09593))))) (q (q (q (q (w 0x11ea564c0451591 0x9a45554acb837e 0x1d92220c6430882 0x23404e4765876a) (w 0x91c03d879e813b 0x18bc1368997001e 0x29840df861b0c5a 0x6447c479f9cee)) (q (w 0x3dcc1754aab8036 0x1212175c58f1606 0xe0a243c48707c2 0x18a43168a6f0af2) (w 0x29840df81dd03c2 0xbd4325879f1cee 0xe0e08b8dd483c3 0x1ec0e8878d001d))) (q (q (w 0xa3c0e941d180e2 0xb8c2e388ea83a7 0x14065877a851f 0x1a662798698800b) (w 0xbca04dc3ed0135 0xe14774477b832e 0x22f41d58ebb0952 0xf4c15481bd037e)) (q (w 0x1db42d482010e12 0x1954129832105e6 0x19347094201823e 0x26141e28d588757) (w 0x19a42d385290d12 0x24042a143c58c7a 0x1dc446785a08953 0x166209ac53f026a)))) (q (q (q (w 0xbd4091452981ca 0x136626c83b08247 0x337c21586291b31 0x19342e9850d0696) (w 0x318414045a187f2 0xb3c06245a78642 0x29dc1fa8eb8818b 0x1c403d847b001e)) (q (w 0x2c2c0e48200859f 0xc3485741c9836e 0x754314861b05e6 0xb3c0e482a91e42) (w 0x91408f86550716 0xc420e4c2532082 0x806228808716d6 0x6ac74a81011415))) (q (q (w 0xc4678581d5001e 0x283c28586251145 0xef21facc9f113a 0x1144334899d141e) (w 0x17647c843bd87ea 0x406c14443f58c76 0x248c0cf89851ca2 0x354c25983031646)) (q (w 0xadc21742898c72 0x3a15bc2fd05a6 0x1164466807d1a36 0x2054016900280fb) (w 0xb400e87f885fb 0xb400e87fa88f7 0xf1c6cb4625901e 0x17f429883b1164e))))))) (q (q (q (q (q (q (w 0x18642648027190a 0x19342ec8e471aa6 0x1f415b43c78a0e 0x89433490171bc2) (w 0x391c1ff888b112a 0x30c2838393053a 0x3d0a03ec4c9196e 0x30e06f85a50652)) (q (w 0x20021c9c24b0c05 0x1fe43d780c31eba 0x36606c85988187 0x35ca1ffc4291511) (w 0x10a632685071c0a 0x11dc1cb85c90f11 0x14fc1b2896918e2 0x22d4056897a8b4b))) (q (q (w 0x7c04440ad95ea 0x188c46383b08113 0x10ec04e89068bb3 0x255c463865b0762) (w 0x295a04ec507202e 0x405c2ec443b8302 0x361415e834a8bb3 0x38141fb891317b2)) (q (w 0x1934228850f0852 0xfdc21442bd8a0e 0x141c228850f0d5a 0xbd40bf85088bfb) (w 0xc9e0bf83268a13 0x244c2388d311921 0x88c79383b08c07 0x49c13985568447)))) (q (q (q (w 0xa8c314826d14fa 0x88c28481bf1cee 0x12b41d8412785ea 0x14da111c8c7202e) (w 0x155a281c4d70a06 0x1d7a284c26d01ee 0x10c1c9455782fe 0xbbc17981fd03f6)) (q (w 0x60421c8ab9064a 0x94c82687a70087 0xc843bd89cc83f7 0x370a177c2530daa) (w 0x1ddc29c853509ae 0x18a456e4325925e 0x90453e86ad06f2 0xde6326850705ea))) (q (q (w 0x1f2c32681711441 0x72c0a280c70fa6 0x72e32687c9023e 0x1fe4402868d1c2d) (w 0x261229ac7ff0fee 0x14d408f899b15c2 0x1b74326858b0396 0x2adc24c41cb8cb2)) (q (w 0x187c2ff86a50356 0x1934316862b0a7a 0x11647204539823e 0x24ac055468984da) (w 0x247c28683fd053e 0xc1c25682d906a2 0x9240ea81bd001e 0x66c16781650312))))) (q (q (q (q (w 0xa6014811f1332 0x203c40689f31031 0x20d2014c1650052 0x156c1948029145a) (w 0x18e42d6819b0d12 0x266432c86dd0b16 0x72c3eb8539023e 0x196436e8d950f92)) (q (w 0x2b8422f8af28053 0x66e31e864d023e 0x45e08b80e913dd 0x72e1328a931d59) (w 0x27bc7ed80ef1671 0x3a1a8c64f022e 0xd4408d813f1666 0x99432781170396))) (q (q (w 0x1b74014863d0a6a 0x245418340298cb2 0x6f403681d48237 0x1eac33b87cc8397) (w 0xff63e987cb0f9e 0x5dc15940298052 0x18f416880f888bf 0x2d3c815828481f3)) (q (w 0xa940db8985037a 0x18f407c89991272 0x1f24327802904ca 0x1f2a014c6590dba) (w 0x77450382d91ada 0x19343e4811f1332 0xb466ca87d30052 0x1f742c584c30b3d)))) (q (q (q (w 0x1f2c3e786590f9a 0x10ba29ac7d305a2 0x14e657d80f91336 0x47c1a886410b15) (w 0x14d432c87c906a3 0x130c5eb88488ab7 0x1ac3e987cf000e 0x1f742ad87870ec6)) (q (w 0xff4168c53505a2 0x19a431e853887fb 0x14e626189bc8a6b 0x1f3c035855b8fba) (w 0x21622cfc7cb0a6a 0x20d42d6c7b907e6 0x1f241fe85350b3e 0x162a014c02905a2))) (q (q (w 0x168a168c1d5033e 0x39f419885f11e76 0x127427f8c6b07ce 0x13046608dbd0a4e) (w 0x5c41fec417000e 0x19de3ec86950b3f 0x385a344cc4f0d4d 0x1f3433b87d90986)) (q (w 0x1f4c3e580290f9e 0x24241f088b48053 0x17c47bd83c10b46 0xb6c16f86b10b6e) (w 0x19de24e84eb05b2 0x189c6a58c8d091d 0x1a9632686ab0d5a 0x2c9c31882c90951)))))) (q (q (q (q (q (w 0xec428584572036 0x18f40cd86b5078a 0x66e3268669176e 0x9ba09acb790269) (w 0x306c0cd860115f6 0xa47ce855b0d6a 0xcc409a426f82e2 0x208c42284c1026b)) (q (w 0x15f4591819b108e 0x66e00385e70cea 0x156a22bcf530f99 0x5c413780290336) (w 0x12b41e283b08337 0x9be35a864d176e 0x15f426081351b99 0x1edc423882302ee))) (q (q (w 0x179c33a8f9d04de 0xa60cd80070052 0xa40cd848d0ab5 0x4d624f8faa8053) (w 0x242416d90151f9d 0x4d612c8ecd026a 0xc2c18381e92049 0xa43e7419b8eb2)) (q (w 0x1cf489383ea8053 0x1af4103823b0e6a 0x5dc7be830b201a 0x1f4c01487ca8477) (w 0x127e16c90e08053 0x1adc39084c91326 0x53424f891e8953 0x2024642811f0c5e)))) (q (q (q (w 0x156e7298d0d0a0e 0x1c3e884a98952 0x177415b46318052 0x1c84264829d0856) (w 0xade28386b70cd2 0x26822eecb230c61 0x354c44584b30886 0x193435b87210856)) (q (w 0x17746f5881d0a0e 0x20022eec0290cb2 0x1772318c80508c2 0x105426445dd9da6) (w 0x1c2640487af082b 0x40423384431c6d 0xd7409e8137071a 0x1db61e887c28ebf))) (q (q (w 0x132416c8473060d 0x1dee01485dd0eda 0x1c3bd83d10f6d 0x334452d477b8bba) (w 0x1c4438c872d0f02 0x13340f6860d032a 0x3f0c4e9827904fa 0x3f8c3d580df13aa)) (q (w 0x3d7451c47819f6a 0x1e063c085450662 0x101c11785c30be9 0x654388872d0dd2) (w 0x1a4c7e1827d03da 0x1ef47df888101be 0x3f8c3c08fb510ce 0x2efa2e1c5dd0ef6))))) (q (q (q (q (w 0xbf46eb875f0cae 0xea431c81650e3e 0x12f46a985370eba 0xfc406c84b3099e) (w 0x1adc390829d07b2 0x37c40b864d0a0e 0x26cc6688fdc81b3 0x9e413e86090c1a)) (q (w 0x3dd44408fe31f6a 0x1ec406f80d9103a 0x170c6f588171032 0x36601486590bba) (w 0x208c4068b230951 0x353c3d944a9800e 0x132416c880d0952 0x3b4c0038823105e))) (q (q (w 0x1de206cc02901b2 0xfdc5ee819f027e 0x1c8414e82b71326 0x141c3ee83510d6e) (w 0x10bc6e0868a827f 0xa240b2822b0f22 0xc1c1828d69130a 0x374c11283f10f5e)) (q (w 0x14d41ec82d90b6e 0x1c84264829d0c7a 0x141c3e186b70cd2 0x10543ee42258c9a) (w 0x10543df4225844a 0x196409f822510e2 0x29c3ee413f8fae 0x364014813f044b)))) (q (q (q (w 0x52403d895e81b3 0x285c7ef80c7029e 0x3643ec8007046e 0x31e410f413f8052) (w 0x38c304860518ee 0x87e1f987aa8293 0xa263e4899b0fa9 0x1f2c06c813f043d)) (q (w 0x59408d40d98f9a 0x47c6428f0d0c5e 0x36606c87ce827f 0xec215bc1ab15ad) (w 0x202460984ad0862 0x4fa1a8c64d0a0e 0x19342838e531a1a 0x1745e18eea827f))) (q (q (w 0x9740ca87110dbe 0x3d7413c827d0c1a 0x3f8c09f87ab01be 0xfc63eb88d703ca) (w 0x3641f88b2306a1 0x1c3e887cd0052 0x16a4723868e86a3 0x251a1f8c6bf176e)) (q (w 0x17541d881e3057e 0xa745db843d07e2 0x3b4c1a8429d8992 0x1f742be867286a3) (w 0xd461a880d90052 0xb641d890e11c85 0x1afc25686a507fe 0x19d4014850701b2))))))))) (q (q (q (q (q (q (q (q (w 0xa63e784ab06a2 0x3a8a06cce471aa5 0xa43e54351841e 0x178c1108f208053) (w 0x1f244ce8e1b05ea 0x254a110c0290fba 0x1124223846918f2 0x268c26280e50c16)) (q (w 0xcc12c87d30fb2 0x1f5c01482210f9a 0x341a110c02905e2 0x1eac3ee8b9902d6) (w 0x88401487c90fa6 0x1eac5ad87d285e3 0x162a178c22105e2 0x193432c86d51336))) (q (q (w 0xd847da8ed687e3 0x4c45ac839706d2 0x2afc4d68645019a 0x1eac3ec84c3082e) (w 0xbc43eb87cd0fa6 0xeac1f442218442 0x1b043e187af05e3 0x1f2417887dc87d3)) (q (w 0x9bc3ee42f18d82 0x413a137c2f11646 0xa4110826f1ea6 0x1f0a110c7d30f9a) (w 0x13243ee426f8cf6 0xbc676986951702 0x43fc31e905105f9 0x200c33484c91a4a)))) (q (q (q (w 0x141c18183f11012 0xfcc3d742fd8d86 0x176417882fd07e2 0xb43ee42f18d86) (w 0x4946478e3685fb 0x18bc1348b010d4e 0x193414182810c52 0x388a1f8c6410a0e)) (q (w 0xffe165867d1106 0x13443dd819f07e2 0xa343df87bd1eea 0x176417882fd1646) (w 0x88432685070d86 0xbc417e83f30052 0xbc63e680290442 0x202217eced307d1))) (q (q (w 0xeac14e41fb83f6 0xbf476981fa853b 0x88c178829d0d86 0x7ee59180290442) (w 0x2c040e3808903a9 0x65c21d83210b4e 0x1b0c0198bbb0596 0x1f32044c02904a6)) (q (w 0xbc466f808903f6 0x1f3c01482210a0e 0x4c00888f88053 0x12aa008caab16b2) (w 0x3b9a014c7cf0052 0x3e743e940898202 0x1f635b807c838f 0x156c09f85810c61))))) (q (q (q (q (w 0x71c591858700fa 0x30847a5413f8052 0x1c8465b81f90966 0x118446e41f98c9a) (w 0xcfa0fdc7bf0f86 0x13340f6854b12f2 0x3f0c7f1827d16be 0x7ec3ee80df13aa)) (q (w 0x4fc2c381f90716 0x1f3c3e58029038e 0xb6c11a8f4e827f 0x9647be8cb113ae) (w 0x7e60bb8a191b7a 0x4fe3e7813f0955 0x3cf413c876703b5 0x4fc22a87c883f7))) (q (q (w 0x6458c42218fba 0x36fc7da8a170cfe 0x1534291852707ba 0x660b286750ffe) (w 0x6403b88a91445 0x404200cc38b1952 0x177c06680dd0866 0x5dc5cf8c4907ba)) (q (w 0x19d43d787ff0a9a 0x3760358538819b 0x88400c80cd0fa6 0x21aa00cc13f0052) (w 0x214c401845501ba 0xa200cc13f0032 0x1f2c00c80cda0da 0x4040d880408033)))) (q (q (q (w 0x52c375806906ba 0x31c06880e30742 0x2de467e80930652 0x13fc37b86ff0806) (w 0x3264899852707ba 0x4ac003838b098a 0x5945ce8dbd010e 0x1a543e98df51952)) (q (w 0x6409f80290fae 0x1a653391328083 0x195c3b8833b0206 0x4f400981028127) (w 0x40e5ad87aa81bb 0x195c049806901b9 0xe2c205848d0f56 0x646fa80410052))) (q (q (w 0xa483687d70fa6 0x10619b8e588033 0x6625580190f95 0xa403e84550aa9) (w 0x32a411b8fde80d3 0x2a0c0a48a1680fb 0x1f43d5409389a2 0x1f609f80190052)) (q (w 0x1a403e83f30fb9 0x1f2c09f80190bce 0x202200cc4ab019a 0x24ea03ec85916b6) (w 0x1f3a066c4c313ca 0x5c48a040198032 0x4fe269878281bb 0x148a0a4c2a10431)))))) (q (q (q (q (q (w 0x160401441b18a9e 0x88659187c88433 0x1f0a11ac0071085 0x2a7442942379da6) (w 0x13ac2f18e1b0362 0x19e469581b702ca 0x3b04790811f1b42 0x6417a864f0052)) (q (w 0x281c6ce8ade8363 0xa7617a864f0d72 0xa74769852b10c5 0x6c43e98c210f56) (w 0x6c611080190432 0x1b0c120837506f1 0x88400c80290362 0x188c27241b18956))) (q (q (w 0x88635c835b118a 0x1f45ad8da51001 0x640d887d90d8e 0x6c410c82210fa6) (w 0x2b8c49d407d8032 0x31c2a787dd0512 0xddc0ce82810b5a 0x1f414686d508aa)) (q (w 0x640d880330fb2 0x22d4431407d8c9a 0x1ab42db83ff10d6 0x160480c8243061a) (w 0x2b9c259835d024a 0x352c1bc853103ae 0x3e942748dc30c4e 0x141c034862319f6)))) (q (q (q (w 0xa4326807d0d86 0x6600c81b10066 0x1a632786d51335 0x663e780190955) (w 0xa203ec16b2181 0x13fa00cc0190b0e 0x33041988f8516f2 0x62014c7cd0faa)) (q (w 0x192c05241b18ae2 0x86635b83c683af 0x1f54110c4610fb9 0x279a120c7ab0432) (w 0x275c4c38bf70636 0x96410c833110e2 0x20ac40287bf10be 0x71c00c81b10482))) (q (q (w 0x200423087088483 0x90e2b8812b1646 0x9041218b231009 0x9063e581c70032) (w 0x6c442280a70441 0x71c00382411092 0x86610c855a8443 0x1eec120c3311459)) (q (w 0x866769828d0432 0x1eca121c11f1e35 0x6fc28382430432 0x640df81b103ae) (w 0x71e3e581c70442 0x208c0d882411089 0x642bc8007038e 0xc5a0e3c0190aea))))) (q (q (q (q (w 0x192c35c908503e6 0x1f8c314826b0fba 0x1f2417a81bf1cee 0x1eea0ebc1c70032) (w 0x7ce3d987bf0286 0x7cc06f8a3b0dcd 0xbd40df8f210ae2 0x75c0e380190f92)) (q (w 0x16dc7fb41d78fa6 0x1ae48428f050642 0x34c224901e83e7 0x4420b8f9e81a7) (w 0x264473f80d30433 0x15740f982d91a4a 0x640e381d70fba 0x89a069c7cd0fb2))) (q (q (w 0x197414a8b2b040e 0x11e420f80cd130e 0x130c20b801104b2 0x24344948218819b) (w 0x3320f9c9911cfe 0x192c2ae81f305b2 0x1f6426184790032 0x1f4c3e680d303ae)) (q (w 0x3d54066c0190af2 0x211457c882281a7 0x21220ebc571000e 0x15e400c81d7000e) (w 0x33411a80190986 0x33600c857501a6 0x1b0c2ba85790139 0x39dc3148a7c813b)))) (q (q (q (w 0x27242c6834681a7 0x22748018cb70d1e 0xc0c7dc90851c8e 0x20020ebc5070d86) (w 0x3b4c40441f38ae2 0x27406987af03ae 0x640e380cd0956 0x88644487c283af)) (q (w 0x1efc3d98fbf0f75 0x1f641ab87d4844f 0x15c411380df0f9a 0x15d40eb802d0442) (w 0x334255809d0af2 0x1f7204ec019038e 0x33604e87c908aa 0x1ffc3fc8f531001))) (q (q (w 0x75e1328a26838f 0x87c0eb8571038d 0x15e4066809d0032 0xf1426c40cd8032) (w 0x209a0e3cbb70d6a 0x234c3e641d79c4a 0x15c40eb818b098a 0x2a9210fc0190af2)) (q (w 0xa0a110c4170662 0x8fc4c281e304ce 0x8ac110879b0492 0x2832110c63d03aa) (w 0x7040dd800f130a 0x37d410f878d0442 0x75c31e81d10c96 0x15e404e87dd0ae2))))))) (q (q (q (q (q (q (w 0x31ac1b941bb8032 0x13140b8912508c6 0xa20e0c82b0662 0x6ec29e804102e2) (w 0x157434a81d70382 0x2742bc857108f2 0x396c27f40298032 0x131429089bb1f0a)) (q (w 0x20544d3841716f2 0x1a540148819101a 0x642bc857108f2 0x1bac1b189ea8053) (w 0xc2c89989590bde 0x3440ae8bdb097a 0x29e4469855301c6 0x5747a640418662))) (q (q (w 0x12f4198895906e6 0x411c03240d1899e 0xf8c2c98d690326 0x4c4f58fe106c6) (w 0x4e19883db080e 0x3444dd8e5b06e5 0x214419880410026 0xa44098855104a)) (q (w 0x15c409584790aba 0x6404e80cd0af2 0x1eec0bb83fc8027 0x1f32014c82710be) (w 0x27e2020c6950b3e 0xcc40bb8b7918d6 0xa4020882b0f7e 0x1f4c3e585710d2a)))) (q (q (q (w 0x15e400c80cd0026 0x25b40eb40138032 0x25341b940298986 0x217c73a89bb0662) (w 0x130c23c80291056 0x642ae85710af2 0x15c440a4029813a 0x15e440640418286)) (q (w 0x6401488190082 0x1f72009c7d30026 0xa632585cf038e 0x15cc2b884570fa9) (w 0x64009809d0052 0xa67aa80138fa6 0x2112020cd950fb9 0x15c400388231ea6))) (q (q (w 0x4c00c85790032 0x39da009c7d30052 0x2d6c363402984ca 0x27400980290f92) (w 0x362009c7d30032 0x1292014c5070d6e 0x141c32586b70c7a 0x6404e80130fba)) (q (w 0x1f347df87d88027 0x4c0d885790faa 0x15d400387d10032 0x1492009c7cf0032) (w 0x43044ac840909e2 0x78200cc17101ba 0x19617a81bf1e42 0x77417d90811da9))))) (q (q (q (q (w 0x2e9c082829e813b 0x18a404e82a3123e 0x3362468cc0813b 0x99c47b878b0d4d) (w 0x29c41d840d18c52 0x1eba06cc6270cde 0xaaa06ec7f70066 0x4bc38140e3823e)) (q (w 0xcc3dd4105806a 0x6e461a415d902a 0x6c66bb89b90d0a 0x124c69d8d0112b5) (w 0x330429384eb0966 0x1fdc3fc8171082e 0x18ec22888050ffe 0x68a0dcc6590dba))) (q (q (w 0x1144326850f1a76 0x18ec1e48d308347 0x7060808c188377 0x6ec3f484930346) (w 0x19a400984510c9a 0x1b740dc81b1038f 0x6c6009864d0cb2 0x193435281c10925)) (q (w 0x33020dcc01308a2 0x6e427587d902e2 0x6c43e587cd0fa6 0x2fe434441c18f92) (w 0xec42878d3b07ee 0x26e41e584410fd2 0x6c40e08ac71aee 0x4c228864d095a)))) (q (q (q (w 0x1fa41bd850e8363 0x20220e0c64d1722 0x75e4028fc11462 0xe840eecf0b11cd) (w 0x11bc1e981ff0062 0x275c4c380c70316 0x75c1a18ac7010e 0x70436e86230762)) (q (w 0x19640d8838b171e 0x19dc18340318026 0x19a433a8cc10a4e 0x1ef424681b1882e) (w 0x9820ebc64d0f7e 0x1cac375871f16ce 0x1ac42db8f7b204a 0x87e16c82db05be))) (q (q (w 0xe6c02e80611efa 0x114432684170362 0x6c60bb86690026 0xd741c789b71849) (w 0x89e0318bd08443 0x1f240eb81b10fb1 0x1f3401886590dba 0x123451f852483af)) (q (w 0x1f4c01881d709d6 0xc43d541d78f96 0x409400286ea846b 0xb6435685b71bc6) (w 0x13ac12c83071b7a 0x1f72120c1771982 0x14fc66942438996 0x13fc3a68cd106c2)))))) (q (q (q (q (q (w 0x17c47bd83c1204a 0x1a5416c86ad0b6e 0x44ca124c4eb093a 0x1740bb8b770dd6) (w 0x1d34669426180c2 0x13fc812858f07c2 0x16dc5c489b30be2 0x1aac356886b0cba)) (q (w 0x6c413082d90492 0x1274275839b0f92 0x1a544f484171982 0x1144326847908ba) (w 0x8d40bb81d70026 0x1f2c3e987cd0fb2 0x8d60fc87d683af 0x2ab45f181ff1865))) (q (q (w 0xec41a1845118b2 0x1f2411a87d88493 0x9243e587ab0fa6 0x2e3c0e086dd0c46) (w 0x4c32c803103ae 0x75e6cd87aa8063 0x3343d942358026 0x8d401840cd8f7e)) (q (w 0x2b2424f814c846b 0x4c45e811f04e2 0x13ac066814d8c9a 0x5343dc8031046a) (w 0x117c22a40cd8062 0x1d3a0a6c0cd0062 0x32c50483610b1e 0x1f745c4839d09fe)))) (q (q (q (w 0x105c24e839b0fae 0x117434a8cc1135a 0x11e400984510c9a 0x1f9a11ac7cd02ee) (w 0x190c03b8cef1226 0x1f64009823504ca 0xc432c814d0dba 0x33043e6414d819a)) (q (w 0x5343ec817709d6 0x3363e587d3019a 0x4dc3dc8c870f85 0x61c0ff80a900aa) (w 0x34042708025018e 0x4045d486151ff2 0x19345198d9b18ba 0xec41a18451183e))) (q (q (w 0x19640e086dd0c46 0x12520a6c013171e 0x47c04383d503ba 0x1234626418788a2) (w 0x7763d887b90f86 0x1f2c0c38a1b0ed9 0x13ac326818703ba 0x1b743118249029a)) (q (w 0x3340e08b8f0cb2 0xc63e980130062 0x1f22066c64d1ab9 0x81c5c4890905b6) (w 0x403418386bd0f9a 0xf643ee81710616 0x19342878d3b070a 0xc4066801308a2))))) (q (q (q (q (w 0x12b4607414d8026 0x25720eecac71aee 0x1eaa11aceb10996 0xc4066814d03ba) (w 0x5363e587d30026 0xe6c00a8005044d 0x4a130c40518d6 0xa2601887dd019a)) (q (w 0xa56797804f0931 0x149c5fe82210159 0x2f340cd84b7174a 0x2e2400986950a7e) (w 0x179c3e6904f02ee 0xc414487c90fae 0x20020a6c7d3029a 0x394c878800f1532))) (q (q (w 0x381440287af1462 0x1974187419b88a2 0x227c16c8ba70c2a 0x273c08084510336) (w 0x4c326850f07ee 0x143c1fb8e290fba 0x4c0eb864d0026 0x66e00984510852)) (q (w 0x3c7298a970f7d 0x11c42598a4b06a6 0x114470289130c86 0x1dc40f680ac8443) (w 0x1eca144cdb717a6 0x88400783911ca6 0x1a5414487d506a6 0x12cc5d28a4b0652)))) (q (q (q (w 0x3814489864308e2 0xf643eb801308a2 0x1f7400984510852 0xa2659a8ba88443) (w 0xd74714819b0441 0xc4214850f07ee 0x66e00984510c9a 0xe12110c6b916fd)) (q (w 0x1f0c14ec50f0012 0x222a14fc64d0442 0xa8622888090d72 0x43c44ed8c5b1491) (w 0x1f0c287800906ba 0x71c42c8871105e 0x4c326829f0542 0xa743d541c78336))) (q (q (w 0xa760cd864d0026 0xca40a78ff90695 0x43c408c89db1a1a 0x24249835d07ee) (w 0x1ffc3fc87af0a1e 0xa7e228864d100a 0xb640d186151821 0x124c8788101113e)) (q (w 0x4c228864d0012 0xa7414f87ab075e 0x66c00981c70cea 0x88c0dc87ae8347) (w 0x75c0cd81a30d86 0x220c58941a38026 0xb420e3c247047a 0x1261c28f2f0092)))))))) (q (q (q (q (q (q (w 0x126414a804505a1 0x10fc03f42238092 0xb4411582511d4a 0x1264027804b008a) (w 0x1144326865906fe 0x68c363407f8026 0x1b0c15e419b8336 0x1b545a783768347)) (q (w 0x1eb43e5429d84ca 0x4c4e7819b0202 0x2414404429f8062 0x3ecc3a742a1903a) (w 0xa8465981250166 0xe441ca841100ba 0xca4080812b08ba 0x114423884b31496))) (q (q (w 0x1f643e686430512 0xfdc714829f1226 0x10a4702850f06ba 0x11443268031139e) (w 0x1f22144c19b0026 0xa860cd829f943e 0x1f4a155cb990fb9 0xa840cd82ab1436)) (q (w 0x27415342ab8512 0xe1c155409d8c9a 0xbd4091809d0242 0x66c09580130542) (w 0x222c110409d8512 0xa243ee84510d72 0x262c3ea41238026 0x9a4143818b033e)))) (q (q (q (w 0x270a110c64301da 0x19640e380490446 0x12600984510c9a 0xfdc1658883174d) (w 0x67424c8281189e 0x1fc007812501ea 0x114432682210092 0x2740d1819b0256)) (q (w 0x1f4c09180130512 0x4c144809d0346 0x1fe326829c8093 0x190c03f80490fb1) (w 0x1f34144809d0026 0x1240e087dc8093 0x26ac736407f8026 0x1f52091c581013b))) (q (q (w 0x1f64181869505d6 0x40444f8a0b0416 0x3401881230b02 0x1934519807f0026) (w 0x274203fc0490026 0x1ffc42c834514f6 0x1f640e0807f10a6 0x1fe0248013001a)) (q (w 0x2372091cd0b0f85 0x286c3de84cb0ad6 0xd7408081c10246 0x1f4c17a8451091e) (w 0x3401887d91b36 0x1243268a3300fe 0x150c687407f8026 0x92469188e70cde))))) (q (q (q (q (w 0x123c03f864318b2 0x345c781c11a76 0x4c228864d0092 0x34cc5078d008093) (w 0x1fe31d84510cb6 0x5dc602821f060d 0x1f243e58011082e 0x1f34334855d0c9a)) (q (w 0x1243ec80131762 0x49615987f68247 0x4c03f81230f55 0x23da091c7d30092) (w 0x276c16c83291ff2 0x1f6400987c9113e 0x2a6c42c419b8f9a 0x4040cd88550ffe))) (q (q (w 0x124c1ae80f10ae2 0x1144326850f0cb6 0x48c00980491762 0x68e0b882348337) (w 0x76c0028aa103b1 0x8bc02e80610cba 0x32c4806839b11ee 0x105c7be817705b2)) (q (w 0x20143fc88090fee 0x2ec43d584510d2a 0x66c32680490026 0x301412040058246) (w 0x8620e0c01102ee 0x71e5bb89911cfe 0x196436e81c10f95 0xb6c13089088383)))) (q (q (q (w 0x81c0f386bd1712 0x114c0bb89871efa 0x19340e0881910e2 0x2a820e0c01308a2) (w 0x403447b888d0cba 0x275c0bb82d901b6 0x20bc40689871efa 0x1eac00281c11056)) (q (w 0x66c02480131762 0xfd2002c7d30246 0x27440441238d72 0xc746c783b0813b) (w 0x227c188834f05b2 0x149c259802f08de 0x48c5d889f5013a 0x124c0808d3319ea))) (q (q (w 0x5942b8864d08a2 0x3c403d814f02f6 0x1dbc00980490cb6 0x114467a865b00f6) (w 0xbe00280490026 0x264473f81e51efd 0x84c35882d91106 0x2767b985f10b6e)) (q (w 0x3f8439a80a31981 0x84c2e6872707ce 0x163c6218f730be2 0x48c3ee40a3882e) (w 0x8e20cdc0490026 0x3c9439a81071a8a 0x16dc2fa820707d6 0x27435885970b1e)))))) (q (q (q (q (q (w 0xb6420b82590606 0x3f44024409d838e 0x27432e89b30146 0x1574181864d0d2a) (w 0x2ec43e6819b0092 0x1eac3ec80490026 0x1f4c01780050f92 0x26ac5fb8800800b)) (q (w 0x15b4358402f9012 0xca4017889f05b2 0x3641d884d708de 0x196c80380f10ae2) (w 0x19342878e051d7e 0x404024845114e2 0xbe0098005139e 0xa6326863b0051))) (q (q (w 0x1eea04ec1690249 0x1f0c3df857114f6 0x1242288a710052 0xbc3e48013000a) (w 0x75c002c7c9143e 0xe0449a40298026 0x19345d484991fd6 0x1934052402f837e)) (q (w 0x1240028029037e 0x32041ca40298f96 0x3661158fe88147 0x1f0c078c96d0f75) (w 0x15409d81078f7e 0x7c0118bed0966 0x6640ea805718fe 0x176c0808997048e)))) (q (q (q (w 0xa8c3f1862d0ae2 0x39dc0178d1116da 0x114401482f50246 0x146cd8049037e) (w 0x6fc052401f8026 0x7c06987cb0f56 0x4c02480051b36 0x1fc3d540058c9a)) (q (w 0x364a00fc0130092 0x3443d5865b033a 0x1b7400980490c9a 0x1b1c00f80050cb2) (w 0x6c43e4401f800a 0x2ec43e987cd003e 0x1f2c3ec80130092 0x1f6412189e88047))) (q (q (w 0x2412014c7d30f9a 0x2ec4014402f970a 0x1f2c009801f0092 0x34143ee40238046) (w 0x1240918029882e 0x1245d887cd0026 0x8c00f87d30026 0x29c4301401f8fb2)) (q (w 0x7c32184511c0a 0x4c02480050916 0x7e0a687ca800b 0xb6433e8d390fad) (w 0x8e2658171060e 0x33c6e88ba51dcd 0x205c12c89d701c2 0x1f4c26580230fee))))) (q (q (w 0x123c080835d0fba 0x334228864d1466 0x1f22011c013000a 0x161c00286c10372) (w 0x12011c0050046 0x8e01180498aea 0x1f7202acb671415 0x1fe0098005019a)) (q (w 0x17ec134845b1821 0x123c2a188e71226 0x19342bd8c591a76 0x29632180cd08a2) (w 0x4c0028023003e 0x3f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1148549861274738809),(3,8120885333),(4,968391030826279047),(5,100065759912069),(6,123709488275657),(8,4169401049958079438853),(9,17114497145),(12,508960090045816887),(14,139103321989303),(15,631418941535313043725640712313),(16,959350842464444468),(17,77077286141694958757683253),(19,1139534415212847257),(20,1134969235014492185),(21,98417364869254),(22,139103321989175),(23,34154847921512250276519942),(24,77077876473539064499798137),(25,12953264180),(27,47832446869511),(31,2619698896935246463015),(32,14363033724),(33,77380144799395826497880209),(35,7933059324530891366535),(36,1148544913472413817),(38,126457260597391),(40,139102516093015),(41,9408960995957830828192),(42,14646962521644497838084),(50,1148544911525994649),(52,1148543812014366772),(53,100609676443681),(55,932355636938809479),(57,1646712),(58,1139534415212847159),(59,118209782014004),(62,62128917159961),(63,1148539965199581305),(65,720660062951505936),(66,594280739471172763566899650624),(68,373889023844109959390608637956),(72,554662125221656750389438447670),(73,4612194981815834386487),(74,9371972926721148035164),(75,9482639881464035418294),(76,38387896282753508818911248),(77,9445818463005751959728),(78,7084369415174401466393),(81,14647043595785652609042),(82,5172611205551611280502578952609844),(83,16980386006),(84,62871743399174749788635270),(86,311994743623349224523654709292),(87,9445881516150522241184),(90,314474553042879639991171342361),(92,77078356151934826311049399),(93,17047715932),(94,140204712927451),(95,74357940935341591244218515),(96,9445872500154503274641),(97,42540427911500629040688549874123587637),(98,77380624540842532445487277),(102,9408979020803647135957),(108,91270471360521),(110,819690320177823768),(113,9076766462650870865972),(115,55531041890309),(116,84122639949876),(118,117107988783156),(119,84122639835188),(120,8412399913481976643608),(121,6752080344761731047497),(122,117107988668468),(123,684629066775560245),(124,139100503253044),(125,116551923965977),(126,954845044417790005),(127,450407795855368217),(129,83569393967159),(130,3172943575015552524292),(131,9298240002414709800984),(135,7379269653164534194229),(136,1876080),(137,84023517582450822507331602),(139,74357940782199408543555636),(141,9076622340863509930016),(147,633902377658524322439152197685),(148,1040432129505288244),(154,16783491353206144923873190786567094278),(159,309513120667443387375297273860),(160,8781519478279179124878),(161,4612194980717128228937),(163,905311496300576916),(164,7047507517102942773384),(168,1144053407936053374),(169,4686036001306939408446),(171,1876088),(173,9334953287748799856712),(174,1026875694917255192),(175,1157557610485874752),(188,4686035998007196393489),(195,9076766475296462790809),(203,11611185204),(206,11074052148),(207,15369281588),(208,9076766458802043297844),(209,8389402689),(210,604183958513249633632395526277),(211,1031441424602669108),(212,16711688345),(214,571987392802971655),(217,4685936913317500477465),(218,1040449724912951449),(221,9335011883480141717557),(225,1040437629076996246),(226,1040449723704688772),(227,279805280065893262332160024601),(228,42540427911503652240829943319387906160),(229,824255499839086727),(230,14227873885),(232,134150687367220),(233,2089303612808252278287980057387012),(237,4648863265240792809516),(238,5172638440232475527342328957313076),(239,139102583955577),(240,9408879926766491590809),(244,55531914272813),(245,69827377504303),(247,563017027187785773),(249,127005807640630),(250,76171329511625752029855796),(251,1139516820543406132),(252,34155954870277360027344921),(253,38084963630896470066298900),(255,1135030266232520913),(256,9002979499001624666265),(257,14942191480071398768646),(260,69825900978223),(262,30239925592079),(264,139104865656919),(265,61026586763311),(266,38387453335714109019439118),(267,100613635973172),(268,2292164854299797573498757078728710),(269,8322211925),(270,139654687866992),(274,15101247612),(275,277320633504121257557170995209),(283,1134990674685763608),(285,2535578530158677593911294081310736),(289,16912228445),(290,1139543209829392544),(293,16174760113),(294,1121514518138265747),(295,314474553042879642188718202902),(298,4058747614811174461495),(304,184099334957935815272995694538701657856588919381164057),(305,5608368711287790272536),(306,12282388532),(307,12550823988),(308,12013690932),(311,8301904111468586385432),(312,69521167687169557197676697),(313,83572884037685),(314,990909028292042804),(319,9298113844997677424737),(320,103365100077108),(321,1098981675118133300),(322,1098981675118002228),(323,1098976176620339252),(325,572019281593229374),(327,572025879065534511),(328,495452589698260999),(330,4990042282019698233650276585496711),(331,1315106069726666773),(335,12214247449),(337,104465886920854),(342,37783101282031963457568812),(345,35737684934681),(346,69822948237338),(347,752161617823326281),(348,959377231817392180),(352,138003139313814),(354,76171182099814290253684820),(355,7932775561465785278526),(356,139100906020916),(357,106115557072948),(358,1139543209829204020),(359,8486470657789723353225),(361,105565935550637),(363,1135011022429847605),(374,9334737114967692730421),(375,77380329352431345463648308),(377,106115691372716),(379,1148556456263917743),(384,1026937271394009175),(393,983142),(396,7379269648765816676439),(402,9445881507353623863456),(403,9445746381770938777753),(407,314474553005990649944881946668),(412,4686036006255144214590),(414,1004359347591594057),(422,1031444175731146949),(424,4095438422831675006982),(426,17593863946245),(429,1148557006959288372),(437,572025879065714767),(438,463918594066161671),(449,1148524020133732499),(457,9445818464107209818298),(460,1040432127760121943),(461,4990022472863264430258459691393032),(462,3173168772590046748692),(463,139096341798996),(468,224306412503116),(470,14227529781),(473,3800421132488084480022),(475,51132458672198),(476,563017030140936269),(478,633902378470248616777636913335),(481,9335137992515239993397),(484,9999671349),(486,4686031508153813434415),(487,1769943792292634630),(488,4362510361),(491,314474552969038610054706028588),(495,69827377635407),(498,802222928558244474498472001585),(508,1148550409083945012),(512,348491518001465400756475900810715731574837),(521,508967237811183693),(528,33853243727977340482420752),(529,76775866442592142153121844),(530,2292162378722356362563332591394822),(531,9335047914476721348704),(532,77077507516134644034158792),(533,77380661398322226495414472),(538,4685968437415044980791),(539,609131486950461216205479379079),(541,9445881507352281227316),(542,1139543211977056444),(544,959376681726009396),(546,139102583201888),(550,238718269719232517),(551,14351972260597132320786),(560,563012082606972981),(569,10201079841),(571,454903699236659205),(573,1139534414206214216),(574,572025877320769606),(575,1148554809278390455),(577,508963389251969103),(579,47834259382294),(580,8322490455),(582,123155503390753),(584,122060220711062),(587,4686036006804967317569),(592,572019282331172911),(597,14362288213),(598,1148544363515273416),(599,14363033721),(600,123709488177236),(602,2555823798538430366061444473651232),(604,38084963779533401053650969),(605,37782363340203724858834988),(608,436895898267099168),(622,572019281995743270),(635,8486470657790193361049),(638,1148557009911996468),(639,4649007398023202455628),(641,77380661308244186030014624),(644,64382863883806372770381877),(647,1108007568553976006),(648,7932924192898811830375),(650,563003285440143392),(651,609136020865038153478327918729),(660,6174711861),(663,1463717709329129476),(665,16118796218247631296296920847959080966),(669,15089796980401340850194),(672,213861857525859),(675,4501496501875354517541),(679,138552692973661),(680,1819522976182550572),(683,1013427027100229785),(687,69827377741871),(688,3800475183379724541977),(705,140754199961652),(716,50583239565332),(718,69827377799213),(720,5192928280801130274913741813850164),(721,37480722248663321169739820),(722,2555893128923655251886275522117657),(723,77380661164111953040408628),(725,15053106167432971141196),(729,1135037412252459180),(730,1135037413527888044),(734,37782363308677425270931460),(740,56630687965263),(741,20937612838337926415639070233078210578),(742,38085258954455229361668140),(744,40133852315665),(752,572025328839942191),(754,1144046262788145343),(756,8449577176787116400692),(758,436900845800923153),(764,572013784303329327),(766,5192928282312287594472423474921662),(767,968374537145335961),(768,1139528365683712054),(777,38388006967750691788636218),(779,15368847432),(782,633901168695811224612172939479),(783,124807321936022),(786,1139534415010627648),(795,4665486587137224480622652510617624),(798,16980549684),(800,16443547700),(801,16443416628),(816,563017579560869933),(817,69825498456119),(832,292764215503224854),(833,77380660758732454326886425),(838,954863183070994486),(841,46733204037657),(843,117108727029910),(844,4685936918815997894663),(854,1153061708313116862),(855,9298185943824139460677),(862,68725987041312),(866,139104932864213),(867,12952436760),(874,1107991623890296884),(877,4685981960860659458085),(879,213856219611140),(880,53332018872340),(881,216055242866692),(882,218254266122244),(884,213858904293420),(885,222652312633348),(886,3318039),(887,224851335888900),(888,959351393092788276),(890,27203708975707365537128454),(892,3350793),(893,905329638242435217),(894,3318029),(896,3186967),(898,3252503),(899,1842001386330562566),(901,3350807),(902,572010484829167648),(903,12885696545),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(913,122060220711091),(914,3350823),(915,216057927548972),(916,14646976032994075500562),(917,217707194990636),(919,222105241501740),(920,224854020571180),(923,14610325736477352624144),(925,167681563672652),(926,216060075294796),(927,220458121805900),(930,46730922041352),(931,62128917282833),(932,959370085729984564),(933,3252549),(934,3318085),(935,18777373904276899189622926607334391817),(937,1148554810285105371),(938,3318087),(940,222657145061452),(941,2039910),(942,217709342736460),(944,3318111),(945,963886880704634934),(946,33853465129440271045009424),(948,9039940546092196282568),(953,8449568160240133120050),(955,140202833862860),(959,37480722248671019093557292),(961,27203930345656096844718084),(962,4612122914325856264217),(963,963886881375723584),(966,1098968479300739124),(967,9372026958920956649616),(970,4685981958111478079561),(972,2089303610390326816050881071562756),(974,1148557009912316124),(982,35737684877334),(995,69823350890521),(1008,1139533859148005463),(1010,8523538517),(1011,1098976177224319028),(1012,140202699579596),(1013,8264825944947502260245),(1014,51682885181459),(1015,572019281995980887),(1016,38386973769907787465433108),(1017,139654687866952),(1018,139104932864084),(1067,1139534415145738326),(1085,463922444504809545),(1086,69827377741886),(1087,73751559406502081165688884),(1090,69825297276990),(1091,9408852908468268966041),(1092,46732935602201),(1095,382835107062423557),(1096,391843406298685460),(1097,572024230469492798),(1098,1153061706769506511),(1099,1148555906574876724),(1100,77380661420850671200747726),(1101,572017630178107414),(1103,34088551882774),(1104,1148557009912430812),(1106,37936708091909),(1107,9076667379610039926836),(1108,84122639843380),(1109,135802303709236),(1110,5639163528150468754710649362259974),(1111,3557179417),(1112,59380405968901),(1113,3542202753600629358668),(1115,7858979576871375118373),(1116,990909030103982132),(1117,1157494381789249600),(1118,69521167687169556727668870),(1119,106113677860960),(1120,689133215487361088),(1121,1148557009912299708),(1122,1148557007965921332),(1124,1148518522239320087),(1125,16979533911),(1128,100063611781174),(1129,454914145604149284),(1130,2039880),(1132,136902083379264),(1133,105561170149440),(1135,616563056195096252046170423348),(1136,69827377872990),(1137,139104933036257),(1138,572017632325853206),(1139,968384434159108228),(1140,9003024534998502449353),(1141,69827377872958),(1142,4685981957011966451797),(1143,76472860093849492673151029),(1144,4686035998007800373303),(1145,9408979022453115945148),(1146,2028481149447986733830678185058374),(1149,1153054008711544992),(1150,508966136420245521),(1151,9408979022453854183644),(1153,135800693096500),(1156,3320765255823988736044),(1157,140754200461527),(1159,16577388670),(1160,117110606028852),(1161,117107988676660),(1163,959370087005102132),(1164,9445872513898734166068),(1165,1121520016971981000),(1166,1121517267924459668),(1168,1148524020133937302),(1169,495452588758982663),(1170,127006345191574),(1171,1107986123714617407),(1173,1035942826683719814),(1174,572019281996005438),(1176,959382182505422900),(1177,8707894651364685938852),(1179,453136229485999194528797089862),(1180,140200551833772),(1182,39034340671495),(1183,633898146602546530435076145214),(1184,76473782561664169179316385),(1185,69825498669118),(1186,116010759012502),(1188,100615582834825),(1189,88255274419400942658158596),(1191,140204444647617),(1192,2576175524018721153735848651767828),(1194,9002993009801110864020),(1196,34155475169369098644021280),(1200,968374536339898420),(1201,436899746289295377),(1202,100615582834820),(1203,572010484829126688),(1204,31133455808768451700531209),(1205,8389607521),(1206,68727060865116),(1207,2535568621801959056138523656634372),(1208,7859258812694266855476),(1209,8523849820),(1210,571992890495352870),(1211,16845348956),(1214,33854018585810625662386222),(1215,34156213048132648741224464),(1216,563003285574180917),(1217,391851654649405462),(1218,139100905914420),(1219,3691421732),(1220,178676679950412),(1221,68727060865060),(1222,572010484829143110),(1223,56628540219439),(1226,486444291267928132),(1228,140200014872726),(1229,125906699345972),(1231,571992890495377446),(1234,16712114228),(1236,4685909894469454929945),(1237,8855464076159572877366),(1238,508960090381426720),(1239,436900846203641888),(1240,4685909891719534927897),(1241,68727664943149),(1242,572025879736623159),(1244,117108257234996),(1247,508960090381090833),(1248,8855464086055177527368),(1250,9408852908469007163545),(1251,2576138397605417973879515526840364),(1252,8412616117598292582454),(1253,68727664648261),(1254,1098981675453677620),(1255,1148541614467752086),(1257,8254824468),(1259,3691421716),(1260,454914145604149268),(1261,508960089106333764),(1262,37783101264013718066831385),(1263,72543961396629103543132180),(1264,4685959439013628117054),(1265,106115557081140),(1268,4169401060404647960601),(1270,609123930057148818479163039817),(1271,74357940782199408342237236),(1272,382835108740366361),(1273,508960089911664672),(1275,69825297104947),(1277,391858252256043033),(1278,53332622876704),(1279,572025879736918108),(1280,436896998315434009),(1281,136896043286552),(1282,81915763957782),(1285,30240126844950),(1286,103364361756724),(1287,139103053717710),(1288,9664471073),(1289,29138735996936),(1290,1013427027905249413),(1292,247727118711201797),(1293,68725986730009),(1294,5839167513),(1295,3691421721),(1296,74355690090206353730830356),(1298,75566940623001156706558099),(1300,5839167541),(1301,508960089911664705),(1303,77380661164109202516140133),(1304,959350841658974309),(1306,1121518367436062918),(1307,91268592312357),(1310,131947905556553),(1312,508960090515800137),(1313,132504573739080),(1314,563012082338439233),(1315,68725987065873),(1317,1098996520874180756),(1318,4362469401),(1319,2361467000100808409132),(1320,68725315903541),(1321,959367336212602932),(1322,495452589698629654),(1324,631425893781194101271981383892),(1326,954846694020915332),(1327,1008911879916142740),(1328,1148524020133732487),(1329,508946894765105169),(1330,572024230469492830),(1331,1824004580007124998),(1332,140754200477909),(1333,67294743462145358904603691075447914528),(1334,117657945956485),(1336,1040455223410835663),(1337,1108009218089869510),(1338,959335447690780693),(1340,454910296507842580),(1341,7858875987482875715637),(1343,563017027993190445),(1344,60480052568102),(1345,8389607509),(1346,74357424376964631934189702),(1347,1107994922022486151),(1349,38387490413869084560539692),(1350,2555860939762476901350322098241609),(1351,91819959591047),(1352,572019281996062758),(1354,495452590437032015),(1359,9445818456958974992544),(1360,68727664943205),(1361,4095636583414302564358),(1363,105011884302430),(1364,563012082606833700),(1366,990909030104334388),(1367,959367336682528904),(1368,68726255427657),(1369,56630687752199),(1370,463922444504735766),(1373,1148524020133584948),(1374,103363288014900),(1376,8855401035659521876039),(1377,463918595878494230),(1378,508946894630887441),(1381,8523364136589280223366),(1382,1148554808607285441),(1384,8892344059559316553780),(1386,9445818439363969941556),(1387,495452589698654246),(1388,1144019871287713966),(1392,1107986125392363572),(1396,117659959222405),(1398,4685981958108189401125),(1400,508966136420106257),(1403,463926292795432998),(1406,1121520016569147575),(1410,1139534415078768788),(1411,68725651185689),(1412,1153045206041075745),(1415,9076694401206528942132),(1419,123152148201544),(1421,1121499673590530100),(1424,4612194980715517452305),(1425,5704704053),(1426,4169401060405856100425),(1428,633902376145341804362129260566),(1429,309519165370188809832652644356),(1430,9371972920119111884869),(1436,100616522317956),(1437,279803768650386851059879829536),(1438,1148550411231920335),(1440,67625804152854),(1441,572025879736737840),(1443,1085491220019945617),(1445,98410451886102),(1446,117106310848599),(1447,1098981675117879348),(1449,563009333827960868),(1451,563005484463366169),(1452,508960089106317320),(1453,53332018651161),(1454,314470321470447071964445335577),(1455,46733808017428),(1456,140754200223957),(1457,1026899887461793857),(1459,1787959290313760772),(1460,1837530776884428881),(1462,9408911456361728368806),(1463,463926291318824992),(1464,212944427136656475319624056836),(1465,3173083187703512612868),(1466,47832917008403),(1469,69825498669088),(1470,572010485097603104),(1472,106115690905654),(1475,15053106176229332672544),(1476,563003284903239712),(1477,13221855373),(1480,1139528917520589001),(1481,222652782518278),(1482,572019281996062790),(1483,69822679752751),(1488,69827377897573),(1489,35737684877320),(1490,8389361723),(1492,118209782145156),(1493,69827176046639),(1494,572019281391910959),(1498,25390246441303524520402950),(1499,1148557009375387855),(1500,1646694),(1501,9408924967160811806772),(1502,2292164853695851285129792976248857),(1504,68726255427661),(1505,56631425687559),(1506,56631627227183),(1507,59380540940324),(1508,436896997912944662),(1509,463924644064911433),(1511,1139516820878950452),(1513,59380540940356),(1514,14610393316862055751712),(1517,55531578957860),(1519,787368252881775604444546121774),(1520,1013427027972497541),(1521,117111142899764),(1523,9445818456958840709280),(1524,31133049948873632765902864),(1525,59927746158624),(1527,13490077833),(1528,572024229395554336),(1529,68727664844845),(1530,69823350923296),(1533,68726255132717),(1536,4685981958109330333718),(1538,328793011515498503),(1539,74357129229057801099329671),(1541,35735805804564),(1550,3557064729),(1555,50583642480708),(1556,9408947495606255362220),(1557,68727060791341),(1558,34088820334614),(1560,73752887671172173986431108),(1564,74357129229057802105979026),(1565,97926681115942210632744964),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1108009218089869462),(1569,563012082606932016),(1570,9187564039927511089359),(1572,563003286044188704),(1574,68725987065888),(1575,137999716352052),(1578,29140346839060),(1580,968391031362986036),(1581,138553499295951),(1583,116009483796532),(1585,126452360945775),(1586,4949472508331970144641943371546677),(1588,1148557009375371469),(1590,68725181661209),(1591,62871263855890825760309384),(1592,563005485335814217),(1595,463906499438460975),(1597,2089231806845254059076751080964100),(1598,56631426162767),(1599,9799082121),(1600,1787969185918369801),(1601,35737148006417),(1602,999917328870596761),(1604,10773353456489376153604),(1605,123705327009937),(1609,572019281995808830),(1610,16711024712),(1611,436900845800595473),(1613,69823350890528),(1616,2619698896935045136423),(1617,572025879736934494),(1618,140204444647649),(1619,4686036006804967432240),(1621,4685981958111746515017),(1622,139653010940109),(1623,572025875844210733),(1625,563012082607030340),(1626,68727060865092),(1628,609136020865038158979241525385),(1629,98531217821736868141146180),(1631,572010485164662857),(1632,508960090515644448),(1633,139104933036225),(1634,968382783818088601),(1640,508963389319012425),(1643,38085295888482371839295534),(1644,968361891083649159),(1646,1974374),(1649,55313042283370591749333065),(1650,1108003720128938134),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1654,1121517267924459716),(1658,1040449725516685447),(1659,117659958190103),(1660,563003285842878496),(1663,572010483352526873),(1664,1098999269653364869),(1665,1121517267790217349),(1668,29139205824534),(1669,53329870921750),(1670,10268852361),(1672,118209782268051),(1675,38386973832958183657906197),(1676,959348092879904869),(1678,75321446023236),(1679,76775202269755489650253956),(1683,3689610048812018343940),(1684,9187478466036428349572),(1685,1108003719927685270),(1688,1098995421161300116),(1690,9408960992110882447510),(1693,1108007568553951367),(1694,1031441424938221620),(1697,9002970472558433034292),(1698,436889297707253777),(1701,138003609215111),(1704,572025879736934462),(1706,968358592548855860),(1707,4362469393),(1709,1121518367771648213),(1711,2089338270595290063989420543066116),(1714,571992890495352854),(1715,10847149437785721061430),(1718,6510092350),(1719,8228180212511533465736),(1723,990910129816936500),(1724,1031445275377049801),(1726,292768062317453333),(1728,7932955736241568268438),(1731,91816133935174),(1732,17114833145),(1733,1148524020133838998),(1741,999917329071923353),(1743,125906363514932),(1745,423386197419933718),(1747,2089249138005804045390101610545156),(1749,1040435979809603750),(1750,968391031631978620),(1751,125359158239381),(1753,38386715538020300621275180),(1755,563012082741321796),(1756,4612235519709502054470),(1761,123709689569481),(1762,1071983720075411639),(1764,8389386331),(1765,8523849825),(1767,999917328065290393),(1768,563000534513369133),(1772,1031424930250530868),(1774,14832099453),(1779,508967238280945737),(1782,9335065929424986906676),(1783,118208238657684),(1784,1080987616432824385),(1790,1139537163924217958),(1791,9445746381771072995481),(1792,572025879535558743),(1793,68725986951200),(1794,1148541614467727495),(1797,1139533865389334624),(1798,1112515566226948150),(1800,9445602264932789985425),(1802,1153045214430617760),(1803,508960090381426753),(1804,69827377619015),(1806,69827377242133),(1808,1139534415213011092),(1811,454892702778163205),(1813,75566940623003356736667826),(1815,38387195238944507204976679),(1816,463918595274121235),(1817,53332488618049),(1818,56629546967087),(1821,495452590436966473),(1823,391843405828882440),(1827,139103322218702),(1829,572019281995890735),(1830,279803768539697356875224891396),(1831,4686036006804967399511),(1835,4649011904371877331020),(1838,8117535783463566106676),(1839,1324114371378864147),(1840,14942110415278106107910),(1842,1013416029299310728),(1843,68725986893841),(1844,1076457079710187656),(1845,139652338819167),(1846,8389492833),(1847,1080917243191697440),(1848,53332421533776),(1849,62127776063527),(1852,307043285955912527111399260236),(1855,34088551882759),(1857,572017629976780822),(1858,572025878663061551),(1859,38386900045993434027507756),(1861,8302003220901925413017),(1862,563012082338439193),(1863,463909248888594464),(1864,3763342978061292322820),(1865,1144037465621504206),(1866,117108257243269),(1869,1139548706716352662),(1870,2656412220204165152772),(1871,2576175538829759720132764454305838),(1872,4685972942113311342617),(1874,508967237542551600),(1875,35737685041177),(1879,8993669139),(1880,68725987065921),(1882,1876040),(1883,572013781216305199),(1889,3689587533012904591366),(1891,572024230469533775),(1895,1783478785128718412),(1897,8389304373),(1901,990909029500002437),(1903,391847256133115929),(1904,572013781216280623),(1905,1139542655241158743),(1907,255033179546553311831286497284),(1912,549493036447866899),(1916,1144030862041358423),(1919,391843405828792327),(1920,1144031967324389497),(1921,14228070487),(1924,8302003219252859297939),(1925,968391028141875336),(1926,968374535937269896),(1927,77380144799410672321093833),(1928,59926940852244),(1929,572008833883758630),(1930,391851654649405465),(1931,1139534415213011140),(1932,1139534415213011077),(1934,572025875709927444),(1935,1315079681447600149),(1936,968378385771577497),(1937,688320655740154108318809391110),(1938,3689587533012904648710),(1940,38387564173826530413649952),(1942,135802303840308),(1944,8523849836),(1945,4612194981816908029997),(1947,4686036006804967137335),(1948,122602056712224),(1949,35738087776288),(1950,3959857172),(1951,495452590168531017),(1952,4685981954812607651913),(1953,46733808017433),(1954,563003286044237904),(1955,34156176249234388490338350),(1958,454910297112125460),(1961,563005485268770889),(1962,14362312789),(1964,572024229798355023),(1965,454910296507981844),(1966,454910296507981849),(1967,572024230469304367),(1968,563005484866117705),(1969,572013783632502857),(1971,436891499951816712),(1972,69826370871355),(1973,38387933104204405648506956),(1974,68726725271643),(1976,1139528367697559616),(1977,8389492795),(1979,62126769553453),(1981,62129789599789),(1983,3763397025106856566790),(1984,508963389318815791),(1985,563017031214809165),(1987,1819524072808636460),(1989,14646994047940528488452),(1993,125352849416305),(1994,56631426015279),(1995,3726656680789191073817),(1996,30226466282644251840389124),(1997,905332389907071057),(2000,62128782958640),(2003,572025876515315765),(2006,2039920),(2007,83569729634328),(2011,6715186868710013722689),(2014,572024230267854903),(2015,563012082606973001),(2017,68726724927508),(2018,572019282331312175),(2019,8449599697538193727694),(2021,6752310062980900307046),(2025,125357815488637),(2028,9076667379610442629270),(2033,5704687621),(2035,16710942792),(2038,13429788191944442880044),(2042,802222928558244474498941788230),(2045,2140029502324100734982),(2046,436896997912944672),(2047,123314603001751481291939888),(2048,37480722248671019093499948),(2052,9445881521098123124919),(2053,38388006967722100727685126),(2054,562985691106353184),(2058,51131653275669),(2062,864796144500572213),(2064,680100174420918345),(2065,106113677393944),(2067,9445872508950931685428),(2068,237713202851774116047855476780),(2070,684630166488514613),(2071,572024230469156911),(2072,100061396803607),(2073,1876070),(2074,1157565304919687264),(2076,116556286443604),(2077,4095609582160590848076),(2078,38388006891177951707627582),(2079,1974344),(2080,917576),(2082,138546049228892),(2084,572025877454987272),(2085,14462711280079942893574),(2086,40135731388433),(2098,1085491219885859022),(2104,132506252427473),(2105,819738700769837077),(2113,1148518521837396100),(2122,1139543212782469326),(2123,314473646016437503046470606892),(2124,38386715538020300755558444),(2125,2515298598248603998723620597235756),(2131,436896996301938708),(2132,139104932864215),(2133,69826370822199),(2134,53332018855968),(2136,328780366661976081),(2139,680113367083835445),(2144,62128917159968),(2146,62127776047141),(2148,1819524076029878304),(2158,34155881069802362142638084),(2160,10805059646),(2164,1892424),(2166,69825095983126),(2167,959350843269857414),(2168,117108257235078),(2170,55528894382085),(2172,139102919499972),(2173,391843407708028953),(2175,139101174472756),(2179,6715263401312416636937),(2185,6494001601646006837268),(2187,1139516821281890471),(2190,51130982113313),(2192,1035911484024823841),(2194,53331481927712),(2199,6752080350259691896919),(2204,508963389520404559),(2207,10847149437785721086006),(2211,1837530776884461600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721609 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b42e9829503a9 0x3d4314800f0d4e 0x24442d38283030a 0x30a4165819715aa) (w 0x193400f82530d82 0x2940ee864308a2 0x4c0118005019a 0x3984101401f8092)) (q (w 0x13fc2f6823a8047 0x1a5423c82610fae 0x179c00984510c9a 0xc2c1838207000a) (w 0x1eac5c486bd201a 0x12343e680131b36 0x7c03f80131b36 0x402426589768093))) (q (q (w 0x12450d87b10d82 0x7c6cd800500fe 0x142c387d30026 0x2ea2024c0050aea) (w 0x244c4f78287033a 0x2eec03b82650c86 0x1934009801f0092 0x2c632401f800a)) (q (w 0x16d40fe82d3064e 0x19c4125809b0afa 0x17f42e98b3d0d4e 0x33422884290856) (w 0x193428789cf001a 0x1e405540498d7e 0x15f40c18c65011a 0x24e417a8d9b0496)))) (q (q (q (w 0x2a7c4e7804905f2 0x13435f85fd0856 0x19342878e051256 0x12600684510aea) (w 0x1242d08913112d 0x15d421485d30d4e 0x7c35f800d1c0a 0x4c228864d000a)) (q (w 0x7e0dd8012800b 0x4c22887c90fba 0x14286850b0762 0x3c2c877814e8093) (w 0x1f4c2468e6e809b 0x1e635c83bc80db 0x1fe08f892504e1 0x34045d485091b01))) (q (q (w 0x2e403f8031037e 0x18ec63484e300f2 0xec4283801308a2 0xe2c002850d0a16) (w 0x1b2018c0490fba 0xec4634850709d6 0x4c002850d0a16 0xd6c2718d770f96)) (q (w 0x14286850b0762 0xc601887dd0026 0x1428381a30fa5 0x132024c0310f96) (w 0x1360b28a110102 0x4c3d58009189a 0x124018800509d6 0x1428387d280db))))) (q (q (q (q (w 0x1e450d806c80f3 0x594626406d8062 0x11444dc8d3080f3 0x1b43d5808d8c86) (w 0x14286850b0762 0x5ac660409b8026 0x14275809b0fb2 0x26c03c83f88137)) (q (w 0x124002803109d6 0x1428387d300da 0x1f0c5c887b28063 0x1fe405c807e8093) (w 0x20bc31d84e3003e 0x142c1d8801308a2 0x36b401880050a1a 0x142c1d880130092))) (q (q (w 0x7e01880050a1a 0x7c3e48a7b0fa9 0x1eac3ec81870b02 0xc432680130f9a) (w 0x7c018903e803f 0x239c0ff8436803f 0x34c45f18aad1226 0x12662c8b910686)) (q (w 0x7c321808d0f66 0x141c00984510c9a 0x14286850b0762 0xc43e6401f8062) (w 0x7c50d87dc8063 0x142c1d880311722 0x7e00980050a1a 0x7c32180490061)))) (q (q (q (w 0x141c00984510c9a 0x14286850b0762 0x1600285070fa6 0x1314420401f8fbe) (w 0x12641fd856e8063 0x6fc2ff89450c5a 0x1261be8651023e 0x1f72036c11f0289)) (q (w 0x146c29440799b96 0x1fe3e789fd215a 0x26e17382130d45 0x862052cf771efd) (w 0x199c15a8893016e 0x35944cf803b05c2 0x16e40e340ab84b2 0xc7a05cd0ab05ca))) (q (q (w 0x2e041288f21222e 0x21e43e2881f0f52 0x3b4c0b5817102de 0x3360b280051016) (w 0x318a068c9d30d39 0xcac3ea8e790ae2 0x91423489d90fb2 0x1e43e580e51da6)) (q (w 0x1f2427784f502ca 0x3340b8851d0a3e 0x221203cc7cd00fe 0x9423280fd124e) (w 0x20403680b1018e 0x1efa012c655023e 0x9440128237048a 0x100c0b28a110e1e)))))) (q (q (q (q (q (w 0x131429084170a42 0x1fc06680790f92 0x1e6c128802480db 0x1b43d9880d02de) (w 0x1f2426285210806 0x5c4066816500f2 0x2c8c03f816b00fe 0x47c3d540258f9e)) (q (w 0x1e617087c880db 0x425203fcbc30229 0x2edc450879d0a16 0x10042d7901c8163) (w 0x1e7446186b30fd2 0x18cc32385771142 0x150c05f40b18162 0x2e446bc80bf8762))) (q (q (w 0x9cc07b8a851a56 0x347a066c451205a 0x2c4069c57f0b12 0x11446ad8ced1a06) (w 0xc0c25987db039a 0x246a058c2430a32 0x3f683286cf1e1e 0x14c444a861d1131)) (q (w 0x48e35d87530a0e 0x49617090b7058d 0x1f642bf84610fa9 0x15dc09141458b0a) (w 0x35e41a180be8247 0x40b407b8a851a56 0x2474681863504e6 0x191c2bb845119da)))) (q (q (q (w 0x311407e40bf8f9e 0x1aec28381230a62 0x3f685487dc81ef 0x2fc0a281238fa6) (w 0x336205fc0b10966 0x3ac878852d1a1a 0x191c6ad891d14d2 0x2092075c7d30f9e)) (q (w 0x15fc42885891eb6 0x13443ee40e581ca 0x2fc07580e52152 0x2c63ed80b10966) (w 0x1f2a05fc54f0fa5 0x39632380b11986 0x356c6768d0301a5 0x34e34a84b308a2))) (q (q (w 0x2fa075c2310be9 0x73205fc0e501a6 0x2c433a88bb16c2 0xd841b486f481a7) (w 0x153c56687de81cb 0x2fc05880d30f96 0x6c1a040bf8fa6 0x2fe05f87da81a7)) (q (w 0x5166408b670275 0x536016801d100d 0x60e28085051f8d 0x66e68881bf1971) (w 0x1da20d8c36109f5 0x15dc51a853107da 0x328c41d41b98c32 0x13ac26888412072))))) (q (q (q (q (w 0x242c2c487dd0372 0x191c3688cc314d2 0x12cc05f87db01ee 0x1ed2058c0b10f96) (w 0x161405840bf89a2 0x39cc10a40b18fb6 0x66a07bc2e7041a 0x19542288c7f0242)) (q (w 0x10e36980428337 0xe040a5802b03a9 0x22f2015cd0d0f1e 0x3845b84047808e) (w 0x1eea070c259019e 0x5ac4d641b98afe 0x1f343d587d90162 0x70685487d28377))) (q (q (w 0x7020e3c7eb13b1 0x1f520e0c7db0376 0x32943e941cd972a 0x70405d81d78c6a) (w 0x7663ed80b10376 0x21920eec9ff0fa9 0x15fc0ee88411f2e 0x27fc0dc41dd8fba)) (q (w 0x1f7405881dd0f8a 0x1f640ec87db0382 0x20d40e388508373 0x203c7cb8814838f) (w 0x20047ae87fa83bb 0x15fc0e3847f01f6 0x3ec2bf80f081f7 0x15fc06f89de81e3)))) (q (q (q (w 0x6e407887bf1076 0x2c40e087dd03b2 0x3c63e681bb0fb6 0x1d6c3e581250f91) (w 0x59429340fb8352 0x93468680fb1e1a 0x3c405887df082e 0x144207dc7d90fb6)) (q (w 0x216c09287ff023e 0x3ec42988551026 0x1f6c07881a90aee 0x15fc82287d481e3) (w 0x2c407887d91b12 0x238c05d40f18fb6 0x10ac65240bb8c8e 0x3c405d85070d76))) (q (q (w 0x1f343ed85770162 0x3c08e8d2a8163 0x161403980b08177 0x2c69a40b18fb6) (w 0x18d42288c3112aa 0x24da005c577095a 0x3c61b285b9056e 0x307412e80d30145)) (q (w 0x134c3ae874b115e 0x275c79e82e88147 0x157c43e8ce901b6 0x49a069c73f0e86) (w 0x3bc463d40fb8d86 0x3e1c2e386a2824b 0x17c37286eb0e56 0x16ec4c4405f80b2))))))) (q (q (q (q (q (q (w 0x49e2fb85f51fea 0x11b431581cf1265 0x1b0c19241b98c7e 0x16cc1a681b88377) (w 0x5fc44389c51c2a 0xc643ec41b9848e 0x1f443e987df0eb6 0x1f6a0e0c7db0162)) (q (w 0x1f420e3c1c11b12 0x15fc08341d98162 0x41e87d87c30996 0x2074265896d11b1) (w 0x29143ee41e58352 0x1f6c08387db03ca 0x1eac0d4870e820f 0x71c0ec810702d6))) (q (q (w 0x1fda083c7d90fb6 0x3a343d781a91c66 0x201440484170996 0x41e0e387db020e) (w 0x105c0148e030f85 0x290427580528053 0x1f0c3d884cb05ea 0xa40b2816b02e2)) (q (w 0x41c3ed81c10fb2 0x71c3ee4029838e 0x6a438784171c06 0x1f343ec87db0052) (w 0x6a43e240298fa6 0x1cc0144053903e 0x1eec0d488148053 0x7063628624820f)))) (q (q (q (w 0x71e3ee81d90436 0x70610d81c10fb9 0x1f6c57e8a1d0f9d 0x236c655881e83cb) (w 0x15dc40b8635194a 0x15fc0ee41ff8fb6 0x20340ff880f09a2 0x1f6c0ec81c103ca)) (q (w 0x706014829f0fb2 0x41a0e3c1c70fb5 0x3294029857f172a 0x280c05887d106ca) (w 0x6a43d987db0c6a 0x29443da40538fb6 0x1f443ed81a900a6 0xa40e081c70162))) (q (q (w 0x6a43df40538f96 0x1f6c0e080531032 0x2c467b87ac80a7 0x86c3fa410780a6) (w 0x6a60ec87db0fba 0x329442e8ba110d9 0x15dc41c86350afe 0x14fc4b48ba28383)) (q (w 0x15fc6528865038f 0x3c43e7828d0c6a 0x7643ed8a290382 0x3ccc01f8b948383) (w 0x15fc4138a91194e 0x20a414680d71e7a 0x11843e7403f8aee 0x1aec2bf8a69104e))))) (q (q (q (q (w 0x704324803f1062 0x217a01fc1a90fb6 0x219c146857f038e 0xfc424882b0aee) (w 0xa43ed80b1020e 0x3edc3ad403f80a6 0x41c65287de820f 0x28a43e741078c6a)) (q (w 0x1f6c0d481070383 0x2c43e880530052 0x5f40408aae820f 0x71c47e87a8838f) (w 0x7343e288650b1e 0xd9431a857f194a 0x1f443ed83130382 0x6a43ed88d50162))) (q (q (w 0xfc0298029020e 0xec2014c0730fb2 0x259a01fd0f900de 0x216a029c41702ee) (w 0xa2037c8411402 0x2d746d140298b0a 0x1f6a039c4f311ca 0x83c2b440298052)) (q (w 0x41e28d88f48163 0x6a627684f11519 0x282a0e0ca1f1f5d 0x276c01c8219020a) (w 0x1ce201cc0cf16b2 0x1d1c5208239187a 0x379c2fb84b30b82 0xca4196854b08ea)))) (q (q (q (w 0x105c06380170072 0x1edc31d8451031e 0x7045d082630f86 0x287c3df87b90f8a) (w 0xa412c898704f2 0x5ac3f8403988ba 0x70668b89d6820b 0x1563958f7f00a9)) (q (w 0x3de12c821301ed 0x940e08b5b1065 0x213a0e0c0290716 0xe2c01281c100de) (w 0x1be3e980390052 0x1ed400380250f6d 0xa401c806f0f72 0x301402a40398716))) (q (q (w 0xc1c0f3820705b6 0x5dc50c830b130e 0x1be6be827880ab 0x35920e0c4111165) (w 0x15442d82e100de 0x39fc052405584b2 0xb84055899f01ee 0x1efc3dc87c5082e)) (q (w 0x25fa01cc03900aa 0x105c05c85b9209a 0x1563ec82591dc2 0x1be109898f1d49) (w 0x21ca02ac0550fbd 0x15602a81f919fe 0x32c63d81ed0db5 0x9644c38279002e)))))) (q (q (q (q (q (w 0x216c2dc8ee12156 0xe412c805510aa 0x964067827880ab 0x248c855872b0dca) (w 0x442dc806f1ef6 0x1efc3dc87c5082e 0x452008c03900aa 0x13cc09c8397127a)) (q (w 0x9e412e89f71902 0x3ffa01cc705082e 0x3d9c5ac81750472 0x1d6401c80cb1902) (w 0x293c39989430516 0x1cac39787310dd2 0x351411c85f68073 0x105c65d8b730a96))) (q (q (w 0x15637187510e6a 0x13cc404839910d5 0x3c92037c02905da 0x32c13b801700aa) (w 0x39c4227405584f2 0x65438885410c22 0x8e4738873a814b 0x152c2a485f70c22)) (q (w 0xe5c01e8d45065a 0x29402a805d16b2 0x9dc13c80170196 0xe4333825b0d26) (w 0x13d434e403d882e 0x131c06940558b7e 0x13cc7a0806f1e8a 0xe43338055007a)))) (q (q (q (w 0x104c1d4403d882e 0x9dc00b86ef1e4a 0x4002037c2790196 0x1bc02e8b590a96) (w 0x13d4304865f04ee 0x2eb47af8de709de 0xf620b803d0b82 0x105c01e90c51839)) (q (w 0x9ec0c59112807b 0x4401e87d8814b 0x1d541dd8cba807b 0x33048648f2909ea) (w 0x5dc20b89e900a6 0x325c275839a80a7 0xf402987d88157 0x1741cb403d8fbe))) (q (q (w 0x13bc037405386d2 0x199c12d8a651eb2 0x16e47bd8e4b0072 0xe63ec841700a6) (w 0x33046f383c11e51 0x1f640bb85b913d2 0x4401e87df0072 0x1d5a008c7ab0fa6)) (q (w 0x77a01cccbb0a76 0x1f740148013000a 0x143e840118022 0x42029c029007b) (w 0x37f443540119436 0x4600887d280df 0x2e61b28b291569 0x28e58384bf0145))))) (q (q (q (q (w 0x2c92008c0110f55 0x2fec2a840d3896e 0x3e643a58bc507ca 0x543ae8759024e) (w 0x1d43ee4015872e 0x49e3288e0c80eb 0x388450a8ba91011 0x4041d88137018e)) (q (w 0x29cc2878ce50a0a 0x7145f081d48273 0x29c40df82511a22 0x3c5c43588090f4e) (w 0xe5c1c880570652 0x49c09c835d14c6 0x1e5a0e6c45100ea 0x306366801d0182))) (q (q (w 0x2a4688808f0389 0xe040df81810336 0x30443588090f4e 0x4046208d2b0762) (w 0x1d409381391a12 0xe2c0e684030836 0x326c3ef408f88a2 0xe0475740a98f96)) (q (w 0x17403087d716e6 0x3c64063813d026e 0x49c09c87dd1c42 0x1f2a047c08f0152) (w 0xca4562407580ea 0x1d43ee8f170182 0x23c00884730f96 0x222431240758022)))) (q (q (q (w 0x23c444883e811f 0x4400e87c8811f 0x183c12880a48153 0x1abc85884670f4e) (w 0x20fc0df857101be 0x1f2c054886b1012 0x1d4008838b011e 0x23c00840a58566)) (q (w 0x744e48f42811f 0x189400e88030ae2 0x23c3e587dd0716 0x1d405281690022) (w 0x215c40840758fa2 0x29606b839c811f 0x23845d58fa11165 0x12fc81e8613149e))) (q (q (w 0x3cc45838f3d0b2a 0x197c4d9865f01ae 0x1f7c28c80a9943e 0x1d400880a502d2) (w 0x2dcc05988ee80eb 0x287c02e80610fba 0x29606b8d09027a 0x101c2088f6b1259)) (q (w 0x49e72585e1079a 0x2943e780df0739 0x3154576827c814b 0x1f420cdc0d70273) (w 0x332052c011014a 0x18ec78c87f70caa 0x1f7458280c109be 0x189441f40c188a2)))))))) (q (q (q (q (q (q (q (w 0x1a4c693827c819b 0x3d0c1998331038b 0x5a450f80c1019a 0x1464093855d209a) (w 0x324c33281b08183 0x49e2dc82e11f7a 0x6c62b28ca10acd 0x49c0d8860d04f1)) (q (w 0x3da4068872f0ec2 0x1f7471087ce81a3 0x66c06080c701be 0x3462dc80d08183) (w 0x1bac1b48b951875 0x37c06d80cb0262 0x3da4397874d01a2 0x3043e840d18b72))) (q (q (w 0x29605280750022 0x202a047c08f1099 0x1f7a060c02d003a 0x1d3c1cb40a5814a) (w 0x328c45980e507be 0x3cc42c7865f1f06 0x372406580df0b72 0x342065cca3073a)) (q (w 0x32c32f89b3051e 0x29428c87df0152 0x4602980750022 0xc1411785eb0361) (w 0x21e2029c60d03f6 0x1d623c8f0100a2 0xe2c014810f0fbd 0x3c7471a8a4e814b)))) (q (q (q (w 0x42054cf3d1aa2 0x14bc61d40a5814a 0x2945a680128197 0x1e5a052c0290022) (w 0x7cc40140d1a09a 0x49e07f881681cb 0x49c2b880ff1029 0x3fe13c86091542)) (q (w 0x15c43ea858f1f85 0x49e06b80a50fae 0x32a04ec09d0fed 0x334405140cb825e) (w 0x22bc7e1860d0b1e 0xa41b2800701ae 0x1f6409380a50022 0x242471a88ea8023))) (q (q (w 0x3d8c23e8f1d1516 0x28e79e836506d6 0xb43e140a581ae 0x443d5412784de) (w 0x3e8433281c08023 0x2e5c1e680f70136 0x275c0ac830681ef 0x39fc07b8f7f056a)) (q (w 0x9644ba82e11eee 0x18341e681b081ef 0x2aa097c5b90c12 0x42055c1750832) (w 0xf0c3ee415999ba 0x3445a3809c82eb 0x7c014409d89be 0x202a0cdc7d101a3))))) (q (q (q (q (w 0x211a0e0c7fd000a 0x21320e6c86d000a 0x1e9a0ecc879000a 0x7761298043209a) (w 0x20420f2c01f0fa1 0x2aa0f9c81f000a 0x1442d40ab80c6 0x5ac1ce41f99086)) (q (w 0x16620fdc7d301ae 0x33406f80c30966 0x57c1c5801d013a 0x774404409d8022) (w 0x440ba809d0187 0x372c04ec7cb03f6 0x41c449f41758fa6 0x13ec24d8f6d0b1a))) (q (q (w 0x23ac43e87610b8a 0x146432f8a4f0e5e 0x3e5430688ae83bb 0x1b4c0ee85c711d6) (w 0x287c1298f1d1e7a 0x564008817501ae 0xf440cd87cb013a 0x1bac1b48c3a813b)) (q (w 0x3e1c1138d5f0e9a 0xc1c18585e105ba 0x25a40b5813c82eb 0xd940d9898d0c16) (w 0x7ee3f0885883bb 0x33402880c31039 0x28c0ee80c383f6 0x77601481b3000e)))) (q (q (q (w 0x3cfc55a85c50a65 0x3d8c71884f30d32 0x294061802883f7 0x6cc00381dd03f6) (w 0x180440440c38052 0x7fe1cf87dc83bb 0x80e01480070146 0x2f1c30780cb1585)) (q (w 0x2fac18581e704ee 0x29406d8e3102ea 0xa41b2800703f6 0xe5c27c8764814b) (w 0x4b40988ab5072a 0x80c0fd80a502e6 0xd942f38f630186 0x1d3402e8c3a814b))) (q (q (w 0x17638887170dbe 0x15a4561803b06a1 0x9ec306860f1c76 0xe5201dc365032a) (w 0x1861b28061114a 0xec061cf111f85 0x275c2d2806100ba 0x38c400383651e7a)) (q (w 0x1c2f381ff0052 0x172a01dc0a50052 0x295471a844b1796 0x3b7c2b089fb156a) (w 0x17671883650216 0x112c1f380b10b95 0x2ad45618a550c16 0x412a030ce3106ca)))))) (q (q (q (q (q (w 0x18408480cb079e 0x29401d80db00ba 0xa400383650bce 0x460ac8011013a) (w 0x2dec61e89af0eb1 0x443d5403ba24a 0xdac19783d68023 0x1767b1836508fa)) (q (w 0x16f471d83e710f5 0x6341db86050c0e 0x261c0868dd103de 0x1861b282591566) (w 0xc14372816d0e6d 0x369c0e98b75060e 0x31dc4eb8987002e 0x405204ec2591566))) (q (q (w 0x25cc05187591f0e 0xd941b5847d1ec6 0x28e70e80a2814b 0x9640308b4103dd) (w 0xcf4356406186ca 0x2b5c2b485b70c16 0xa5c4eb40b186ca 0x7443140cb930e)) (q (w 0x19945ef40db90a2 0x17cc11c840d1212 0x1d0439a85a30be2 0x45422641098e4e) (w 0x1cbc61e9146821b 0x5ac03e8f3d0e62 0x44874411581ae 0x1094791412d8fae)))) (q (q (q (w 0x389c0c880e70c1a 0x1b92000c0030002 0x1646848161016e 0x17dc11c8a1302ce) (w 0x35c1dd83bf076a 0x24247a384fb13c2 0x1c9c39a87310eea 0x39e06b8f3d0e56)) (q (w 0x342401ac0350279 0x151c13d413181ae 0x22e045816282b3 0x28412e81590bed) (w 0x1640b086e5013e 0x129c0458a1302ce 0x199435084a3093a 0x1cac00080e7074a))) (q (q (w 0x3cf439786ed0dfa 0x35c79e8a4f01ae 0xd601a81368003 0x582045c08f1085) (w 0x119c37284d5016e 0x152c02c809f1a12 0x8e42f88a1302ce 0x3e841ee90f504f6)) (q (w 0x1a7c35186090c0e 0x1cd452783a70746 0x1cc4393872b0ed6 0x20d2000c0011e7a) (w 0x3e2c61f4059819a 0x26c17381ad1c4e 0x1074075409b84b2 0x1be47138066813f))))) (q (q (q (q (w 0xa2c81783a90c12 0x1be438588ac8143 0x28410385f516d2 0x342c5bd813d0262) (w 0x104c04d809f02d6 0x30442d409b8b82 0x27e0ec808b000a 0x28643280051089)) (q (w 0x1f62001c0030219 0x343e940b799ba 0x212400288728183 0x26c84d84a081cf) (w 0x4e408a8e4b0412 0x35c0b590c116f6 0x448208011025a 0xa4465802903ca))) (q (q (w 0x208c10d88208137 0x436009815081d7 0x304406847b1049 0x30444480588183) (w 0x2dcc12e8278822b 0x4f444780351a12 0xed44bf403581be 0x37c2dc81390212)) (q (w 0x31f41da877e8213 0x392c25086050cca 0x4e40848209079a 0x814250410981be) (w 0x42454080010a96 0x16e409c812f13e2 0xd47a181672082 0x37c79e811508f2)))) (q (q (q (w 0x332000c0c100b2 0x382c045800700a2 0x60148001006b 0x402cc09f03e5) (w 0x6014803508f2 0x1a6c02f807f0265 0x3e1c04c81b10dda 0x183412e812f0412)) (q (w 0x3cf418583070c12 0x5a450f8ea704f2 0x181454a405f81ae 0xb847de89c70d46) (w 0x423c805e80ff 0x17e008812d0136 0x26c02f84450051 0x27e0ad882280bf))) (q (q (w 0x20c442d800d1081 0x4074200400d800a 0x1ddc63488e90c42 0x1adc0fe8dc30a62) (w 0x213c47f88f3017a 0x27c028863b084e 0xa4006810d1c16 0xa410d81e4801b)) (q (w 0x15740008303001a 0x4b4008809b00be 0x3cf44a840018fba 0x208c0028830801b) (w 0x26e009884080bf 0x205ec4c70b55 0x198433e40c19436 0x43625d87ce8213))))))) (q (q (q (q (q (q (w 0x65208ac4b10fa1 0x9ec389870b0006 0xdbc30687510eae 0x3470c893d1f2a) (w 0x354406189d70152 0xa40f28f310b1e 0x4409680d72082 0x43c01440038002)) (q (w 0x3ec3fc400d9772 0x4b6414880d1062 0x39442e80fb10c9 0x1f2c7e1858f0b02) (w 0x2c5c003809b025a 0x410401489d7001a 0x4060800301ae 0x1134092400d8022))) (q (q (w 0x158475b8caf05ca 0x197c12c8edf0216 0x1834226894a81cb 0x1cc40548f950902) (w 0xea480587150e0e 0x3e0c148858f0eba 0x16e465189b31e62 0xdac32f8d510fde)) (q (w 0x166c5e940a981ca 0x2a482040e59396 0x121c72b84848153 0x183c25f84d31192) (w 0x3ee4578b0704ae 0x26aa092c8310ff2 0x4942c0886501f6 0x287c2f38fc30b1e)))) (q (q (q (w 0x3406b90410152 0x30400080110006 0xc0c06b80fe8007 0x30c0298278801b) (w 0x125c06b8fc31e7a 0xc8208a1f001a 0x1f32006c0110002 0x340088053822a)) (q (w 0x2a606087d301be 0x9f42a581eb0389 0x3f8c0618fc316be 0x2a4008800d00a6) (w 0x3043e980010006 0x1f7a000c00d0336 0x43d540038026 0x34640638fc28003))) (q (q (w 0x86c131400d8b1e 0x4ac07082788023 0xb8473f82590002 0x2a62ba87d880a7) (w 0x30670c83df0721 0x17fc662802b0545 0x6fc08f8d111916 0x1f240008029000a)) (q (w 0x1f5c05b85e70606 0x3dc3e6402b8fa2 0x1f5c7c985790056 0x9c3ee402b816e) (w 0x40158f930f96 0x1f4406880b70fa2 0xe040cc800e804f 0x34341238dc503aa))))) (q (q (q (q (w 0x34440e1862d0bca 0x47c02485ff1e42 0x40148005037e 0x15c401387d28057) (w 0x155c3e540278fae 0x2de3e480498002 0x1443ea8ba10fb9 0x1f3c0548029004e)) (q (w 0x30e0148027000e 0x1f743ea8b210f99 0x343ee40d18f26 0x26c02880a90faa) (w 0x9c01480070186 0x21cc53d80748187 0xa4003809b10ca 0xa4087880480eb))) (q (q (w 0x37e34b800081af 0x30e3eb85710185 0x52a070c1b50f91 0x43c43e4811f1596) (w 0x43e8845119ea 0x20451b8c4281ef 0x1f6406884171316 0x43ee87cd0faa)) (q (w 0x30c3e48575037e 0xa407b80510aba 0x30a068c5790ae2 0x3ee3ee80f79302) (w 0x3fe014855d00a2 0x43e01481e501a2 0x3442ae86630185 0x2d340cd40d1821e)))) (q (q (q (w 0x3443e5410f8052 0x157407b819a822b 0x7843ef410f821e 0x408781150f92) (w 0xac427412588f2 0x7040f980650aea 0x4014810f024a 0x26043ee402b81a2)) (q (w 0x15d41cc80d680cb 0x1574061802b09e6 0x30a068c57901fe 0xac32f855d12d6) (w 0x34606887d08057 0x11c42598a3d0a4d 0x35e3e687dd0c76 0x114400490f1009a))) (q (q (w 0x1574061857501a2 0x15e400081150056 0x3462bc80248057 0x1043e8855d01ed) (w 0x157406180d10056 0x3c02020c0290056 0x346014802b0026 0xa402083990ec5)) (q (w 0x157406180d109e6 0x92068c7d10056 0xac02080d101c2 0x4014855d0186) (w 0xc2c0f380ca8057 0x6a47678715130e 0x10620b851f081e 0xeec083853f0269)))))) (q (q (q (q (q (w 0x1045f4839112c6 0x2acc000812b09e2 0x1061b2825918ee 0x172420b840f19ad) (w 0x3cfc2f6844b17d2 0x20bc63b804110f6 0x4ac4c0806f103a 0x96422e802b0002)) (q (w 0x4052020c02900a2 0x2746d38b2b03a6 0x96463b80611566 0x1f344c389d7002e) (w 0x1443ee80c30f96 0x192020c0410052 0x209a04ec02900a2 0x63c25988310372))) (q (q (w 0x5c7738dd100c2 0x34344c382af0166 0xc8c732824705ae 0x275c16c80c71bfe) (w 0xa40288259113e 0x40bf80df0202 0x227c16c80b88167 0x25c0598879105e)) (q (w 0x1f4c0bf80df0202 0x144020809d0186 0x1f44014828d0002 0x4245d280888083) (w 0x40b2911d028e 0x1e62044c9d7019e 0x224185830703ce 0x275c4c38017019e)))) (q (q (q (w 0x3ec3e582590792 0x1f74020802900a2 0x1d200bc02900a2 0x1f4c0bf85870376) (w 0x5c00080410b02 0x1f44014805100ca 0x2abc4a480de802f 0x34740ea40418002)) (q (w 0x9dc063818b116e 0x16c1ca406584f2 0x1dcc06783291d86 0xac3eb405b84f2) (w 0x2260d187ca80eb 0x194151860f2041 0xc2c183822b05b2 0x6ac3e4804102ca))) (q (q (w 0x16a032c36515ee 0x1f543c981db0562 0x59480683071d1e 0x1943e481c70082) (w 0x1f4c3e6800106ca 0x5c3e580750112 0x1965a6802880b7 0xa4028805b0fb9)) (q (w 0x22600b87c880b7 0x161c3ec800d16c5 0x68c3e981c70b02 0x4044805b0f96) (w 0x399c3d1400d80ca 0x2c4521405b9052 0xbd46c58a2f0356 0x2e43e640658d82))))) (q (q (q (q (w 0x384402d80650202 0x401582f50d82 0x155c3e987df04a6 0x16e000800d0112) (w 0x182c2db8d8716d9 0x2ad45618a5509d6 0xbd408087cd06ca 0xd4c0d2406580ea)) (q (w 0x266430f861b0b16 0x343400780651242 0x29841c182f521e2 0x401580290cb2) (w 0x542ca8e6c80cb 0x34c20b848313b6 0x21b4418887306ca 0x1174015805b00ca))) (q (q (w 0x3404485570fa6 0xa402887dd0002 0x149c1c48f9a802b 0xd2476d84b318b6) (w 0xac5308383001e 0x5942ab87d3010e 0x1ea202dc0010082 0x14402d8e6b148e)) (q (w 0x155c3e9804102f6 0x3400b80150f92 0x1443ee80290002 0x372c006c7d10052) (w 0x5e030805c802b 0x3e9c02dc7f7101a 0x28c5f5405d8186 0x1743fc8f31014a)))) (q (q (q (w 0x3400a80c300b6 0x5601480510fba 0x359c38e8f630e79 0x23841b285c508fa) (w 0x13cc4c088030ff2 0x5c3e6405b8056 0x16c06187d3016e 0x1f7400a8303001a)) (q (w 0x3200ac02900a2 0x1f7400a85811fa6 0x1f3200ac02900a2 0x8cc052401799c6) (w 0x12418587cd0f26 0x40208165038e 0x3403a80170fa6 0x13cc6264017802a))) (q (q (w 0x1f4a02dc04102ca 0x54006805b0092 0x12fc74390968093 0x8b411982dd0b36) (w 0xc2c1838f3112e6 0x1243c987d50cbe 0x16c06187d3038e 0x5c2c0804102ca)) (q (w 0x1f740008015001a 0x363e8802900a2 0x3c0a00ac16f0075 0x3c4a006c029001a) (w 0x343e840179c5e 0xee014801f001b 0x11e401d80530f95 0x80201dc7c9001a))))))))) (q (q (q (q (q (q (q (q (w 0xeb400680010c76 0x20463740418fba 0x100c20c8b8b0f26 0x94c3658527018a) (w 0x292c02680d70966 0x1f743e6863b08e2 0x94228800921e2 0xec00680050082)) (q (w 0x7c6e580290002 0x23ea004c029001a 0x2164438817f02be 0x31c6f7401f8606) (w 0x445f800d13ae 0x263e4803b0012 0xac41c85111075 0x2432a8187023e))) (q (q (w 0x1b8201dc001001a 0x27f42758c850886 0x3c340b285870076 0x47c043814b018e) (w 0xee000800d0012 0x31c01d8a211181 0x21c786814b02ca 0x4004811f0caa)) (q (w 0x15640e5403b801a 0xbfc1ac8189047e 0x186c1358cad08da 0x3a546958a871d26) (w 0x22f41388d9b19ca 0x1464012845101be 0x195401480050056 0x340008009023e)))) (q (q (q (w 0xac28b8d0c8083 0x4004811f0caa 0x31c5104049801a 0x1954786814b02ca) (w 0x340008009023e 0xec02087d2809b 0x12402688c080a7 0x4004811f00a6)) (q (w 0xee01d8041001a 0x41368d0d0099 0x322c3d440418012 0xc1c6b6816d03f2) (w 0x7cc02082a705b2 0xa400284790076 0x4004811f0caa 0x13144df403b801a))) (q (q (w 0x161c3ec87cf0f26 0x19540c386fb1422 0x340048001023e 0x11c01240418076) (w 0x401480258082 0xec004800d0056 0x724769801e8083 0x24418a830d0c6e)) (q (w 0xc0c146812b1e1a 0xac42a858709ee 0xec004800d0002 0x144442a8587059e) (w 0xac23c8041004e 0x340008009023e 0x3c340438048803f 0x24006800102fe))))) (q (q (q (q (w 0x9442d40278076 0xac0008027003e 0x24014800d000a 0x140c1d840018076) (w 0x10e435f80af17ce 0x240c05d400982fa 0x16044dc819f0882 0x283c00085e908a2)) (q (w 0x3600087dd1aee 0x55c00681df0fb9 0x226c08082c6801b 0x2cea00fc5b905c2) (w 0x1ee41458943091a 0x1f143d882e10f7e 0x9602887b7000a 0x7c69d86510f79))) (q (q (w 0x388426f89130306 0x1f1422887b1004a 0x1efc02887b7000a 0x544bf40258002) (w 0x392c8558f7b0e5e 0x1ef200ac4170b72 0x49c3dc80150ae2 0x15f43df80250606)) (q (w 0x16043d980050f8a 0x343ee80510f6e 0x9e03b8d3c804b 0x343db80250f5e) (w 0x3600087dd00a2 0x1f7402887c703c9 0x3e6401c4025801a 0x330406a80c909ea)))) (q (q (q (w 0x1f4082801516f6 0x117440c841702d6 0x31c082402980a2 0x151401490ff0502) (w 0x1f2a014c001033e 0xa43e9802b805a 0x3475a87dd0afa 0x301c0ea4029804a)) (q (w 0x94463f84eb0202 0x1ea40078cc1026e 0x2ac06380f502d6 0x43fc3a48f2d0502) (w 0xa40f980e700b2 0x14475a857d004a 0x1144006819f0fba 0x2b82006c001000a))) (q (q (w 0x9a012c0011752 0x343e480278002 0x360ab87dd03be 0x52a014c0851025) (w 0x3c03881d5009e 0x99c16a835303e2 0x317c143878d1262 0x19d432089b90502)) (q (w 0xe6000819f001a 0xe201dc0010d8d 0xe63d580010066 0x209479880551d3d) (w 0xb9417385810cbe 0x1060068d511946 0x1604023c5711051 0x1060f286170082)))))) (q (q (q (q (q (w 0x32024c2691a85 0x44402087d31d1a 0x1cc05a40418072 0x3bfc726404d8216) (w 0x429c06a813b0192 0x14e085816b00fa 0x1f4c08880390082 0x97c1b38aa28083)) (q (w 0x35944c18a7f0536 0x197c0d982e11f7a 0x26d400640558216 0x3724814405983ca) (w 0x1cd40b382391686 0x165c39787270046 0x3e0c17382e51e62 0x328c011c9230cbe))) (q (q (w 0x14640068d510b72 0x79481980591d6a 0x154600804680b3 0x12e481940478216) (w 0x342c080470f9a 0x40ca023c51900b2 0x15602c8eb50366 0xbdc354823d1cd1)) (q (w 0xa04627890313c6 0x224409d80c700ae 0x1b0c21d879b02ce 0x40858831101a) (w 0x112c2dd8e5680af 0x2b0c12a8b411b72 0x42c1b28ab50766 0x176361843a80b7)))) (q (q (q (w 0x16c43688170f46 0x15402b85710ba2 0x160402c810b008e 0x19d402085190222) (w 0x40cf8039001a 0x402440418fb6 0x126000805c808f 0x12dc392913f12f9)) (q (w 0x148c7fe8e85017a 0x197c2798e010772 0x7046ee88b880ab 0x1f2202cc0010f5e) (w 0x330402a40418082 0x9c3e8405589e6 0x293406c813c804f 0x1f7a02dc00100d6))) (q (q (w 0x3c402d87cb00d2 0x1f3401387d90fae 0x6f42c08d9f018e 0x3c2be800d0ae2) (w 0x9940d38641008e 0xe40208001033e 0x198c3fd400d8afe 0x449420b8e78804f)) (q (w 0x32fc2dc817116f6 0x1a3440187f9100a 0xe600685450cc6 0x17c43980311c2d) (w 0x20b2018c00d0072 0xc441e886f1456 0x15f400685810ae2 0x73404988728063))))) (q (q (q (q (w 0x132c4b988410382 0x3cdc4344039801a 0xe4403887710de 0xc62be80310ae2) (w 0x3401cc0130fb5 0x1f12018c0310083 0x16e00081f30066 0x20642b88015102d)) (q (w 0xcc06e8581101a 0x34009805b0002 0x563d580310afa 0x16e3e080331035) (w 0x560008031002a 0x9e006821b004d 0x3401388f10ec5 0x340098ef908f2))) (q (q (w 0x1e1a013c7db002a 0x4006803308f2 0x16c01380150f56 0x1f3a00ac001004e) (w 0x1f245ad8027801a 0xa0a00ac57f002a 0x414340318002 0x176000828480b7)) (q (w 0x3a202fc0010501 0x407640618002 0x1a600080ee80cb 0x64a038c00101e9) (w 0x44d240738002 0x1f6000863c80eb 0x1902040c0010c85 0x413240858002)))) (q (q (q (w 0x24600082668113 0x43fa049c0010591 0x44e640978002 0x28e0008b1a813b) (w 0x1f9a052c0011579 0x40fa40ab8002 0x2c60008984815f 0x225a059c00115c1)) (q (w 0x439440b58002 0x2e60008bce816f 0x2d3a05dc0011189 0x448c40bd8002) (w 0x3160008d548187 0x3162065c0010de1 0x46bb40cf8002 0x34e00088aa81a3))) (q (q (w 0x376206bc0011e59 0x421140d98002 0x37e000887e81bb 0x409a070c00115a1) (w 0x427e40e78002 0x3b6000858281d3 0x2442077c00111bd 0x455d40f18002)) (q (w 0x3de00089ee81eb 0x244a07dc0011911 0x445340ff8002 0x4260008960820f) (w 0x82087c001161d 0x416640218002 0x49600088a8822b 0x37b2093c0011cb9))))))) (q (q (q (q (q (q (w 0x44dc412d8002 0x4c600082ac825f 0xca099c001033d 0x410b40338002) (w 0x4e600081f6826b 0x672094c0010251 0x403541478002 0x546000827480d7)) (q (w 0x65a0abc0010571 0x40d041598002 0x57e000878c82b7 0x266a0b0c00103a1) (w 0x46cf41638002 0x5ce000891682df 0x45a0bac0011419 0x407c41178002))) (q (q (w 0x5ee000897081f3 0xbba0bec0011e3d 0x403b417f8002 0x60e00086d480ef) (w 0x5720c3c00114a5 0x4046415d8002 0x600080e2811b 0x21a2071c0150fa5)) (q (w 0x1274350418d8aea 0xac3ee418f8cca 0x64600684ae8057 0x18c64190491211) (w 0x11241998c7a8327 0x31b42348c2b0c1e 0x7c41c419589a2 0x15c40cbc00d0222)))) (q (q (q (w 0x336071800d019a 0x118a0ccc01f1019 0xcac3be85f11fda 0x6bc48486e90822) (w 0x1374303866506c2 0xb847bb88931926 0xac0cdc5b92156 0x38c01685450332)) (q (w 0x33408887dd0b02 0x38e2b887d7019b 0x1f2c32f8a83032d 0x2fc4b941978066) (w 0x15c4071800d032e 0x6bc0cd807e817f 0x3cdc26e8f770f9e 0x16e4006854505c2))) (q (q (w 0x8c410407f8222 0x35442dc88e1002a 0x65200ac111001a 0x1f34397892314ce) (w 0x16e48558f310b2e 0x33400a8d5105ce 0x1604088847900fe 0x6442b887d7017e)) (q (w 0x20f200ac57f0fb6 0x3400140238136 0x213a006c7db002a 0x3200ac84b0026) (w 0x46a006c7c90afe 0x31c04481370202 0x1fe006806b02de 0x21406c815f001d))))) (q (q (q (q (w 0x1dc3d5800d0266 0x60c3e54085801a 0x340b186550137 0x1b405980b0817f) (w 0x195403f808480db 0x1f6c01384ab001a 0x21605f807f8afe 0x12ac42587e510ed)) (q (w 0x9e01380850082 0x1fc01386490135 0xe4a006c00d02c6 0x1a1c0c485d7085a) (w 0x53c05880930d0a 0x161c618802102ea 0x283c09784510102 0x342010c00d01a2))) (q (q (w 0x1eac01087dd1bba 0x863e787d10fb2 0x1f2c013ccff0f91 0x3e1a010c7d30042) (w 0x26418482e314d6 0x2fd45f98bf102f2 0x2f52020c65f1712 0x41489280d5028a)) (q (w 0x3a03fc1050192 0x21604080f1017a 0x25cc3e684b3024d 0x1ac3ea81350082) (w 0x16a020c7cf001a 0x24e0408071028e 0x2ea4007806501ed 0x82032c0770126)))) (q (q (q (w 0x192020c7d10082 0x19632a80810112 0x8402088351086 0x203c03288108083) (w 0x1f32010c0210082 0x47408c800f019e 0x1c3c4d6812f14be 0x843d580d10966)) (q (w 0x1f4c3e887cf004e 0x1f443e780650f96 0x9e33187c88043 0x181c442903b1f79) (w 0x133c0c790151e9a 0x1c04388404185c2 0x11240f6817d0226 0x11a44ca88d30c1e))) (q (q (w 0x40f204dc33108c6 0x1f4a059cf611782 0x52a013c7cb004e 0x1dc08f8087024a) (w 0xafc0ac81e2817f 0x3c03080c500be 0x153c04a406182ea 0x2fc03080b10fba)) (q (w 0x1dc3d5800102b6 0x3432a845d0d2a 0x1ac6248134812b 0x27fc7a98420817f) (w 0x130c3c2851502f2 0x2fc27a81350faa 0x254006806b16fa 0x863e980270042)))))) (q (q (q (q (q (w 0x1f2a013cf530fb9 0x2b6403040218042 0x8601087d0812b 0x30c34886cb0b61) (w 0x283a05fc00d012e 0x56405f846b1ade 0x124416080d301ae 0x239c5f7808119ca)) (q (w 0x30e067809701e2 0x144c0f183fb0281 0x2fc335866d1a96 0x91c0ac81d4817f) (w 0x8f40c2831e818b 0xb0c23581e3007e 0x30e43918d4b01a6 0x31447384510066))) (q (q (w 0x33c00780c3009e 0x3c426d815517de 0x8a40f1403f812e 0x4e402f8091039e) (w 0xfbc1fd83a11b5e 0x20405f8a0f007e 0x13c062804b11ce 0x2fbc067800f0186)) (q (w 0xfe006809701e2 0x3fc007814700bd 0x60c042404b81e2 0x13e044865500ee) (w 0x4dc0638b4b0271 0x40416c87c902d6 0x1a545c880c3007e 0x5ac03f403f809e)))) (q (q (q (w 0x1f7401f87c90f9a 0xfe010803b009e 0x3e405e8a5d1fb1 0xcc04486550172) (w 0xfc3e7405f812e 0x40a01fc7d31b96 0x1fe010803f0066 0x343ea89ff0fb9)) (q (w 0x21622e854f2082 0x21400680270fa9 0x1f402f87c8804f 0xfc03f845d004e) (w 0x2652010c7d30042 0x1f42013c3370b22 0x343ea40218042 0x209c4ee885e807f))) (q (q (w 0x25202fc00d106e 0x18203fc00102b6 0x1dc000815b0162 0x21608f80dc80c3) (w 0x5a048c2110041 0x13cc23c8f7105c2 0x372c3ee80910042 0x5c028818c802f)) (q (w 0x15d441c40918042 0x86c3ee80170122 0x3b8c43740178042 0x5e01087dd002e) (w 0x5c01088f10f95 0x3cc2c3809e802f 0x11e40ee8ee30436 0x16c0a389648123))))) (q (q (q (q (w 0x6fc32981250552 0x224048806f0252 0x1f423c801103ba 0x5c01087db0fba) (w 0x2462798eb08023 0x20340c3896502ad 0x25623c8ce30f0e 0x1fdc04a8399102d)) (q (w 0x24627980910f62 0x13cc0db8aa70545 0xa8c0658b38812b 0x2540f180df0576) (w 0x61c0b980ab12ca 0x2560448081025e 0x1f0404a870d1079 0x24440d880700d6))) (q (q (w 0x4600b80210022 0x1f3c02881351039 0x1f6c23c81dd0436 0x1082048c021002e) (w 0x149402a8179096e 0x5dc1dc8bf11352 0x1f2c32f802109e6 0x3eb40488011002e)) (q (w 0x206c028881c8023 0x1560ee8806802f 0x24601082110fb9 0x122441e40959b96) (w 0x25e04a80210436 0x20e204fc00d0601 0x13cc04f8f530732 0x11e43b1904119c6)))) (q (q (q (w 0x25c01d804d0fb6 0x1360088021012a 0x11e44338ac11361 0x32542bb85850716) (w 0x84008804d0076 0x28c0ac82f2812b 0x224324818313da 0x161442f880510ce)) (q (w 0x2540068c950aee 0x460108011009a 0x440488019101d 0x1ba00cc0210436) (w 0x21d4026d12f0732 0x13cc897409588f2 0x25c1cc8868812f 0x44279809500a2))) (q (q (w 0x8423c801900aa 0x20f423c804c812b 0x86c00c8055012a 0x4401084f308f2) (w 0x445d0803e8033 0xc0443040198032 0x13cc496404d801a 0x15617080110042)) (q (w 0x1540b88cc11fcd 0x156008802109e6 0x154014c5890051 0x15dc00885e70042) (w 0x4d43fc40558032 0x8204ac7950b12 0x200a014c5770052 0xa404a8577026a)))))))) (q (q (q (q (q (q (w 0x4400c80550bce 0x1e5446840298042 0x19642bb80ed1006 0x25e6608828812b) (w 0x19d436c80550129 0x179c01086950052 0x235200cc0190022 0x162404b40298f2a)) (q (w 0xcc27980292242 0x4401080910aee 0x3aa00ccdcb0032 0x20f481c87950b12) (w 0x8423c821b0912 0x132014c0190022 0x4400c80291742 0x393c42e404d8042))) (q (q (w 0x328c41c4055801a 0x15dc02a84f311da 0x4400c8029009a 0x391a008c7d30042) (w 0x214073810f1d16 0x1b2403e869502b6 0x2a7a00cc6550022 0x8636480a721c2)) (q (w 0xa6424812d0f7d 0x14640a940218042 0x1f7419c82e10022 0x8600882e10042) (w 0x3c643d786550049 0x1b2407387d1025a 0x963ee84df0052 0xa63fe845100b1)))) (q (q (q (w 0xc0c01480650fa1 0x860088021004a 0x1f3c3e680410135 0x4417085190b0e) (w 0x9601f80210fb2 0x18200cc0190f91 0x6600c88050caa 0x31c7848a790f65)) (q (w 0x2f402e818b001e 0x1ed403e843d013a 0x1954008806d0112 0x643df87af00ee) (w 0x1f743e88025007e 0x2ac43e640198042 0x161c01f87cf004b 0x663ec80190042))) (q (q (w 0x6600c8fad0fb5 0x64010c0330f95 0xa63e380198f56 0x344474d81bf1c55) (w 0x2f400784590242 0x22432a807701f2 0x1f22026c00d00fa 0x64a02ac029026a)) (q (w 0x2fd404c84d3097e 0x5a4526897303d6 0xfc32f8bf30ff2 0x16403287ce80b3) (w 0x30484c40598606 0x1fe44e480b31ec2 0x197c5f980110a32 0x242202ec00d1782))))) (q (q (q (q (w 0xcc47b082e30182 0x4428c87cd0166 0x2fd45e0865f17e6 0x161c02c805d00d6) (w 0x640148055007e 0x156008802b0053 0x18c09e80c702f5 0x2a7c0b281810f26)) (q (w 0x1f2c3e786d308a2 0x161c3e6865f0022 0x16602a80190052 0x15402c8025007d) (w 0x1943fb40258b0e 0x13c3e44055901e 0x9401480550f9e 0x604883813c809f))) (q (q (w 0x202408a907302ca 0x18c3a240558256 0x15400e80430f4e 0x4482087cb04a6) (w 0x6402780250052 0x6455890408033 0x1f643e8804f007e 0x1dc32a807e8033)) (q (w 0xcbc04140258066 0xc1c19c816502da 0x4bc32f8a7f11d6 0xb8446587cf0fba) (w 0x1f72014c019000e 0x1f3c02881511bba 0x6400380290f92 0x843d540298f56)))) (q (q (q (w 0xa63ed80290043 0x3a8412785631e29 0x1f24021c89b05c2 0x122400c9031007e) (w 0x1ba027c0190f96 0xa6c78a85630aea 0x77408582e11d06 0x42c021405588f2)) (q (w 0x152021c03f0032 0x184202ac019026a 0x1cac22587ed016e 0xa3c1b589091d0e) (w 0x2fd43eb853f01ca 0xc0c027806b0aea 0x6432f8bf30086 0x1f72021c055007e))) (q (q (w 0x11e428c8035806a 0x24246d98c2c809f 0x16743e4803f0bf2 0x43b432f80e506d6) (w 0x40c466e8019007e 0x339c09d40558032 0x3d8c0b284770752 0x4104070896906ca)) (q (w 0xa3400c80110f96 0x3941b5803f0a7e 0x16600c803f0cbe 0x1f5c369865302fd) (w 0x15400880590f96 0x13c3e780810086 0x6400880070086 0x662c287db0052)))))) (q (q (q (q (w 0x13c00b814d0fb9 0x6600c87d88053 0x118c2df88b31109 0x10421a8027184e) (w 0x1f5c2bc87cd0662 0x4b417087cf003e 0x1f543e887c90f56 0x1f7400c80110a32)) (q (w 0x2c24183401f801a 0x9e008887d12e6 0x179c33a86d705c2 0x7c34a83030032) (w 0x179c4d58f308083 0x7e006801f0032 0x7a021cba10f75 0x2504547401f8082))) (q (q (w 0x43c0078dcf0582 0x45c08480b100d2 0x195408f815b010a 0x1f4403e80110d2a) (w 0x132020c01f0606 0x1043db865500da 0xb640134041803e 0x1f4402186550002)) (q (w 0x7c02086d70fba 0xc0c00c85e70d2a 0x35443eb4001801a 0x42a43ee80790032) (w 0x4400087d10aee 0x9e34a8024803f 0x6ac15282d91aa1 0x1eec3de85b91502)))) (q (w 0x22447187dd004e 0x15dc3e88647003e 0x3400c80110002 0x4d4000c7c90f8e) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100064081657921),(1,14228111481),(2,17114521721),(3,8120885333),(4,9408924968811421180049),(5,5172631011987444854845690914996372),(6,229),(8,1835135),(9,17114497145),(10,1117010369560166486),(11,9150544432842005995584),(12,1040496),(14,139103321989303),(15,69827310567489),(16,524312),(17,136353669955668),(18,139652406632601),(20,9150598487582406533184),(21,123703380148279),(22,139103321989175),(23,34154847921512250276519942),(24,134153036513444),(25,1581209),(26,963838498099167296),(27,47832446869511),(28,17114792148),(29,1581080),(30,17113751638),(31,100),(35,134154714120339),(36,140202833617041),(37,14295728262),(40,139102516093015),(41,508960090045734937),(43,41875245904611257944042979615285108761),(45,134152365310100),(47,594275299304682741717172494361),(50,118211795746999),(53,12281454625),(56,14295408773),(57,160531650748420),(58,2040053),(64,2007253),(68,1499315),(69,963838496421363776),(70,118211795853465),(71,1013427572224737344),(73,14295646341),(78,134153036554404),(80,1026889992394014806),(82,12617588869),(84,1892464),(85,134152365383828),(86,311994743623349224523654709292),(87,9298257997024627933332),(90,140204578439316),(93,140204712886465),(98,106114483273864),(104,120960709206169),(109,8412584592953274302560),(116,140204713124023),(119,75264044945690460454854788),(122,140200686051463),(123,9076897068139576213652),(124,16980041901),(125,1315106623106613252),(126,136904298913916),(127,14295408774),(131,1107991623487553702),(132,118209782268054),(134,64077680544471423838961708),(145,136903627079776),(151,14295441557),(152,4612194980716792365100),(154,12281937985),(159,309513120667443387375297273860),(161,4612194980717128228937),(164,7047507517102942773384),(172,1417381),(174,125351036977176),(176,16375816329),(186,12617719941),(193,135252883775671),(209,8389402689),(221,9408852904619508506784),(224,819724409534857270),(235,140204444393568),(242,8456708182),(244,55531914272813),(269,8322211925),(270,139654687866992),(274,15101247612),(319,9298113844997677424737),(354,76171182099814290253684820),(426,17593863946245),(438,463918594066161671),(579,47834259382294),(598,1148544363515273416),(602,2555823798538430366061444473651232),(608,436895898267099168),(679,138552692973661),(722,2555893128923655251886275522117657),(742,38085258954455229361668140),(744,40133852315665),(832,292764215503224854),(833,77380660758732454326886425),(881,216055242866692),(908,3350821),(909,3186983),(961,27203930345656096844718084),(1017,139654687866952),(1096,391843406298685460),(1112,59380405968901),(1130,2039880),(1159,16577388670),(1180,140200551833772),(1191,140204444647617),(1196,34155475169369098644021280),(1202,100615582834820),(1207,2535568621801959056138523656634372),(1238,508960090381426720),(1241,68727664943149),(1248,8855464086055177527368),(1268,4169401060404647960601),(1273,508960089911664672),(1277,391858252256043033),(1279,572025879736918108),(1282,81915763957782),(1298,75566940623001156706558099),(1304,959350841658974309),(1318,4362469401),(1324,631425893781194101271981383892),(1329,508946894765105169),(1334,117657945956485),(1338,959335447690780693),(1352,572019281996062758),(1364,563012082606833700),(1370,463922444504735766),(1377,463918595878494230),(1396,117659959222405),(1400,508966136420106257),(1403,463926292795432998),(1430,9371972920119111884869),(1446,117106310848599),(1449,563009333827960868),(1451,563005484463366169),(1463,463926291318824992),(1475,15053106176229332672544),(1481,222652782518278),(1488,69827377897573),(1492,118209782145156),(1498,25390246441303524520402950),(1502,2292164853695851285129792976248857),(1507,59380540940324),(1508,436896997912944662),(1513,59380540940356),(1517,55531578957860),(1530,69823350923296),(1533,68726255132717),(1541,35735805804564),(1557,68727060791341),(1592,563005485335814217),(1598,56631426162767),(1618,140204444647649),(1625,563012082607030340),(1626,68727060865092),(1640,508963389319012425),(1660,563003285842878496),(1676,959348092879904869),(1684,9187478466036428349572),(1707,4362469393),(1732,17114833145),(1749,1040435979809603750),(1755,563012082741321796),(1784,1080987616432824385),(1816,463918595274121235),(1821,495452590436966473),(1823,391843405828882440),(1835,4649011904371877331020),(1839,1324114371378864147),(1864,3763342978061292322820),(1870,2656412220204165152772),(1891,572024230469533775),(1948,122602056712224),(1949,35738087776288),(1961,563005485268770889),(1962,14362312789),(1974,68726725271643),(1977,8389492795),(1984,508963389318815791),(2006,2039920),(2015,563012082606973001),(2018,572019282331312175),(2021,6752310062980900307046),(2045,2140029502324100734982),(2065,106113677393944),(2074,1157565304919687264),(2076,116556286443604),(2080,917576),(2113,1148518521837396100),(2158,34155881069802362142638084),(2204,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721609 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x27fc7638fc50219 0x2fd44d9803f0b1e 0x1ac00c830300ca 0x1f4400f865f0002) (w 0x36c01688008003 0x3428c8863102a 0x44000802a803f 0x29406240278f92)) (q (w 0x2ea43e58183020e 0x62015c6550212 0x74435402d9522 0x6ac0df802d0f96) (w 0x23c00f80270056 0x62000c0010022 0x401f80199742 0x11e411280108003))) (q (q (w 0x60c02540018002 0xfc00c80008023 0x1edc00287c48003 0x7600081e48033) (w 0x7200cc0010031 0x1f6c0008003169a 0x27a426084b48007 0x3344000841702ee)) (q (w 0x1f6a013c53f003f 0x12b4273402b803a 0x53a016c08d01a2 0x4bc04385871be2) (w 0xf9c55a40418f56 0xc1c0f48293015a 0x1e4c0b68d571e76 0x1f7c51887d90012)))) (q (q (q (w 0xd9429f8e3b15ee 0x1043e687ab0002 0x8c00181a30fa6 0x401f802b000e) (w 0x7a47fd40038f92 0x29346058b6f1e76 0x42c1b6853f02d2 0xac01f80030f92)) (q (w 0x420c42740038fb6 0x19409780930156 0x2600080890102 0x2400980250029) (w 0x2600083030032 0x3fc00780b51449 0x259448780f6802b 0x20404987ab025e))) (q (q (w 0x8a012c0010112 0xc0c0048025000e 0xa004c0010006 0x43ef4025826a) (w 0x193c04080148057 0x40450280ae802b 0x540de82a9054a 0x9433a802b0c9e)) (q (w 0x150c18180810126 0xc03580890aba 0x792001c00d0012 0x40018023000e) (w 0x5640a4809c8007 0xaa415280451272 0x2040498015037a 0x1f6a003c64f0112))))) (q (q (q (q (w 0x346405440038006 0x1f7409787d50fae 0x1eac006801300a2 0x26015801d0006) (w 0x217a00acf6d1cad 0x3ec42e802f0aea 0x27ec2438371071a 0x1d4414c860d0c1e)) (q (w 0x2e4c3718e910e2e 0x1a041aa80c9006e 0x42c0b48c0b0276 0x34004801d0006) (w 0x4a004c7db0f92 0x42a1886d000e 0x11407f4025801a 0x564018805b0292))) (q (q (w 0xac00989390102 0x940df8fcb1b56 0x2404480030606 0x5240ba40138002) (w 0x20b2012c96500f6 0xbe81c857916ae 0x3e443a886100ca 0x24e40ac80250f82)) (q (w 0x6fc7e58dab10ee 0x34000808910d2 0x3c02281488083 0x22404080470062) (w 0x104536802f001f 0x3e443a80250f82 0x3f2c6d5893902b2 0x218443b8869037e)))) (q (q (q (w 0xc00480890026 0xe00680010606 0x1f42004c12f0295 0x1d46528577005a) (w 0x1f32009cd890b12 0x2ba407784431586 0x1f5c00684790202 0xac2bb85890026)) (q (w 0x263e780090006 0x1f6401f81430fa5 0x16146c487dd0f9a 0xac2c48075194a) (w 0xa004c0090006 0x584004401391aa 0x263d5800300ea 0x1f72005c00d0015))) (q (q (w 0x96001802b1b12 0x2c0388f391a51 0x105c0bb838b0256 0x2401585850fb2) (w 0x2e3e880130006 0x14fc638817712b1 0x4c0858cf91792 0x1f5c0048177004a)) (q (w 0x16143ec8577007e 0x75c3e4800b0006 0x2e3e780030056 0x14fc2c2801f10e5) (w 0x242bb886d10ca 0x4c001800b0436 0xa00fc00d0002 0x9c43140259f5a)))))) (q (q (q (q (q (w 0x9e006821b10d6 0x105c0138f3914b1 0x146422e8577004a 0x2c7aa800902ee) (w 0xc00f85850026 0x11747a9805e803f 0x7c2c280130716 0x2600580090006)) (q (w 0x2c00181231ea9 0x1624001401f8012 0xb6000821c804f 0xb42c28ca510a9) (w 0x3efc01f402d80ea 0x24016801f005f 0x2600980030016 0x2e00087f30005))) (q (q (w 0x1c41f827f106d 0x150c181800b01d2 0x9400180090aee 0x270433f401f801a) (w 0x3a42a78027105e 0x179c00f845d0016 0x340048003004a 0x1c162883e8017)) (q (w 0xc0c01580e90b0a 0x2400185770a86 0x874001401f801a 0x2403589f30002) (w 0x92016c01f0016 0xb4074854f135a 0x1ac005801f08ba 0x1f3a005c0030012)))) (q (q (q (w 0x150c181802b000e 0x3400480030aee 0xb62c28002803f 0x7c00180fd1ea9) (w 0x2cb401688731b6e 0x21b4432885b004e 0x7c00580030aee 0x92005c00d0002)) (q (w 0x3a43ee8013005e 0xc004801f0016 0x1ca004c7cb0007 0x30ac5a987190036) (w 0x5ac2658b871966 0x1f7401d803f0b1e 0x8c004801d00a2 0x2e3ed80012082))) (q (q (w 0x1f5a009c0030041 0x1b042ba801d8d06 0x2401087c90fb2 0xac00180050fa2) (w 0x2ec3ee401f8fb6 0x5ac29384b30996 0x1f2200cc0330032 0x2400c803b00a6)) (q (w 0x2c00f84170056 0x1a0c42e400b8fb6 0x200a00cc00d1002 0x8400c801d0b4a) (w 0xc00287d10aea 0x66000802b206a 0x42c02485d10f49 0x6440288550f7e))))) (q (q (q (q (w 0x410400480330fba 0xac00287d100a2 0x1f6c000800b0046 0x7661581308033) (w 0x6c00e84bf027d 0x44e46db8f81178e 0x205200fc58f0a7e 0x8600680031462)) (q (w 0x3a74379871b1cbd 0x59c01b88b100ce 0x7c53a88911c7e 0x5c2c780210f62) (w 0xc40887f7102a 0xac00280190046 0x1f4a00fc001001a 0xa404540218016))) (q (q (w 0x31f42dd85f0804b 0x7425f84d30f06 0x2f4c5e38f810036 0x211a00dc58f0a7e) (w 0x704411801b0af2 0x3400080050142 0x1ecc81181ba8037 0x29d409b401d8066)) (q (w 0x2ed2013c1bb02ca 0x2d4c5548bdb006e 0x59c0c5813b026e 0x42c013879b00ae) (w 0xfc2c78675003a 0x400180490036 0x7c01080250f92 0x6400580230006)))) (q (q (q (w 0x6e000802b000a 0xd94638833512dd 0x44e47188bd306da 0x2ef200ec58f0a7e) (w 0xcb400a401f880e 0x32d419a90dd003e 0x28c43d8810b003a 0x1fdc40a80170b1e)) (q (w 0x2c01180031022 0x6400d802b000a 0x1e8200ac00d0002 0x214408580490ba2) (w 0x5e006815d1002 0x17443e980490f25 0xd7c2e6401d8216 0x17c45fd823106ca))) (q (q (w 0x1e5c20d8af114c6 0x743ff8f730092 0xf400b858f0026 0x1400d8015006a) (w 0x64005802b0006 0x3a001c7db0002 0x36ac154893902b2 0x224049864f037e)) (q (w 0x1c07a8010800b 0xc32780050a86 0x4006802b0046 0x422e80388003) (w 0x1d44a740018056 0x1580090002 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h15 h20 h28 h30 h44 h58 h59 h64 h79 h92 h108 h116 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4057,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,Z2009,(R u116 Z2903 116)⟩,⟨(R u84 Z184 84),(R Z1335 u92 92),Z2188,Z3192⟩,⟨Z512,(R Z1605 u79 79),Z2409,Z3422⟩,⟨Z823,Z1811,(R u116 (R u84 Z2689 84) 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2034,(R u121 Z2937 121)⟩,⟨Z366,Z1384,(R u37 Z2284 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z554,(R Z1654 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨Z926,(R Z1866 u108 108),(R Z2777 u53 53),Z3910⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4123,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u84 Z1215 84),Z2063,(R u121 Z2981 121)⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2340,Z3299⟩,⟨Z593,(R Z1737 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩,⟨(R u84 Z972 84),(R u37 Z1913 37),Z2815,Z3937⟩⟩,⟨⟨⟨Z156,Z4145,Z156,Z156⟩,(R u57 Z1251 57),Z2135,(R u57 Z3111 57)⟩,⟨(R u14 Z476 14),Z1560,Z2369,Z3318⟩,⟨(R (R u14 Z693 14) u142 142),Z1771,Z2610,Z3668⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R Z2854 u117 117),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2019,(R u57 Z2925 57)⟩,⟨Z189,Z1339,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3205⟩,⟨Z521,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2416,Z3428⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1817 u97 97),(R u116 (R u84 Z2693 84) 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2045,(R u121 Z2941 121)⟩,⟨Z401,(R Z1391 u92 92),(R u101 Z2304 101),Z3259⟩,⟨(R Z564 u79 79),Z1712,Z2465,Z3519⟩,⟨(R Z934 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1220 84),(R u57 Z2074 57),(R u121 Z3029 121)⟩,⟨(R u14 Z460 14),Z1533,(R u14 Z2344 14),Z3304⟩,⟨(R (R Z614 u92 92) u108 108),Z1753,Z2551,Z3632⟩,⟨(R u116 (R u84 Z1019 84) 116),(R u101 Z1935 101),(R Z2829 u53 53),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4151,(R Z167 u20 20),(R Z167 u20 20)⟩,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z488,(R Z1574 u15 15),(R Z2380 u78 78),Z3323⟩,⟨(R u14 Z789 14),Z1775,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3697⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),Z2862,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z298 u69 69) u78 78),Z1355,(R Z2218 u108 108),Z3209⟩,⟨(R Z533 u15 15),Z1640,(R Z2431 u79 79),Z3488⟩,⟨Z903,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765,Z3895⟩⟩,⟨⟨⟨Z87,Z4113,Z87,Z87⟩,Z1192,Z2051,(R u121 Z2945 121)⟩,⟨Z405,(R u21 Z1458 21),Z2325,Z3263⟩,⟨Z576,Z1726,(R Z2482 u108 108),Z3525⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2802 u117 117),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1225 84),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨(R u14 Z466 14),Z1544,(R u14 Z2348 14),Z3309⟩,⟨(R (R Z644 u5 5) u15 15),Z1757,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨(R u116 (R u84 Z1031 84) 116),(R u101 Z1939 101),Z2839,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4163,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1282 u81 81),(R Z2166 u108 108),(R u121 Z3144 121)⟩,⟨Z500,Z1583,Z2387,Z3328⟩,⟨(R u14 Z793 14),(R Z1788 u33 33),(R u116 (R u84 Z2677 84) 116),Z3755⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4075,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),Z2029,(R u121 Z2933 121)⟩,⟨Z336,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2222,Z3227⟩,⟨Z542,Z1647,Z2435,Z3496⟩,⟨(R u84 Z921 84),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2769,Z3903⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4117,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1203 u20 20),Z2057,(R u121 Z2977 121)⟩,⟨(R u1 Z420 1),(R u85 Z1478 85),(R u14 Z2333 14),Z3294⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1730,(R Z2486 u108 108),Z3550⟩,⟨(R u84 Z968 84),(R u37 Z1908 37),Z2811,Z3931⟩⟩,⟨⟨⟨Z146,Z4139,Z146,Z146⟩,(R u57 Z1239 57),(R u121 Z2106 121),Z3052⟩,⟨(R u14 Z472 14),Z1553,Z2358,Z3314⟩,⟨(R u14 Z672 14),(R Z1761 u97 97),(R u116 Z2583 116),Z3661⟩,⟨(R u21 Z1046 21),Z1958,Z2849,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4167,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z507 u78 78),Z1592,Z2399,Z3359⟩,⟨Z797,Z1799,(R u116 (R u84 Z2683 84) 116),Z3773⟩,⟨(R u85 Z1109 85),(R u101 Z1997 101),(R u116 Z2886 116),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,Z2011,Z2909⟩,⟨Z185,(R Z1336 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199⟩,⟨Z515,Z1606,Z2411,Z3424⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1813 u97 97),(R u116 Z2690 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),Z2035,(R u121 Z2938 121)⟩,⟨Z370,(R Z1388 u92 92),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z558,(R Z1655 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨Z927,(R u37 Z1873 37),(R Z2778 u53 53),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1216,Z2064,(R u121 Z2982 121)⟩,⟨(R u65 Z443 65),Z1496,Z2341,Z3300⟩,⟨Z602,Z1749,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3610⟩,⟨Z980,(R u101 Z1932 101),Z2816,Z3938⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,(R Z1256 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u14 Z477 14),Z1562,Z2372,Z3319⟩,⟨(R (R (R u14 Z696 14) u30 30) u142 142),Z1772,Z2613,Z3670⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R Z2855 u117 117),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2020,(R u57 Z2926 57)⟩,⟨(R Z270 u5 5),(R Z1340 u92 92),Z2214,Z3206⟩,⟨Z522,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2420,Z3430⟩,⟨Z883,Z1818,(R u116 Z2694 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2046,(R u121 Z2942 121)⟩,⟨Z402,(R Z1392 u92 92),(R u101 Z2310 101),Z3260⟩,⟨Z565,Z1723,Z2470,Z3521⟩,⟨Z936,(R u101 Z1889 101),Z2796,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1221 84),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨Z462,Z1537,(R u14 Z2345 14),Z3305⟩,⟨(R (R Z615 u92 92) u108 108),Z1754,Z2560,Z3635⟩,⟨(R u116 (R u84 Z1025 84) 116),(R u101 Z1936 101),(R Z2830 u53 53),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,(R u121 Z1274 121),Z2161,(R u121 Z3137 121)⟩,⟨Z489,(R Z1577 u15 15),Z2382,Z3325⟩,⟨(R u14 Z790 14),Z1782,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3749⟩,⟨(R u21 Z1082 21),(R Z1983 u167 167),Z2863,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2025,(R u121 Z2930 121)⟩,⟨(R (R Z324 u5 5) u15 15),Z1358,(R Z2219 u108 108),Z3210⟩,⟨(R Z534 u15 15),Z1641,(R Z2432 u79 79),Z3489⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z1841 u52 52) u164 164),Z2766,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1196,Z2052,(R u121 Z2973 121)⟩,⟨Z406,(R u21 Z1462 21),Z2329,Z3291⟩,⟨(R (R Z586 u28 28) u140 140),Z1727,(R Z2483 u108 108),Z3545⟩,⟨(R (R Z957 u17 17) u20 20),Z1905,(R Z2803 u117 117),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1226 84),(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨Z469,(R Z1547 u78 78),(R u14 Z2349 14),Z3310⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1758,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩,⟨(R u116 (R u84 Z1034 84) 116),(R u101 Z1940 101),Z2840,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4164,Z176,Z176⟩,Z1288,(R Z2167 u108 108),(R u121 Z3150 121)⟩,⟨Z501,Z1584,Z2388,Z3351⟩,⟨Z794,(R Z1791 u33 33),(R u116 Z2679 116),Z3756⟩,⟨(R u85 Z1106 85),(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),Z2030,(R u121 Z2934 121)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3231⟩,⟨Z546,Z1648,Z2437,Z3498⟩,⟨(R u84 Z922 84),Z1845,Z2770,Z3906⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u20 20),Z2060,(R u121 Z2978 121)⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2335,Z3296⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1732,(R Z2487 u108 108),Z3551⟩,⟨(R u84 Z969 84),(R u37 Z1910 37),Z2812,Z3932⟩⟩,⟨⟨⟨Z148,Z4140,Z148,Z148⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R (R Z3101 u92 92) u108 108)⟩,⟨Z473,Z1554,Z2361,Z3315⟩,⟨(R u14 Z678 14),(R Z1763 u97 97),Z2592,Z3663⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),Z2850,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z508 u78 78),Z1597,(R Z2404 u15 15),Z3375⟩,⟨Z820,Z1800,(R u116 Z2685 116),Z3774⟩,⟨(R u85 Z1110 85),(R u101 Z1998 101),(R u116 Z2896 116),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),Z2016,(R u57 Z2923 57)⟩,⟨(R u84 Z186 84),(R Z1337 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3200⟩,⟨Z516,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2413,Z3425⟩,⟨(R (R Z825 u78 78) u79 79),(R Z1814 u97 97),(R u116 (R u84 Z2691 84) 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4105,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1170 85),Z2042,(R u121 Z2939 121)⟩,⟨Z372,(R Z1389 u92 92),(R u37 Z2290 37),Z3247⟩,⟨(R Z559 u79 79),(R Z1657 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z928,(R u37 Z1875 37),Z2790,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1217,(R u57 Z2067 57),(R u121 Z3026 121)⟩,⟨Z455,Z1527,(R u14 Z2342 14),Z3302⟩,⟨(R Z612 u92 92),Z1750,Z2541,Z3612⟩,⟨Z982,(R u101 Z1933 101),Z2823,Z3939⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4147,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 Z1265 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u14 Z478 14),Z1566,(R Z2377 u78 78),Z3321⟩,⟨Z777,Z1773,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3689⟩,⟨Z1076,(R u37 Z1971 37),(R Z2856 u117 117),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),Z2021,(R u57 Z2927 57)⟩,⟨Z285,Z1341,Z2215,Z3207⟩,⟨Z528,Z1635,Z2425,Z3445⟩,⟨Z900,Z1822,Z2753,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4111,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1190,Z2047,(R u121 Z2943 121)⟩,⟨Z403,Z1393,(R u101 Z2316 101),Z3261⟩,⟨Z566,Z1724,Z2471,Z3522⟩,⟨Z953,(R u101 Z1891 101),Z2797,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨Z463,Z1539,Z2346,Z3306⟩,⟨(R (R Z616 u92 92) u108 108),Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨(R u84 Z1027 84),(R u101 Z1937 101),(R Z2832 u53 53),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4153,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u121 Z1277 121),(R Z2164 u108 108),(R u121 Z3138 121)⟩,⟨Z495,(R Z1579 u15 15),Z2383,Z3326⟩,⟨(R u14 Z791 14),Z1785,(R u116 Z2626 116),Z3752⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),Z2869,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),Z2026,(R u121 Z2931 121)⟩,⟨Z332,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3211⟩,⟨(R Z538 u15 15),Z1642,(R Z2433 u79 79),Z3491⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1197,Z2054,(R u121 Z2975 121)⟩,⟨(R u1 Z408 1),(R (R Z1470 u30 30) u157 157),Z2330,Z3292⟩,⟨(R (R Z587 u44 44) u140 140),Z1728,(R Z2484 u108 108),Z3546⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1906 37),(R Z2804 u117 117),Z3929⟩⟩,⟨⟨⟨Z139,Z4137,Z139,Z139⟩,Z1232,(R u121 Z2100 121),(R u121 Z3041 121)⟩,⟨(R u14 Z470 14),(R Z1550 u78 78),Z2350,Z3311⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1759 u97 97),(R u116 Z2579 116),Z3649⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1941 101),Z2841,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4165,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1296,Z2168,Z3158⟩,⟨Z505,Z1586,Z2390,Z3352⟩,⟨Z795,Z1796,(R u116 (R u84 Z2680 84) 116),Z3757⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),Z2031,(R u121 Z2935 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1379,(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1652,Z2439,Z3500⟩,⟨(R u84 Z923 84),(R u116 Z1850 116),Z2771,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1213 84),Z2061,(R u121 Z2979 121)⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),(R u14 Z2336 14),Z3297⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1734 u33 33),Z2488,Z3557⟩,⟨(R u84 Z970 84),(R u37 Z1911 37),Z2813,Z3933⟩⟩,⟨⟨⟨Z150,Z4141,Z150,Z150⟩,(R u57 Z1245 57),Z2117,Z3105⟩,⟨Z474,Z1557,Z2366,Z3316⟩,⟨(R u14 Z684 14),Z1765,Z2594,Z3665⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z2852,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z182,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2183,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z510 u78 78),(R Z1600 u79 79),(R Z2406 u15 15),Z3378⟩,⟨Z821,Z1808,(R u116 (R u84 Z2686 84) 116),Z3810⟩,⟨(R u85 Z1111 85),(R u101 Z1999 101),(R u116 Z2897 116),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4062,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1131 21),Z2017,(R u57 Z2924 57)⟩,⟨(R u84 Z187 84),(R Z1338 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨Z520,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2414,Z3427⟩,⟨(R (R Z826 u78 78) u79 79),(R Z1815 u97 97),(R u116 (R u84 Z2692 84) 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),Z2044,(R u121 Z2940 121)⟩,⟨Z400,(R Z1390 u92 92),(R u37 Z2291 37),Z3258⟩,⟨(R Z560 u79 79),(R Z1658 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨Z929,(R u37 Z1879 37),Z2793,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1219 84),(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨Z459,Z1530,Z2343,Z3303⟩,⟨(R Z613 u108 108),Z1752,Z2548,Z3613⟩,⟨(R Z988 u81 81),(R u101 Z1934 101),Z2824,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4150,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1268 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z479,Z1571,(R Z2379 u78 78),Z3322⟩,⟨(R u14 Z788 14),Z1774,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3690⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),Z2859,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4068,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1142 21),Z2022,(R u57 Z2928 57)⟩,⟨Z286,Z1352,(R Z2217 u108 108),Z3208⟩,⟨Z532,Z1636,(R Z2430 u79 79),Z3446⟩,⟨Z901,Z1825,Z2764,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,Z2048,(R u121 Z2944 121)⟩,⟨Z404,Z1447,(R u101 Z2322 101),Z3262⟩,⟨Z567,Z1725,Z2476,Z3524⟩,⟨Z954,(R u101 Z1895 101),Z2799,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1223,(R Z2086 u33 33),(R u121 Z3038 121)⟩,⟨(R u14 Z465 14),Z1541,(R u14 Z2347 14),Z3307⟩,⟨(R (R Z617 u92 92) u108 108),Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3641⟩,⟨(R u116 (R u84 Z1028 84) 116),(R u101 Z1938 101),Z2837,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,(R u121 Z1280 121),(R Z2165 u108 108),(R u121 Z3143 121)⟩,⟨Z499,Z1580,Z2385,Z3327⟩,⟨(R u14 Z792 14),(R Z1787 u33 33),Z2646,Z3754⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),Z2875,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),Z2028,(R u121 Z2932 121)⟩,⟨Z333,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3225⟩,⟨Z541,Z1646,(R Z2434 u79 79),Z3495⟩,⟨(R u84 Z920 84),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2768,Z3902⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1202,Z2055,(R u121 Z2976 121)⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),Z2332,Z3293⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1729,Z2485,Z3547⟩,⟨(R u84 Z967 84),(R u37 Z1907 37),Z2806,Z3930⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,Z1235,(R u121 Z2102 121),Z3050⟩,⟨(R u14 Z471 14),(R Z1551 u78 78),Z2356,Z3312⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1760 u97 97),(R u116 Z2580 116),Z3651⟩,⟨(R u21 Z1044 21),Z1957,Z2842,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨⟨Z178,Z4166,Z178,Z178⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2169 u108 108),Z3166⟩,⟨(R Z506 u78 78),Z1588,Z2394,Z3357⟩,⟨Z796,Z1798,(R u116 (R u84 Z2682 84) 116),Z3765⟩,⟨(R u85 Z1108 85),(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),Z2033,(R u121 Z2936 121)⟩,⟨Z365,Z1381,(R u37 Z2281 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z548,(R Z1653 u92 92),Z2444,Z3501⟩,⟨(R u84 Z924 84),Z1851,(R Z2776 u53 53),Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u84 Z1214 84),Z2062,(R u121 Z2980 121)⟩,⟨(R u65 Z440 65),(R u85 Z1487 85),(R u14 Z2339 14),Z3298⟩,⟨Z592,(R Z1735 u33 33),(R u57 Z2490 57),Z3560⟩,⟨(R u84 Z971 84),(R u37 Z1912 37),Z2814,Z3936⟩⟩,⟨⟨⟨Z152,Z4144,Z152,Z152⟩,(R u57 Z1248 57),Z2124,(R u57 Z3106 57)⟩,⟨Z475,Z1558,Z2367,Z3317⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),Z1770,Z2607,Z3666⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R Z2853 u117 117),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u84 Z183 84),Z1331,Z2185,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z511 u78 78),(R Z1603 u79 79),(R Z2408 u15 15),Z3388⟩,⟨Z822,Z1809,(R u116 (R u84 Z2688 84) 116),Z3816⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),Z2901,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
