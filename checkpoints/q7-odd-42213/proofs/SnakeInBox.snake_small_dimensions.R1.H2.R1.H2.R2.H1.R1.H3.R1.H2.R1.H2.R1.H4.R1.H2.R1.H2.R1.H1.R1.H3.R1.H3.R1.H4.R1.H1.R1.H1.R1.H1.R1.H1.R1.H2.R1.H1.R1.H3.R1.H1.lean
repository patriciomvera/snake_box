import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (lf 1384489) (lf 1728707) (lf 1007723)) (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 14832771277) (lf 132507192107241)) (node (node (lf 6641530511650192507012) (lf 16107462768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 1540282755446358086) (lf 208915598884956)) (node (node (lf 999903581619568790) (lf 139653010145376) (lf 999903581619568790) (lf 999903581619568790)) (lf 9298023808194401697964) (lf 1843297) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 47834057990151) (lf 110016824868412175078228012)) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 7896026202252887867526) (lf 131953475846196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719541) (lf 16711753881) (lf 141304358985919)) (node (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (lf 106115691405495) (lf 128108474425509) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 128106595147913) (lf 62129856897103)) (node (node (lf 97316510998665) (lf 105563317338136) (lf 97316510998665) (lf 97316510998665)) (lf 8855301943827497320616) (lf 53331750395921) (lf 1859763)) (node (node (lf 14698127515) (lf 15772155968) (lf 14698127515) (lf 14698127515)) (lf 9150418326558640242840) (lf 68725987057755) (lf 141304358969537)) (node (lf 125905424130181) (lf 1581121) (lf 128108608413863) (lf 3506473))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 1695939) (lf 140203773452463)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (lf 169328347856916) (lf 6107619411) (lf 8523849851)) (node (node (lf 8117414157133615939732) (lf 1638507) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 139103053652125) (lf 9482761497348356702400)) (node (lf 88858040197222780681601030) (lf 141300197728433) (lf 136904835915977) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 13758963909) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446959) (lf 15906480325) (lf 132507192074417)) (node (node (lf 30238247673863) (lf 100066832859176) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 14967038151) (lf 139104127525053)) (node (node (lf 10805813393) (lf 139653278580836) (lf 10805813393) (lf 10805813393)) (lf 9298023808193998979228) (lf 1585320401457348688) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 876589) (lf 113812943986823) (lf 139104396091597)) (node (node (lf 11745239183) (lf 85771570872336) (lf 11745239183) (lf 11745239183)) (lf 132503030849681) (lf 14027448463) (lf 811091)) (node (node (lf 1261021641035644936) (lf 123157516910646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719513) (lf 6241869907) (lf 9445881521099734106334)) (node (lf 55528357437477) (lf 12953575607) (lf 1062977070778040516) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 15638077641) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 126454038577176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 132505178595529) (lf 16712130791)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 68725987057693) (lf 141304224751841)) (node (lf 6641602578041397330052) (lf 175926223028272) (lf 9076870068535266394278) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3309935) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 29138736029715) (lf 139648446742556) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740197) (lf 1728659) (lf 8523833403)) (node (node (lf 10805797015) (lf 16913072252) (lf 10805797015) (lf 10805797015)) (lf 139100906021021) (lf 69825498701915) (lf 3227907)) (node (lf 96218610196615) (lf 7121298999747529801888) (lf 132506789388489) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 125907571875973) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 15906480269) (lf 141303419347153)) (node (node (lf 47832446984199) (lf 131952670539816) (lf 47832446984199) (lf 47832446984199)) (lf 101717107859607) (lf 1843401) (lf 1139548160517701820)) (node (node (lf 88521223381137) (lf 16107044971) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211759) (lf 6913040483) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 13892706439) (lf 13422952464) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 16040845519) (lf 2056439)) (node (node (lf 153933305774088) (lf 15772074038) (lf 153933305774088) (lf 153933305774088)) (lf 136901614297241) (lf 104576584825608357357961242) (lf 9445881518900173848766)) (node (lf 55528894341157) (lf 17114341567) (lf 1062977070777794724) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3506533) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 745549) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 10940022812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 114912724066449) (lf 17114783927)) (node (node (lf 1279072873654468628) (lf 15301640259) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12685107379) (lf 14832853149) (lf 141304224555201)) (node (lf 30239724216359) (lf 106115691389105) (lf 9076870067985174806694) (lf 3178801))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 7315529805) (lf 62129856946225)) (node (node (lf 10182836931262867980292) (lf 12886237248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973625493) (lf 1728661) (lf 16980598971)) (node (node (lf 12819112087) (lf 15772336214) (lf 12819112087) (lf 12819112087)) (lf 106115557073053) (lf 69825364451415) (lf 3326211)) (node (lf 127004935774343) (lf 9445602264933327044768) (lf 128108474212521) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 15369543813) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (lf 9076653869361651925142) (lf 1646745) (lf 1720444884832075838)) (node (node (lf 303139) (lf 16644964464) (lf 303139) (lf 303139)) (lf 69823216672815) (lf 1603340847750594628) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 110514274869385) (lf 9298240007368015970476)) (node (node (lf 44533509398537) (lf 16644177936) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 1712209) (lf 2056419)) (node (node (lf 1270064576834273307) (lf 13423345728) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136902151184553) (lf 14967070875) (lf 141304359002337)) (node (lf 95119098552453) (lf 12819292335) (lf 1612349146651181094) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1695949) (lf 140203907735759)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 8265082710607389065360) (lf 17249018041)) (node (node (lf 121508719730843) (lf 14362935382) (lf 121508719730843) (lf 121508719730843)) (lf 12550824091) (lf 139103322218653) (lf 9482770506747171700960)) (node (lf 56627600613383) (lf 141300197744801) (lf 128108608659625) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 7315628109) (lf 1657386792662171696)) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (lf 828761849185206420) (lf 1613973) (lf 9372081034554964132026)) (node (node (lf 12819062935) (lf 126458870415456) (lf 12819062935) (lf 12819062935)) (lf 139100905971885) (lf 17114587355) (lf 3514795)) (node (lf 6715398561535624495238) (lf 680003) (lf 9150666052579048063144) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 1859779) (lf 1941739)) (node (node (lf 6198790635083801870468) (lf 3539315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 15906513101) (lf 141303419363565)) (node (node (lf 1237015) (lf 2031651) (lf 1237015) (lf 1237015)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 208915598770268)) (node (node (lf 999903581619568782) (lf 126459138850916) (lf 999903581619568782) (lf 999903581619568782)) (lf 9298023808194401697948) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 56630687883271) (lf 139104396091621)) (node (node (lf 1216014783430647814) (lf 3473791) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030849705) (lf 14027448519) (lf 1007715)) (node (node (lf 1253401) (lf 16644472884) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 1117015867253129368) (lf 141304358887647)) (node (lf 1859747) (lf 12953575611) (lf 130307497681061) (lf 3326235))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 14027399365) (lf 62129856897071)) (node (node (lf 97317584773261) (lf 13423018008) (lf 97317584773261) (lf 97317584773261)) (lf 1466419) (lf 62128917192721) (lf 1728691)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433495704) (lf 53332555816989) (lf 141304358904001)) (node (lf 125906229502117) (lf 175926223028272) (lf 127008828350631) (lf 3522857))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1794255) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387137825643986964) (lf 5839151123) (lf 8389615707)) (node (node (lf 8117414157133615939724) (lf 1925320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 9298167940976811278492) (lf 3162371)) (node (lf 88859811084653856798556166) (lf 141300197728417) (lf 136904835915945) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 125907840344261) (lf 1941613)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 13758931085) (lf 141303419363537)) (node (node (lf 47830433718279) (lf 105564391079976) (lf 47830433718279) (lf 47830433718279)) (lf 101717107957927) (lf 14430036119) (lf 1153060609606910172)) (node (node (lf 12953329821) (lf 16644882534) (lf 12953329821) (lf 12953329821)) (lf 1564735) (lf 193520556818512) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (lf 876591) (lf 127007083520135) (lf 139104396091565)) (node (node (lf 13892722831) (lf 92368640737296) (lf 13892722831) (lf 13892722831)) (lf 106114751766697) (lf 14966972615) (lf 811059)) (node (node (lf 153933305790484) (lf 125356540198966) (lf 153933305790484) (lf 153933305790484)) (lf 136902151184567) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 29139809902597) (lf 140200686117047) (lf 1062977070778040484) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3391845) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 14027399305) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 131951596797976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 114912858284177) (lf 16712130775)) (node (node (lf 51129237020685) (lf 1638467) (lf 51129237020685) (lf 51129237020685)) (lf 8254906427) (lf 12839492374438441861196) (lf 141304224751809)) (node (lf 8412490009117514285188) (lf 21475369008) (lf 8781695141208057757862) (lf 3260715))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 11275624488) (lf 15944596496389) (lf 15944596496389)) (lf 103915996995749) (lf 14698569875) (lf 8255135803)) (node (node (lf 12819112091) (lf 17047289982) (lf 12819112091) (lf 12819112091)) (lf 106115557138605) (lf 53332690001999) (lf 3252619)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 132506789388457) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 15369609413) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 8707854109071898083468) (lf 141303419347121)) (node (node (lf 100615582834835) (lf 16644374568) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 2040033) (lf 1153060608667254972)) (node (node (lf 106113677893777) (lf 2031723) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956087) (lf 15504023779) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 7896134315035445444742) (lf 130307497500845)) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (lf 132504104607917) (lf 14966972559) (lf 2023651)) (node (node (lf 12416458905) (lf 131953610063926) (lf 12416458905) (lf 12416458905)) (lf 106115288703145) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 55528894275589) (lf 12819325111) (lf 1892455) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3539301) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 647235) (lf 140203907735783)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 132505178579089) (lf 16577781943)) (node (node (lf 1279072873654468620) (lf 2031683) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 12685107355) (lf 139103053766813) (lf 141303956250849)) (node (lf 56628003282983) (lf 106115691389089) (lf 132506789404901) (lf 3211569))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 5436448781) (lf 62129856716849)) (node (node (lf 99516339626131) (lf 1597603) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14161584277) (lf 17114816731)) (node (node (lf 14966595735) (lf 131955757547606) (lf 14966595735) (lf 14966595735)) (lf 139101174472877) (lf 69825364418639) (lf 3350935)) (node (lf 100617059360903) (lf 9445602263833815416992) (lf 136905372803273) (lf 3309887)))) (node (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 8412634141899923931268) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 91880723694654925561987088) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 13423247412) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 2039961) (lf 1720444884831944766)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (lf 11732417495893935570990) (lf 1603340847750594596) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 14027399367) (lf 9298226494919463764140)) (node (node (lf 10035389090457605750796) (lf 138548129792016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 62128917192783) (lf 2056403)) (node (node (lf 1270064576834265106) (lf 117660629778496) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136901614182553) (lf 16846119067) (lf 141304359002305)) (node (lf 125905692598437) (lf 140200551833775) (lf 1612345298024710182) (lf 3408169))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1679555) (lf 140203907735727)) (node (node (lf 10403094675) (lf 13423050780) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 8855446076609906933904) (lf 16712016057)) (node (node (lf 103914654638229) (lf 15034024032) (lf 103914654638229) (lf 103914654638229)) (lf 16845856923) (lf 16980353229) (lf 9482770506747171569856)) (node (lf 30239724199943) (lf 106115557171377) (lf 136905372803303) (lf 3473717))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 6241755149) (lf 13577312605488510795824)) (node (node (lf 10537312389) (lf 15302156388) (lf 10537312389) (lf 10537312389)) (lf 846776247694688404) (lf 120960373522580) (lf 2072701)) (node (node (lf 14966546583) (lf 131956428636256) (lf 14966546583) (lf 14966546583)) (lf 139100905971869) (lf 17114587351) (lf 3547567)) (node (lf 8486285992611741450374) (lf 811075) (lf 8855486620552901755048) (lf 3440961))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 1613893) (lf 1958123)) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 14027432077) (lf 132507192107217)) (node (node (lf 30238247673875) (lf 2031779) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 141304224768221)) (node (node (lf 999903581619536014) (lf 15301697636) (lf 999903581619536014) (lf 999903581619536014)) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 12027736546106338197510) (lf 132507057823949)) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (lf 106114751783057) (lf 14966989007) (lf 1007699)) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297269) (lf 1794139) (lf 141304358887615)) (node (lf 1351717) (lf 140200686117051) (lf 130307766132901) (lf 3375389))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 15638012101) (lf 69826572574799)) (node (node (lf 97317584773257) (lf 117657945423896) (lf 97317584773257) (lf 97317584773257)) (lf 3691421747) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (node (lf 14698373275) (lf 16644571200) (lf 14698373275) (lf 14698373275)) (lf 9150449853405299277976) (lf 68725987057741) (lf 141304358772929)) (node (lf 125905692565637) (lf 21475369022) (lf 131407143297191) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 1925327) (lf 140203773255855)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 6107586579) (lf 8389615675)) (node (node (lf 8117414155484147122316) (lf 16107765872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 1826911) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 141300197695665) (lf 128108608430249) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 15369576645) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 15906611405) (lf 141303419363505)) (node (node (lf 47832447000599) (lf 13423149096) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 1761481) (lf 1153060609606910140)) (node (node (lf 12953329809) (lf 138553901154406) (lf 12953329809) (lf 12953329809)) (lf 35738356244535) (lf 193520556802128) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 100065222246416) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 16040714439) (lf 679987)) (node (node (lf 1261021641035644936) (lf 126456051843126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107875993) (lf 6241869851) (lf 9445881521099733975230)) (node (lf 55528894308389) (lf 12953575599) (lf 1044961022799544484) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3424613) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 15638012041) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 16644243480) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 132505178595473) (lf 16712130743)) (node (node (lf 1279038238836817932) (lf 1638595) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8254873627) (lf 12839492372788972978204) (lf 141304224686305)) (node (lf 8412526040113556504708) (lf 106115691421881) (lf 9076843046387410583718) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 5436448837) (lf 1974385)) (node (node (lf 29139004497941) (lf 12080930868) (lf 29139004497941) (lf 29139004497941)) (lf 99517816152213) (lf 1810643) (lf 17114833147)) (node (node (lf 14966595739) (lf 123159664394326) (lf 14966595739) (lf 14966595739)) (lf 106115557138589) (lf 69825498701911) (lf 3260675)) (node (lf 100616656707719) (lf 9445602264933595545760) (lf 136904835899593) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (lf 101716705222821) (lf 13758931077) (lf 68727060930605)) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446953) (lf 1695823) (lf 132507057660081)) (node (node (lf 12282175639) (lf 139649252048936) (lf 12282175639) (lf 12282175639)) (lf 7010591510958326464662) (lf 1843353) (lf 2089087)) (node (node (lf 123708011454621) (lf 2031851) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 8634112179769926238370) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 927837190414786694) (lf 126453501706256) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 16040714383) (lf 2023635)) (node (node (lf 1269787) (lf 16644489270) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 16846135515) (lf 141304359002361)) (node (lf 88255274378863047984037892) (lf 140200551866551) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 745551) (lf 132507192058063)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 132505178546321) (lf 16577650871)) (node (node (lf 1279072873654419468) (lf 2031811) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 16845873339) (lf 16980386013) (lf 141303956250817)) (node (lf 30239321546759) (lf 141300197744825) (lf 136904835916005) (lf 3375413))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 6241755205) (lf 62129722499121)) (node (node (lf 10537312403) (lf 1638435) (lf 10537312403) (lf 10537312403)) (lf 846777897163571364) (lf 1810629) (lf 17114816699)) (node (node (lf 14966595727) (lf 16644751446) (lf 14966595727) (lf 14966595727)) (lf 139101174472861) (lf 15101321423) (lf 3416479)) (node (lf 127005875364007) (lf 565315) (lf 136905372803241) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 1630279) (lf 110016382146554406048989228)) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (lf 91882494582086001678942224) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 12282159239) (lf 117659824472116) (lf 12282159239) (lf 12282159239)) (lf 9076653869361651826838) (lf 16711950537) (lf 1720444884026638398)) (node (node (lf 1351843) (lf 16913465468) (lf 1351843) (lf 1351843)) (lf 11732696719620923932718) (lf 1603336999258325028) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 15638012103) (lf 1957999)) (node (node (lf 10035389090457605750792) (lf 92369177608216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 53331750412305) (lf 2056371)) (node (node (lf 10537361555) (lf 123158187999296) (lf 10537361555) (lf 10537361555)) (lf 7084382990303170461848) (lf 9224371956933029675162) (lf 141304358969585)) (node (lf 99517145063557) (lf 17114325175) (lf 131407277777095) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 1794253) (lf 132507191861423)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 8855446076609772716176) (lf 1153058410315186360)) (node (node (lf 6936696433977169445004) (lf 15302459492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 14832738461) (lf 9482770506746634698944)) (node (lf 56628540203047) (lf 106115557171361) (lf 132506789404873) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 7315496973) (lf 1657386792661942320)) (node (node (lf 12147990677) (lf 15436374118) (lf 12147990677) (lf 12147990677)) (lf 846777897163456660) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 14966546575) (lf 16644833376) (lf 14966546575) (lf 14966546575)) (lf 139100905906333) (lf 17114587343) (lf 3383707)) (node (lf 8486322021408760414342) (lf 1614019) (lf 893035) (lf 3473729))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 1459208065340948484) (lf 1925347)) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 14832738501) (lf 132507192107185)) (node (node (lf 47830433718291) (lf 16912769148) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 999903581216882830) (lf 16644866148) (lf 999903581216882830) (lf 999903581216882830)) (lf 9298010295745849426076) (lf 193520556818524) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 483373) (lf 127007486189767) (lf 132507057823917)) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607919) (lf 16040730831) (lf 1007667)) (node (node (lf 1261021641035644936) (lf 13423263798) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719529) (lf 6376104027) (lf 140204578824383)) (node (lf 29140078370853) (lf 106115691372719) (lf 130307497435301) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 13490495625) (lf 69826572574767)) (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 12396716465226540220432) (lf 17114800375)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 53332555702301) (lf 141304224751857)) (node (lf 125906229436549) (lf 175926223028272) (lf 9076870068535266394310) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 16644276252) (lf 15944596496403) (lf 15944596496403)) (lf 169328347742228) (lf 1794259) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 2031816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 53332690034775) (lf 3195139)) (node (lf 100617059377319) (lf 141300197695649) (lf 136905372803301) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 13490495621) (lf 62129722662989)) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 14832738445) (lf 141303419347177)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 2040023) (lf 1153060609606779068)) (node (node (lf 15101075617) (lf 139653412798566) (lf 15101075617) (lf 15101075617)) (lf 69823350956091) (lf 1859683) (lf 3391763))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (lf 132503030833321) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 153933305790472) (lf 12214689846) (lf 153933305790472) (lf 153933305790472)) (lf 136901614297257) (lf 8255135771) (lf 9445881521099197104318)) (node (lf 55528088969221) (lf 140200686117039) (lf 1062975421309026468) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 8560226109437932765320) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252850312) (lf 138548666662936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 132505178579145) (lf 17114783975)) (node (node (lf 10478164980977407000588) (lf 15033983072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12819341499) (lf 16980353243) (lf 141304224686273)) (node (lf 1368103) (lf 106115691421857) (lf 9076870068535266164902) (lf 3326251))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 6241787981) (lf 62129856946257)) (node (node (lf 29138736029701) (lf 12215148598) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447589) (lf 1728709) (lf 16980599003)) (node (node (lf 10805764239) (lf 125358687682646) (lf 10805764239) (lf 10805764239)) (lf 139101174472885) (lf 69825498701903) (lf 3293443)) (node (lf 127005875314855) (lf 9445602264933595480224) (lf 136904835899561) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 101716168319113) (lf 125907840311429) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (lf 62125695639569) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 100615582834823) (lf 105565196386356) (lf 100615582834823) (lf 100615582834823)) (lf 9076653869361651925158) (lf 2040009) (lf 1720444884832075870)) (node (node (lf 8265006124671490523280) (lf 16912449643) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216705591) (lf 1876069) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3293533) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 13490512069) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 8781650092566125265038) (lf 2023603)) (node (node (lf 1270046982634954770) (lf 139650191573046) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136901614280873) (lf 14832853147) (lf 141304359002353)) (node (lf 99517413531813) (lf 17114325179) (lf 1612349146651181126) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 8855446076609906966728) (lf 17249018089)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 16845889723) (lf 15101304989) (lf 141303956119745)) (node (lf 56628540153895) (lf 141300197744817) (lf 128108608659657) (lf 3391797))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 7315497029) (lf 1657386792662171728)) (node (node (lf 12147925139) (lf 1638563) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 1810581) (lf 16846119099)) (node (node (lf 10403111055) (lf 125359358771296) (lf 10403111055) (lf 10403111055)) (lf 103915996946589) (lf 17114603743) (lf 3449251)) (node (lf 127005875298439) (lf 581699) (lf 132506789159081) (lf 3375425)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (lf 8560081976655523119240) (lf 56630687948871) (lf 110016824881924623630434348)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 9076653868811560468630) (lf 16711950489) (lf 14093884496544365527102)) (node (node (lf 1368227) (lf 17047683198) (lf 1368227) (lf 1368227)) (lf 11732696719070832541742) (lf 13134568224772871192612) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 13490512009) (lf 69826572574823)) (node (node (lf 10035389090457605734408) (lf 100065759117336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7084346957107568115856) (lf 62128917192781) (lf 1859795)) (node (node (lf 12550643867) (lf 126456722931776) (lf 12550643867) (lf 12550643867)) (lf 9150449853405433594008) (lf 1810525) (lf 141304358969569)) (node (lf 125906229469349) (lf 17114325167) (lf 131407277777063) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1925325) (lf 140203773452495)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 169328347856932) (lf 1728595) (lf 2056315)) (node (node (lf 8117288054694580748428) (lf 15436677222) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 16980353181) (lf 9482770504547611443392)) (node (lf 56628540137479) (lf 141300197728441) (lf 132506789404841) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3473779) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715618958) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 12147925125) (lf 1925283) (lf 12147925125) (lf 12147925125)) (lf 1499191) (lf 52232641372183) (lf 208915598884972)) (node (node (lf 855771900466610318) (lf 138553498501216) (lf 855771900466610318) (lf 855771900466610318)) (lf 7084401006900703232156) (lf 9371954918371161194702) (lf 3178761)) (node (lf 8486322024707295297670) (lf 1630403) (lf 909419) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x268e20f856b0a01 0xc5618a86b70639 0x1e5c18ec887107d 0x26961678318907f) (w 0x269e07c81bd05f9 0x8f24d4c6e10e35 0x1c6a1d2c3a5075e 0x224442549ab8d4a)) (q (w 0x141a4d7c86f135b 0x26c63c9877d104a 0x122c04d49b3825e 0x26de44e8824936b) (w 0x1e4c4dcc89d0fc1 0xb1409583051377 0x26fe448888e937b 0x270e37e89c1907a))) (q (q (w 0x18642a289c58b0e 0x19c0358006938f 0xe640e883029393 0x1eb43e481b5045a) (w 0x1d8c3b487650ed6 0x1b042e447ad800e 0x18fc38c49cb8d6e 0x273e4db8792939b)) (q (w 0x1a9c18249d18a06 0x22843f489d38e36 0x20a441687770ef2 0x275e356850293ab) (w 0x1c2a4ecc2c50609 0x227444d49db8dda 0xbda4efc88d13bb 0x21ba10bc2fb042e)))) (q (q (q (w 0x19dc37e89e1937e 0x279607682e093c7 0xb540a349e78d5a 0x1cd44ed49e985ae) (w 0x1d2c3a4893c93d7 0x25fc3ab894693db 0x1ac4385475793da 0xe8c1d6823c93db)) (q (w 0x27be2c885b6875b 0x248c4f8c5171235 0x27d628b893893e7 0x14644b349f7928a) (w 0x145c46149f98a36 0x27e44fec8cd13f7 0x1e9e44887a693ff 0x1cec3874a01907a))) (q (q (w 0x22443fc4a038dda 0x1d0439a8946940b 0x26843a58948928f 0x222c40a4947928e) (w 0x281e376870e9343 0x20ea504c36f1405 0x283644d8a0b913a 0x21ec3574a0f8b16)) (q (w 0x221c3ec487b8efa 0x267c39d89449423 0x20aa509c947133a 0x1f5250ac85b10ea) (w 0xef418a4a179372 0x286e1de817e9433 0x287636883bd0631 0x209250fc5f10b51))))) (q (q (q (q (w 0x28862808a0b9416 0x1ffc511c8451085 0x1f5a513c58b144b 0x288c2c44a29940a) (w 0x14bc1a6813a9457 0x252450e8924869b 0x1dd43eb82e28a5f 0x28be3528716945b)) (q (w 0x1c6a518c6ed0e19 0x22743fb4a338726 0x28de44e888c946b 0x8f251cc9b90fed) (w 0x1adc17b4a3b836e 0x28fe155823c947b 0x21b2520c7e10605 0x188c3894a43913a))) (q (q (w 0x291e35e870c948b 0x162a3d4c7790f51 0x20e440d4a499076 0x292e11684570f9a) (w 0x1814526c65b0479 0x294616982f6949f 0x3dc00d4a5381ee 0x295e1b7870e94ab)) (q (w 0x1f3e11687730f9d 0x140252cc6d10631 0x7b418a4a5b9356 0x1aac2ce4a5d8752) (w 0x29861bd870e94bf 0x1f5a531c6f10479 0x255400d4a659122 0x18a43894955920a)))) (q (q (q (w 0x21143ee4a678ac2 0x7bc36985ce94d3 0x29b60f3831494d7 0x226a1dac3b50479) (w 0x29be1e48a35946a 0x13ea538ca290795 0x1cd436e4a738d86 0xcdc36e4a758d8e)) (q (w 0x6740cf822094ef 0x29ee44e885494f3 0xc6a53ec6e70e35 0x53253fc6b50d86) (w 0x2a0617387dd0f52 0x226a3e6c7cd0459 0x2a0e33e8a439486 0x1794542c1f10445))) (q (q (w 0xaac0db8224950f 0x2a2e51a89cc9513 0x226c546c9ab0a05 0x552547c77d104a) (w 0xae41114a918a92 0x109c4ac4a938bee 0x28e41e24a95885a 0x1df43f08306952f)) (q (w 0x284650888929533 0x3b42a4870105c2 0x15ee2bd896a9537 0x1c0254ec8871125) (w 0x3fc52a4a9f9422 0xa5453882e694ab 0x15243804aa1835a 0x25be2d5896e9547)))))) (q (q (q (q (q (w 0x1a6a552c9df0dfd 0x9bc1f44aa78c76 0x28144474aa984ea 0x1eea555c3c5140b) (w 0x81c556c7d71122 0x2abe0d6829505be 0x2ac63de88870ff5 0x12ac29cc5390afd)) (q (w 0x16b2559c18502fe 0x1bdc3624ab5881a 0xb7a55cc4e7156f 0x219255dc549153e) (w 0x268632684571342 0x20b452d4abd872a 0x1fa43bb87791142 0xe4c2b683030fca))) (q (q (w 0x20a64438828957f 0x1ab451985011142 0x2afe2b68abf0d4e 0x1f92560c6ed0e51) (w 0xc0c3f2c8a1110e 0x22143b44ac38e36 0x18e2562c0070f92 0x2b1e2d485ad04aa)) (q (w 0x18e412782550449 0x2b2e1bc823c9593 0x21c4566c8870f79 0x2b2e1b38aca959f) (w 0xe543264ad185ee 0x2b4e37089a90e2e 0x161256aca230b15 0x1af439949c39386)))) (q (q (q (w 0x2b664e0870095af 0x28ec17c4adb8b1a 0x2b7620c8ac69477 0xb7a56fc1190035) (w 0x1a8c2cd4ae1858a 0x2b9616782f895c7 0x8f2573c56d0a01 0x18bc2d44ae985a2)) (q (w 0x2bb631785aa95d7 0x8f2577c2c50605 0x16721b4c36906fa 0x283438d4af1835a) (w 0x1dc63b9877095e7 0x8f23b9c2d301c5 0xbe417b83b304a2 0x1b1257ac2cf134a))) (q (q (w 0x21144164af785aa 0x294257cc7e9105b 0x1b7c38d4a5181e6 0x6b41034afb8716) (w 0x2bfe16a823c95fb 0x1c02580c39315dd 0x27042c64b038dc2 0x2c161d083ec9383)) (q (w 0x2c1e2c38a250789 0x24ca510ca210b0d 0x1c02584c92b0c1a 0x28a41e24aab9556) (w 0x11a2586c2e11617 0x1a7c34c84a30c5a 0x2b642c34b0f87fe 0x1a7c12786969623))))) (q (q (q (q (w 0x2c5650585869627 0x25ba284c5090e61 0x223c37f860b0c1a 0x83c1e287f90eea) (w 0xc341d881f91276 0x1cc436f838b04ea 0x145c21984ab0e52 0x67c1ff850f0dba)) (q (w 0x2bbc584496f80be 0x223c37f860b0b56 0x1fe43be87750fc2 0x246c584c3c50fee) (w 0x7e419b820f13ee 0xe2c13a830d0762 0x12ac39487310dbe 0x73c0cf83ff0866))) (q (q (w 0x25bc27e866d00be 0x17142e185170dba 0x24824b7c6c90b82 0x84c58789431612) (w 0x8f436e8337041e 0x73c30486df0de6 0x248602f819f03f2 0x12ac584c5170865)) (q (w 0xedc4908729162f 0xffc1c582750762 0x7e2490c4fd00be 0x1cc258cc26f0426) (w 0xffc4908b17962e 0x2c5a490c4fd00be 0xc3436e4b1787fe 0x1b2427e8921162e)))) (q (q (q (w 0x170c2e285c100be 0x1bd411e492192de 0x2c4c394826f162f 0x10cc25184ab0d3e) (w 0x143c4b889730a2e 0x1b241ff896f1242 0x17142e0805f033e 0x25be50286fe9243)) (q (w 0x145c4ac49738796 0x2be657c83069637 0x2c7608682c50a0e 0x2c7458fc517124d) (w 0x25aa590c41d0ada 0x27cc5908b238a2e 0x2c962b68b1c9643 0x73c19583351641))) (q (q (w 0x2ca655f8b1e964f 0x2cae0e7841d13ee 0x1c5c37f866f0b15 0x1de444d888f1086) (w 0x1fe43ff877d0eea 0x24323bcc6e10fee 0xf2c14a88438a2e 0x185437f47798ef2)) (q (w 0x27dc2b68778965b 0x14044db87a48ef3 0x137c076854902a2 0xd6c09f86c511ae) (w 0x2c4c11e8187026a 0x10cc25784a30956 0x250448b89430a2e 0xf2a3d2c41d07fe))))))) (q (q (q (q (q (q (w 0x182c4b94b2f8502 0x259434f86970502 0x17142e084a3084e 0x1e9402f83ff1612) (w 0xc4418583250ef2 0x15b459581f5061a 0x170c02f819f0dc2 0x17143648b1b164e)) (q (w 0x1bfa3bccb230b82 0x2afc49347a58ce2 0x249458e8916964f 0x2c8c2b68b291663) (w 0x1de40f783370672 0x1de60e7841d1636 0x1de23cec77b0f39 0x1de649089fb0a1e))) (q (q (w 0xfcc1f883710759 0x40c09749218316 0x2ca6261858a9637 0x170436487790db9) (w 0x2cce25c858c8ef3 0x2cd63b58769000d 0x4c2520c77d1481 0x9bc1f54b378f2a)) (q (w 0x14ec0714b3984ea 0x1a7c241863a9677 0x4fc0c04b3d8d32 0x25743068964967f) (w 0x2d0e036812e9683 0x1a6a5a2c7cf10d5 0x4aa5a3c4b90c16 0x2bfc18c4b498206)))) (q (q (q (w 0xbd25a5c19f03ea 0xc743de4b4d859e 0xb541ab86c4863b 0x7d40cf823d1696) (w 0x1f0e3bd87c28f7b 0x6a3f5c77b0fd5 0xbdc4d38b4f85a6 0x2d460f5823c934f)) (q (w 0x1f7a5a9c13f02c5 0x2b141164b558ef6 0x2d5e1928ae4958b 0x249a5acc7c90459) (w 0x16625adc90d03de 0x205c22b4b5d8d46 0x2d7e1af823c902f 0x2d861bb83650479))) (q (q (w 0x2d3a4d3c337134e 0x2d3e17e82f7037a 0x28ea5b1ca050e05 0x28ee30486bd06aa) (w 0x2d964b282951219 0x2104439c87510e5 0x2da62c6867f16cf 0x8f40fc86f115ed)) (q (w 0x1a7c589826f0426 0x50429e4213833e 0x2dae37985790a7b 0x1e525b6c0630261) (w 0x2bf25b7c7d71122 0x246c4ae8b71852a 0x1eea5b9c90d12ca 0x1dec43c4b75935a))))) (q (q (q (q (w 0xbda3bdc8010cfe 0x94417b4b77807a 0x1d2c19c86dc96f3 0x2df63538a3296f7) (w 0x2d325bfc4c31161 0x20fc2c64b81864a 0x2e1619289a49707 0x1c6a5c3c6310b55)) (q (w 0x26ec0974b898d4e 0x1d943b180069377 0x1d9643a87be8ec7 0x2be42824b8b8f32) (w 0x2e3e0818506971b 0x2e46081838b1709 0x1cca58bc609162d 0x2e563798b938af2))) (q (q (w 0x269e0cf89a703f1 0x1e5a5cbc109025d 0x2e663fd8797910e 0x2e761e48b9b8256) (w 0x2b9a5cfc2d506b9 0x1caa5d0c56d162a 0x67c58c4ba38dda 0x2e9635387169633)) (q (w 0x143c5d3c3ff1611 0x2eae02f8a951753 0x145c595cb2b12d5 0x9d40fa8ba31756) (w 0xdfa5d5c6c90b8a 0x1c2c1b4835304b2 0x2eb636284ed0e1e 0x9b4326838f1689)))) (q (q (q (w 0xf2a5a2c7170e36 0x109c4868baf852a 0xffc3fb8b091763 0x2dbc1714bb380be) (w 0x272407781ab0262 0x1f243b58769000e 0x1da64f988f5045a 0x8fc5d38427121a)) (q (w 0x182437885ff047a 0x1b1438b838f072a 0x1ab427189ab0216 0x141c1fc84df0d4a) (w 0x1df4412889b0a02 0x170c20e856d1766 0x7e4185832509fa 0x1b2436e805f033e))) (q (q (w 0x25aa3b5c9fb0b82 0x1dac5d387c9884e 0xc345d184fd13ea 0x17c0cf8bab03f2) (w 0x1b242e285c10dba 0x1aec5d681868ed7 0xc2c18889650426 0x12ac0cf81f9061a)) (q (w 0x10cc23284af0946 0x145c02f84fd07fe 0x2eac0fc83250b86 0x170436e805f033e) (w 0x84e3b586c90b8a 0x25ac2b68b271661 0xffc21984ab1582 0xcdc28b84fd083a)))))) (q (q (q (q (q (w 0x17c0e7821303de 0x1b2436e89fb0b8a 0x143c4ac42138b82 0x84c4e4c5170ed7) (w 0x145c59089588427 0x7e413a8ba30a1e 0x84c5bd83350656 0x73c0cf86c90dba)) (q (w 0x27ec2e285c100be 0x141c5c889aa8427 0x15b4412889b15ce 0x2cc62b689589643) (w 0x1da25bdc50f0a2e 0x26ac356838f072a 0x41c412889b15ce 0x1fdc5d847698216))) (q (q (w 0x1da411f87bc9723 0x2094573850709be 0x170c20e8b910efa 0x24344a5896108ca) (w 0x1fdc1e5476983de 0x40c28388250efa 0x107448682950ed2 0x17c1ff843303de)) (q (w 0x2e463a589f48ed3 0x25925d5c9cf025d 0x145c4ac8b910ed2 0x1d1c36486d90a1e) (w 0x1da64fd821316f6 0x24c44a08abf12e1 0x19ce339858a9263 0x10744938abf12b1)))) (q (q (q (w 0x245c592893a9283 0x143c28b8941124a 0x27ec0e7841d0ed2 0x2c8a3b4c2130e96) (w 0x84c3b489178e6a 0xcdc5658b4e8ed3 0x10ca49dc19f03d6 0x2b424a0c3ff0a1e)) (q (w 0x25c60cf81f9059e 0x25c40fa8b2713ed 0x250421689590db2 0x1d2c0e7841d0a2e) (w 0xffc0cf805f14aa 0x8041098769122e 0x2afe28b89629283 0x143c49849419282))) (q (q (w 0x250442181ef1276 0x1d2c3b48a55122e 0x67c20e83ff0426 0x6a109c05f039e) (w 0x1b0c16984fb006a 0x6dc12682f9044a 0x6a3b4ca55169e 0xbe436281bd09d2)) (q (w 0x158c3b48ae914aa 0x11642318465134e 0x28ec28785170866 0x7bc0f58337169e) (w 0x29542e185c10d92 0x1da61ff819f00be 0x210a498c83b0b0d 0x24ee10985810ed2))))) (q (q (q (q (w 0x250628286ad060d 0x1b2437c86d90e61 0x12ac23182130b8a 0x269e02f83ff0866) (w 0x256251dc4190b59 0xcd44d387331656 0x9d411b85c50d92 0xffc21984ab03ea)) (q (w 0x269e02f82390a2e 0xdb41f181470305 0x2b4631d869b0eba 0xb4c399801b1476) (w 0x29542c082f90d7a 0x12ac251846308b2 0x2ba636e83ff0866 0x13a400d81c715a1))) (q (q (w 0x118c22c86c50e66 0xffc21984ab0946 0x269c57482eb0dba 0x9dc13a826f0a2e) (w 0x160411782370472 0x17042e285c30426 0xbae364819f00be 0x2502568c6ad0a09)) (q (w 0x25923f0c7e1104a 0x1df43fb83cb052a 0x24e44ac810d0fc2 0xbac37c87410e7a) (w 0x1b2420e89a70dba 0x84c4fd85c1039e 0x10cc23182371276 0x17c11c851707fe)))) (q (q (q (w 0x143c28b81f5124e 0x1cc45958a9485d7 0x12ac2e286c90db2 0x24ee02f83ff0866) (w 0x6c3ae81c7154d 0xbf435e82d30e66 0x1b2449d86dd05ee 0x67c52a85c50b82)) (q (w 0x9d411785810426 0x116417581f504de 0x143c21984ab0946 0x17c11c851707fe) (w 0x13ec0c585628473 0x1b0c169801b007e 0xcd41f482f705fa 0x10cc22c84630472))) (q (q (w 0x9bc28b82eb0a1e 0x67c02f8a5504ea 0x8e62c0821307fe 0xbae1e58b99025d) (w 0x27da49dcab10409 0x2c843be87f70796 0x1a6c140895912d6 0x13a400d81c70c76)) (q (w 0xd3c39986c50eba 0x12ac11e835f06aa 0x10cc22c84650946 0xbdc128850f0a2e) (w 0xc941678b570dba 0x29543b4823903f2 0x1604364841d07fe 0x17142e0805f033e)))))))) (q (q (q (q (q (q (q (w 0x24c211cc2130b86 0x223c37e47698a92 0x1cca4a0c60d0eea 0x3bc09849a7877a) (w 0x1bfc1408b46954f 0x20ec44683cb0b16 0x62c1f44ae98fee 0x2c9e02f8ba69643)) (q (w 0x2c9a595c13d02c1 0x27ec2878b25152a 0x249a592c41d039e 0xffc5848b47884e) (w 0x2c962878b2500be 0x1c025a7c0910199 0x223c5bdc2e10d4e 0x20f45c8c7750fae))) (q (q (w 0x2eb62878b26974f 0x8944864b47968e 0x18c0d282030502 0x1fdc09782df0796) (w 0x1f843be87930faa 0x1b644ac82c5021a 0x27ec2e081cf083a 0x2d1c5d68427085a)) (q (w 0x1e6c53482e0968f 0x2ec6213896894d3 0x2d1c5d684271271 0x1f263e48bac968f) (w 0x2c965928b470e82 0x8f404a82b10199 0x60c08c813f0036 0x236c45883a91566)))) (q (q (q (w 0x128c2578465033e 0x17c1ff84330956 0x11961d48ab2812b 0x2d1e2838a0b0b15) (w 0x25ac04a84c30ada 0x40c0fa841d152a 0xffc21984af08ca 0x1e5204ac58100be)) (q (w 0x152409581510f4e 0x40c4b2809501da 0xea40c18465026a 0x10cc25584af0b02) (w 0x236a04ac05f07fe 0x1b845d086ad1536 0x2e862a488da88cb 0x62c4b58a9508ca))) (q (q (w 0x143c28b8433012a 0x10741ff87410eaa 0x27dc59289fb00be 0x119628b8968812b) (w 0x2ec204ac213012a 0x17c1ff8b090426 0x1c8437c4b098a1e 0x18243de83190462)) (q (w 0x2562390c6bd0d76 0x1f5c17086ad0a0a 0x1e543be8775104a 0x1c84081812b0f26) (w 0x170c364841d0db2 0x143c593842708c6 0x1ef64fd8213164a 0x2d041ff841915bd))))) (q (q (q (q (w 0x58256fc6bb09f6 0xafc46d81650186 0x1be4118835b06aa 0x182c56f873d0d36) (w 0xf0438086ff0a7e 0x18ea061c6df0c12 0x1cf434d86f90462 0x10645b982bf8c12)) (q (w 0x2dce56e8b7295bf 0x32c35685051165 0x16b40d2803905be 0x163405c8b73057e) (w 0x6c56f84fb0a7e 0xf2c03182810232 0x1fe441e87d9025e 0x1ddc41287950f76))) (q (q (w 0x223c449877d0eea 0xffc08180c3111a 0x30e35d8609083a 0x39406186d90e41) (w 0x12bc25184270f7a 0x1b24593845908c6 0x170402f81cf033e 0x8e410985c30b8a)) (q (w 0x27ec59281f503de 0x30e28780951612 0xf042c089a70eb9 0x6b42d68988857f) (w 0x1b8416f8915034a 0x1a6c30586ff0d4e 0x1fdc44683cb0502 0x40c0c247758faa)))) (q (q (q (w 0x39427d4777825e 0x137c29f877d85c2 0x15b457385870d5a 0x1f7c4478891107a) (w 0x1bfc54a88991006 0xf2c140869b0c16 0x1b843ba889d104a 0x84c1e0875d12d6)) (q (w 0x171425184270b02 0x2c2420e85c10b86 0x1ab426f877c8f7b 0x1df457389588efb) (w 0x1f5c44787010a7e 0x1b843de87f91122 0x1dd444e882512d6 0x170c2e0841d0eba))) (q (q (w 0x128c10985810b8a 0x2c241e08427085a 0x1c843ca8b48885b 0x1c0444786d91122) (w 0x1b7c06180ed0a92 0x1b24216873d057e 0x118c10985c50b86 0x2c2459289fb0956)) (q (w 0x109c39e8b64885b 0x2a542b6896a8e43 0x161c3908775884e 0x1c863fc883d0796) (w 0x16ac48a8af11311 0xb7c15f81a50e7a 0x1b7c35186e10c16 0x223c38087030d4e)))))) (q (q (q (q (q (w 0x1c8444887d71096 0x17142e185c10d92 0x2c2459284ab0426 0x1b12216c42d080a) (w 0x2b4a390c4e905ae 0x222c44e88651136 0x115c370881515d2 0x252c4b0896b0eea)) (q (w 0x19b421384950b66 0x150406182bf0e7a 0x2c2421685490a8a 0x17142e086c9164a) (w 0x38a061c4ab0426 0xb5c071c0f5027a 0x30c48d42bf89d2 0x246a061c4270472))) (q (q (w 0x109c11c80c3012a 0x30e1db8732812b 0x2540f78b251235 0x25a204ac4270472) (w 0x84c21380950ef2 0x2dea04ac05f1752 0x252109c8970fba 0x24c26b40958a36)) (q (w 0x6460c880c7019e 0x1a7a11cc89d0f71 0x5040b0442d8e8e 0x1de658582de8eeb) (w 0x10ca3bec60d0df9 0xd6436245218a42 0x12ac290435986b6 0xe061a9838086b7)))) (q (q (q (w 0x2d2061c6f50185 0xa4c1e540b584ee 0x1bfc43a88948a43 0x2abc5b886a70f7e) (w 0xdac5af47bd8c1a 0xe0c11883888f7f 0x1c5c52186788707 0x1cc21c4c647050a)) (q (w 0xd6e1ff850906b6 0x7e228fc51f1301 0x9d436e83310676 0x17c0cf851f06b6) (w 0xd6e2558ba88677 0x67c0fc82750e62 0x16ac4bb451f80be 0x223437f860b0c1a))) (q (q (w 0x25b408687e1113a 0x107428988c71252 0x1f66289897a8faf 0x1f643eb851312fd) (w 0x1bcc3768b17161e 0x67c0e786090dbe 0x1f7e50b82e08faf 0x1f861e48a390611)) (q (w 0x2c643eb835b0e51 0x147c10781eb00be 0x17042e185c5012a 0x16a21adc50f0d92) (w 0x25ec3de89770c66 0x243c48f893d12fe 0x10ec21b851d1626 0x2c5c25584690866))))) (q (q (q (q (w 0x1cac39886090de6 0xc341928ba30a12 0xd6c0f781f50656 0xffc364819f039e) (w 0x17142e185c100be 0x170436486dd012a 0xc342898980861b 0x17042e280950676)) (q (w 0xc9436e430d8d92 0xd6e3e182068677 0x1f2439f842712b5 0xf2a186c095061a) (w 0xc345d6443b9736 0x1426355859a861b 0x120c34c451d85c6 0x1a8c38f451f8d3e))) (q (q (w 0x1aa42db45c18b6e 0x1efa38fc5050b87 0x1cfe1f883ed054a 0x1c5a3dec0a9019d) (w 0x2a0c38b47c98c7e 0x209644388a08faf 0x1b242ea85930b99 0x223e54e884c9097)) (q (w 0x226e1678b771701 0x8f2459c06d1161 0x21521b0c36106e2 0x18342dc86ff146e) (w 0x40c29748c78b22 0xb440e582f48a5f 0x17c18d490f8462 0xf44aa491f80ba)))) (q (q (q (w 0xb3c17b8b4d01b2 0x25de256866892db 0x192e324864b1495 0x29524bdc6a90b75) (w 0x164c2e4497f87fe 0x19e444388709303 0x19e2438c5b910b2 0xa9c1f84a37935e)) (q (w 0xfcc1d383609473 0xd845824a5587e2 0x295415982a7047a 0x2a5635185b69507) (w 0x2162426c8871099 0x1b843eb4825904a 0xfcc15983ac8faf 0x21d442d4a9d87da))) (q (q (w 0x8e611c885490b7 0x174242ac60d0dfd 0x2b4e31e8aaf883a 0xeac39585bf062d) (w 0x213e43a884e95bf 0x1efc1d6826f07e1 0xac41d64ae986d6 0x9fa582c3ed07e6)) (q (w 0x2ba41d682a50152 0x2ba6582836b0f7e 0xe841d382b30479 0x1732584c3ed07e6) (w 0xc5a585c1cf083a 0x137c2824b1383ea 0x25ee4bd85049633 0xd72592c3a10479))))))) (q (q (q (q (q (q (w 0xeac18b4b27827e 0x4fc0b04b5f8da2 0x2dce311870c96cb 0x1ef25bbc0550b99) (w 0x1ae439543e187c2 0x2e6e36082f496f7 0x1caa5d6c6c105f1 0x124404f4bb184e6)) (q (w 0x1dc63b880069767 0xc6a5dac24f0b5d 0x2a40c24bb783ee 0x2eee05280ce9773) (w 0xe121dac3bb0769 0x71c17c4bbd846e 0x2f0613c8316977f 0x1b4437683bb0e56))) (q (q (w 0x269413a831a9787 0x28d438e4bc5859e 0x2f262c885b8978f 0xbe25e5c6d31625) (w 0xe2c18a4b7996f2 0x18fc33c4bcd839e 0xa5414988b6979f 0x2006401880097a3)) (q (w 0xed44d243c7878e 0x2f5601c816697a7 0x2bd2160c24b0581 0xa4c45c4af5978a) (w 0x2f4e3688bd297af 0x2f661d586d11349 0x2b2a5edc0ab096d 0x1caa5e1c2cf1786)))) (q (q (q (w 0xeb41f84bdd962e 0x16c18b4bdf831e 0x2f8e412871c97c3 0x16a242cc88710b1) (w 0x2c5a443c6250816 0xd8c11e4be584e6 0x8dc1c34be786e6 0x1af43954387845e)) (q (w 0x2a9655289a897d3 0x1cc4396865b162d 0xc141c5872c97d7 0xfca5f6c6a70dbe) (w 0x16ba5f7c36b0566 0x2fce3858bf18d72 0x2c5c11e83b70e59 0x1cbc358873097eb))) (q (q (w 0x1cc601d89b48e5f 0x7f205ac0570169 0x68416c41fd833e 0x1be630486f885b3) (w 0x10d2335c6050cd5 0x1814333443587fe 0x165620185948ccf 0x106a219c3ff0865)) (q (w 0x67c0fc441b87fa 0x7fe0cf81fe83f3 0x19a20fdc19f03f5 0x180c31b46698c0a) (w 0x18e630186388c6f 0x72a31dc6030c75 0x6740e441cb833a 0x7360ce81cc8393))))) (q (q (q (q (w 0xcea4dac6cd1709 0xc845ec433b8d9a 0x18163028976970b 0x187a310c5fd0c41) (w 0x17f430e461f8bfa 0x7860cd81e08c3b 0x78a0f2c19b03c9 0xfdc212419b8336)) (q (w 0x10962ff864e83c7 0x1942203c3f5080d 0x17fc326464f8bfe 0x6d60cc81b48c9b) (w 0x2a1a328c11d14b9 0xccc544497780ee 0x226e192889a94bb 0x2c3a543c6d31695))) (q (q (w 0x180c56442338466 0x14be086852e8c07 0x2c1211dc23b121d 0x1b4456f490f831a) (w 0x192e2ff864a9513 0x1eb2564c18d15d1 0x1dbc00341998332 0x1d9e3b380068edf)) (q (w 0x35a003c76d000d 0x1f1411640d78f1e 0x1e3e3e3822c8edb 0x115a116c7cb0459) (w 0x205422b47ad9026 0x1f1e40c84568f8b 0x115a3e5c81b08ad 0x20c42984457903a)))) (q (q (q (w 0x204e43e86ae8a63 0x1aba40ac8830d5d 0x21fc35748199102 0x14c644e85308d5f) (w 0x204a06bc89101ad 0x21d43c548139122 0x1e6e422879a8f17 0x1e323d5c8030f55)) (q (w 0x22243b6478d9006 0x1eb644487ac8edb 0x1e3a3b3c88b0ecd 0x222c3e2478f9116) (w 0x1e0e44287828f8b 0x1ed23d7c8850f5d 0x221440347b5910a 0x201e442880c9007))) (q (q (w 0x8b2003c867000d 0x219c3e3422d90ce 0x1e2641c87888f8f 0x20223d0c8390f41) (w 0x20e440748099072 0x203e41c8836901b 0x1f2a3b7c8390edd 0x1fd43d147cb9072)) (q (w 0x1e1e3fa87868f47 0x6a230c4610035 0xff400d44018802 0xffe1ff801a87fb) (w 0x6a201c4030035 0x119c00d445b88b6 0x1fd64a6801a88cf 0x6a40dc9570035)))))) (q (q (q (q (q (w 0x246400d481d929e 0x6e46c801a9063 0x11a200cc01908d1 0x3c234483791e6) (w 0x5600a8468801f 0x1652234c8ff106d 0x68c20145958346 0x194619386508807)) (q (w 0x206a3fac8f70fe9 0x23e440e481b920e 0x20c64768830903b 0xc5200dc8d10035) (w 0x6b428e4837950e 0x6b452f82de8a3b 0xb241638ac49073 0x29944d68838908b))) (q (q (w 0x5400c89549073 0x166a433c995001e 0x142416f4875935a 0x224c5aa884d10fb) (w 0x6b430686ff1132 0x220636985cc90ff 0x1fac182488383de 0x9643874885914e)) (q (w 0x732445c6371113 0x17944bb82210496 0xe1417b489183e2 0x227635e86f516f2) (w 0xbe246cc3b514b1 0x222c38548f3837a 0x194c0f785c89117 0x2466567867e91ff)))) (q (q (q (w 0x253603684c3041a 0x25324a7c24d17c9 0x213c2cd494d852e 0xb7c35189578fb6) (w 0x25de30681ad10fe 0xb7a52fc55f0e25 0xac45924a8794e2 0x2b3e1f983ed054a)) (q (w 0x13ea56fc3a707e1 0x1a9c4bb4ae9880a 0xf417a487f90fe 0x8ee11d82d112ef) (w 0x1eb40d78805080d 0x151425d859b0b32 0x1c0c33f86a30dc6 0x26b44df887310aa))) (q (q (w 0x18341e587f90ffa 0x1a8c37e4b05852a 0x2c3e4d689bf0b36 0x1234592c2550c6d) (w 0x1c3438782f51697 0x298a5ecc6b10d6e 0x298e389870f049e 0x2b160e981d91589)) (q (w 0x72a5f2c6ed0e59 0xbd417b803d04aa 0x2fde389870f0d7a 0x8ee168823b05ed) (w 0x2fe615882a50479 0x29f25fdc1051669 0x12fc22b4a7d8ad2 0x183c33b4bfd8976))))) (q (q (q (q (w 0x3006075813097ff 0x2c9a601c1d71791 0x17fc33c4c0585a2 0x1e7443c4c078bfa) (w 0x302e03989549813 0x2fe445c4c0d80f6 0x1882607c905132a 0xc12310c7cb10c2)) (q (w 0x304e0828c11859a 0x24da2b4c5690b0d 0x2d3260ac3a90762 0x123431b4c178642) (w 0x1c3a60dc70d1833 0x1c3c84c1d8de2 0x15a62a185688f23 0x22be457818911ad))) (q (q (w 0x259a46bc3b10e5d 0x12343874c1f8a1a 0x12342a788669843 0x308e3768a310e1e) (w 0x1dba612cc1f12e9 0x18fc2db4c2781ce 0x1ec0684c298b22 0x1cec5f24c2b8116)) (q (w 0x2eee0398bba985b 0x31a617c3b107dd 0xc8418c4c318122 0x30d625f858c9867) (w 0x274a5fdc10917f5 0x211c41d87eb13ba 0x30de306859893a7 0x17f430086ff132d)))) (q (q (q (w 0x30e63708854932f 0x1bf261dc38b07dd 0x1b943804c3d8c02 0x30ac5dd8954987f) (w 0x310e28689749883 0x311613182650e31 0x311e13182650e39 0xd0a624c73b1461)) (q (w 0x312e17e82fb059e 0x207a617c743185d 0x202a3d6c4c70f5a 0xac626c4070ee2) (w 0xc8417b4c4f87ea 0xef45f24c51859e 0xfac1b58bea98a7 0x31563a183210756))) (q (q (w 0x30ba61ec5fd1879 0x2d7437e4c57831a 0x3c262cc61908da 0x1342dd40f18f22) (w 0x9941308bc8809b 0x127425085b68f23 0x316e1b78c508943 0x101a026c04b0099)) (q (w 0x16442cc4c5d88da 0x31861b78a3098bf 0x115622a8451098d 0x1532631c3ab07d5) (w 0x1f1c59a883501ce 0x18ac1d64c65902e 0xbec35e870e98cf 0x18042ff871698d3))))))))) (q (q (q (q (q (q (q (q (w 0xe3c374871a98d7 0x31be329872e98db 0x1c2a638c58f0b35 0x126c38b4c738c16) (w 0x1bfa63ac56f0b16 0xb3c6194c7796ba 0x31e606a80f09867 0x2e5a63dc03f07f9)) (q (w 0xa41044b9780ce 0x31fe122870298fb 0x1cb439986530ec1 0x6bc035820c9903) (w 0x1b5636a8c329907 0x32163cc87650415 0x321e0988b8b0419 0x1c6a644c6a318e9))) (q (q (w 0x67463d4c8b8716 0x3236374871898f7 0x323e1bc862b1461 0x22ee454855f1175) (w 0xfba503c737140d 0xec40c58beb0566 0x218430e4c918e86 0x21ac326461d8f96)) (q (w 0xfbc63386a08c9b 0xa0c14587cc90c3 0x195c0fa85c890d7 0x324e39b8c8e98cf) (w 0xeac62a82b317d5 0xfaa62ac7430da2 0x1c6a64ac3210752 0x310264bc7f713ba)))) (q (q (q (w 0x1fc41cf4c418312 0x326e2ee89669933 0x32761e48ab10415 0xf1264fc6b90e65) (w 0x31b45254c97992e 0x1e5c3fd83c498db 0x2f1e5e383c89943 0xc12651c6f10e21)) (q (w 0x2df64dc89dd16fa 0x2faa652c79d025d 0x2f72653c743074a 0x1d0c15982a7074a) (w 0x16745ba820897bb 0xdb407e8c509953 0x32b62ad88669957 0x16624ddc9bb0611))) (q (q (w 0x11b437e8caf911e 0x6341f74cb18c32 0x6344304cb3857a 0x21863a782bd09aa) (w 0x1644601849f0b75 0x194c28f4cb583ae 0x1d0c3298bdd0bba 0x32e631e8716996f)) (q (w 0x32ee068816f0195 0x17342e382790479 0x1c3c31586b90de2 0x133c4334cbd8e26) (w 0x1bc43864cbf8992 0x330e2878c249983 0xc945a6889b0395 0x331e32b85ce998b))))) (q (q (q (q (w 0x8f4565862b0e19 0x332e3708b109993 0x1722666c01518f5 0x1cf432987290d72) (w 0x1ae42e34ccf8bb6 0x333c32980950e52 0x217a667c73d0bb6 0x15245554cd18fd6)) (q (w 0x25be4b783c49557 0x1672669ca410f71 0x28942c34b7596ea 0x335e3b2820899ab) (w 0x4ba66cc7351461 0x336e1058b8b9716 0x73c3cb8b1b0635 0x2c6e1e48c9d0ff6))) (q (q (w 0x1cca64ec60d0cfd 0x9ec3df4cdd895a 0x6344878ac90e7e 0x2b26260858c8e7f) (w 0x8f266fc5490b0d 0xbd2670c2b3054e 0xe92671c1a1033a 0x20fc2c54c8f991e)) (q (w 0x2532673c13119cb 0x3fc00d4ce9834a 0xdb417e4ceb81fa 0x258c39f88b099db) (w 0x26e4182496391ee 0xf143538cef8fee 0x1b7c37e4cf19556 0x2d8e5b183ca99e7)))) (q (q (q (w 0x28141e54cf58c2a 0x33ae07b8cea99ef 0x7e25bec39316f9 0x33e62e685c704f2) (w 0xf222cac6070b29 0x181e1c98b7d0fee 0xbda67dc1d70fc1 0x9ec333497792ee)) (q (w 0x30866108cd899fb 0x2a2e3708a8b0791 0x1c5a67fc5350df1 0x1c5a506c587141a) (w 0x24c0b34d018dc2 0x18a42ad89da9a07 0x341e05480cc9a0b 0x342632d83bf0e55))) (q (q (w 0x33161928bc31989 0xbda589c3b91625 0x2562685c0fd16c2 0x27246124cc39986) (w 0x1c3412a8b809a1b 0x1cd43768bc3198a 0x1e441e44cc5864a 0x3446244841a9a1f)) (q (w 0x16da250c4a10b15 0x7741814425884a 0x77c18341dd8722 0x2d643b78bfb0607) (w 0x125c2db4bfb8f9a 0x332250c4a10936 0x1a6a689c0cf005e 0xa3c1e54d158ca6)))))) (q (q (q (q (q (w 0x194c2ee85c69a2f 0x23fe2ef88fe9a33 0x1c542e3830d0b91 0x15244e2430d8d8e) (w 0x34762d384fa9a37 0x334067802f013d 0x18fc37089e29a3f 0x3486255843493c7)) (q (w 0x1c2a691c6d11745 0x338456f4d258c46 0x2b7e584836317ce 0x10ca5dbc6d3176d) (w 0x194c5ee4d278946 0x14c5bb4d298d9e 0x34ae31286a096ef 0x1c0a696c6a50a05))) (q (q (w 0x140a657c60d195e 0x1662505c5871416 0x1a1c6244d2f8c16 0x2e8c32d8be707d6) (w 0x9e42e281fa9a63 0x1cec5d14d3380be 0x2b7e3a78ade9a6b 0x2da269bc4c30cfd)) (q (w 0x1c7269cc2990986 0x2d9c2c64d3b8c7e 0x2fbc1d283ec9a7b 0x350644787029a7f) (w 0x2c446a1c6a51415 0x27064e087029a8b 0x351e17c8b790395 0x13ea6a4c09101a1)))) (q (q (q (w 0x70c2d54d4b89ce 0x1b2436e4d4d8c4e 0x35462ed86dc9a9f 0x2542e44d538d92) (w 0x164c2d540958b8e 0x355e2f386dc9aab 0x164c2d44d598e7a 0x9ec5e04d5b8baa)) (q (w 0x35760fb884a9783 0xb3c3668be11369 0x357e3a38d5697c3 0x2d7a647cc8f1a61) (w 0x2fa60fa866117d2 0x280a6b0c05b03f5 0x161a6b1c3750abe 0x164c04a4af395e6))) (q (q (w 0x1b726b2c6c90baa 0x1c5a6b3c6c90baa 0x28542db4d698c8a 0x27b46af4d6b8a0e) (w 0x164461b49ed8c46 0x35b63d78816986f 0x19da50aca150b75 0x35be31f87c91486)) (q (w 0xfb4397827306c1 0x35c6490818b0762 0xfa26b9c6c717c9 0x1cb26bac18d17f2) (w 0x29ec38f4d778e82 0x9bc0fd471f936e 0x35ee2c8859a9af3 0x5ee0b9817b02bd))))) (q (q (q (q (w 0x159c6bec4e11415 0xf2a6c0c5411aff 0x4342824c7f98fe 0x36162c986c49b07) (w 0xbf417b82d318f5 0x3626076812a9b0f 0x27526c3cd8709f5 0x1c626c5c56d0726)) (q (w 0x227c44683c30f4a 0xb14409887b0ff2 0xe4c37083fb07f2 0x36363a58a568f4b) (w 0x171a6c7c65b0e5d 0x1b3c32f8d91884e 0x1b3c32987289b27 0xfec1fa8af09b2b))) (q (q (w 0x365e12a81c887f7 0x1c3a6ccc3750e25 0x15f43974d9b86ea 0x157c3884d9d8cb2) (w 0x36861b9870c9b3f 0x6d26d1c6310dda 0xd6c42947af8f5e 0x36963768d0886b7)) (q (w 0xbda6d3cb5510a5 0x1cd46b94da9866a 0x1f6c427859c9ae7 0xfee4d683fa9b57) (w 0xf22677ccef0789 0x1b845194dad8526 0x206641688189b5f 0x19da6d8c6230b55)))) (q (q (q (w 0x7224d7c599135e 0x33f43964db38c66 0x4340974cfd8e52 0x36de16282e09b6b) (w 0x33026dcc0e505c1 0x96c31c4cc18c46 0x36f62c985ac9b77 0x36fe25284a70e5d)) (q (w 0x370616283930609 0x96431c4dc3821a 0x371e4db85009b8b 0x3426e4ca0f0e39) (w 0x252a6e5c4d30126 0xcd436e4dcd8a2e 0x3746264869e9b9f 0x254a6d2c7371b49))) (q (q (w 0x365c2d44dcd9b9a 0x375635f8dd38b5a 0xf2a6ebc1ef0441 0x376e14a8dd99002) (w 0x1c2a6eec3bd063d 0x377e37686230e6e 0x276a6f0c7470db9 0xc6a6f1c5550e72)) (q (w 0xb0c1704de583de 0x37a62ed8de09bcf 0x269a6f5c2530391 0x1b446ee49a78da2) (w 0xc8c0df8ae49bbb 0x37be27c85ac9bdb 0x73c31e8ad71bb9 0xc1a56bc5bb0b6e))))))) (q (q (q (q (q (q (w 0xedc6024df193ae 0x8f458b8b61180b 0x19a26f9c2b50552 0xb4417a4df584e6) (w 0xa7c51f4df7837e 0x195c1518698947f 0xc5a6fcc71306d2 0x149c22b4dfb8da6)) (q (w 0x1b4c57b4dfd88f2 0x194c36785ce95ef 0x380601f81c89bff 0x16ac701c5a904a2) (w 0x291438586b91c0b 0x782703c7470c46 0x16de2db85bb04d2 0x2f6a704c5931105))) (q (q (w 0x3f417c4bdb8996 0x2832705c2cf064a 0x1d3c3894e0d8dc2 0xda46514e0f86ea) (w 0x3dc3b94ca3847a 0xed46914e1189d2 0x4344eb83049a47 0x8f2709c9b71372)) (q (w 0x1c3c3858259069e 0x211642282e09c2b 0x87a551c6e11545 0x385e03c81b9055a) (w 0x199a704c5d91c11 0x78a70cc27d096a 0x15b45464e1b892e 0x23d270fc3931c3b)))) (q (q (q (w 0x152458848f58a2e 0x3286650812a9c43 0x240a479c0ff11e5 0x1b4c58948f591ea) (w 0x79c1dc83149207 0xc8c16788f29627 0x388e2b2850291e7 0x140a4c0c1f51301)) (q (w 0x1b40984a2f945e 0x389e36182f89c4b 0x38a632986cf1745 0x1c625f1cbe30b71) (w 0x1cf436e4e2b8fca 0x1eea717c5f51c5b 0x15b43e44e3190ea 0x15b438b4e338dc2))) (q (q (w 0x1d046e74e358dc2 0x38e62a4858c9c6f 0x37da663c1eb198d 0x28e271dc33306be) (w 0x34fc5f787bf074a 0x34fe25684329473 0x103427d4e3d8b92 0x374632c8dd09c7f)) (q (w 0xc5a720c6530619 0x96c31b4e4385aa 0x356a723c4911c8b 0x1aec27d4e4989ea) (w 0x393651687e29c97 0x1ef2727c65b17cd 0x11bc2a64e518542 0x125c3528ae69ca7))))) (q (q (q (q (w 0x1b4c4c04e5598ea 0x395e16a8b269303 0x34d272cc4b90b15 0x28ba72dc6d10756) (w 0x3542569c50715a6 0x176c7204d518e7a 0x299e1ba8a669c83 0x36ea412c8250f91)) (q (w 0xc945f04dbb8922 0x368e39d8da297c3 0x38da714c7371c51 0x1b3c6a84e378d8e) (w 0x299e3a78a669aa3 0x333a62bc2bd18ad 0x1b2404a4ccf8d9e 0x23fe36788fe812b))) (q (q (w 0x27b26bbc6c71aed 0x17f46fe49ed8e8e 0x331e2ef8cc69bfb 0x308244ec6ed1139) (w 0x244484c218dda 0x18862fe86209123 0x32c265bc6cf196d 0x1d0c51c4cb188de)) (q (w 0x2fa63698be89473 0x320267ac29119e9 0x1d0c6474c818d9e 0x34c639d8d30991f) (w 0x136a6fcc5df1bf1 0x173a26dc4dd08b2 0x356226ec5cb0d66 0x1cd461045cb8d8e)))) (q (q (q (w 0x224603b88908b9f 0x2fa222fc45f196d 0x179c7034be98776 0x31662378c589843) (w 0x32de48980811171 0x3566489807712a9 0x309a578c59115e1 0x3472613c8f501d6)) (q (w 0x1c3c3898c690d76 0x347607e837b0abe 0x1974666c0191999 0x86410a84430d3e) (w 0x12240e586370836 0x13ec17b823d007e 0x1bc4377819d04aa 0x1c4c30486bb0d7a))) (q (q (w 0x3f41bd8a6118d2 0x22cc46142158abe 0x182672381668433 0x2d5416f4a618e26) (w 0x334c1034c69858a 0x300c0eb879104da 0x13406a876e8f23 0xb8c2ce83070056)) (q (w 0x1ee453289ad1372 0x16446e682c50f76 0x1ee647a81d7035a 0x166c0128477080d) (w 0x82463488530b3a 0x75c3e688090f72 0x6b416287910b22 0x1e4647a8c030bfe)))))) (q (q (q (q (q (w 0x139637584e51029 0x1bae40b8803080d 0x139462647b988ee 0x11dc12287910f72) (w 0x31a4429859d0b36 0x300c2ff8cb51b9a 0x16ec1048049040e 0x139647a859103ae)) (q (w 0x8223c8c1b305c5 0x2b023dcc1d900ce 0xcbc36e48098e72 0x195404a48158d9a) (w 0x31a62fa8de0989b 0xbda65ac4890e25 0x37c2669cbf709ee 0x1412703c9b9136e))) (q (q (w 0x205272ec4e3020e 0x36ac1714e5f8bea 0x314e3688c529b57 0x1bb4730c6d10d89) (w 0x18ac1bc87129cc7 0x4bc06a8c4e9ccb 0x140a733c8f50262 0x7b41104e69820e)) (q (w 0x10dc27d407580ea 0xc1a736c97f1cd7 0x193a737c10f059a 0x123c04e464f84d2) (w 0x219a04ec4f50082 0x1ccc738c57d0af2 0x39d633084dc9ce7 0x215273bc6610e65)))) (q (q (q (w 0x35046bd4ae395c6 0x278e30689e29a83 0x2b0273cc4c312c9 0xc9c18a4e7b8e6a) (w 0x9a433e4e7d8752 0x1a946b4426184c2 0x14764d6851c84d3 0x1c5a507ca0f0f91)) (q (w 0x78a6b4c6e70ae2 0xf1c44c48119022 0x39fe35f84fa878f 0x3a062c5846f0b0d) (w 0x192a5a2c8f51689 0x23d4562464b91ea 0x1d8e47a8762958b 0x1d9a003c8f5000d))) (q (q (w 0x23d43b8476791ea 0x2cd647a8b348ee3 0x1f323b7c8f50edd 0x23d43e747cd91ea) (w 0x2d6647a8b588f9f 0x1e3a3b6c8f50ed9 0x23d4116478f91ea 0x31b647a8c6c845b)) (q (w 0x21aa525c8f51495 0x23d4627486b91ea 0x319647a8c64989f 0x31e2078c8f501e1) (w 0x23d45fd4c7991ea 0x211647a884497f7 0x232a47ac1ed0445 0x3a0422b48cb8a36))))) (q (q (q (q (w 0x1dbc3db819a9d07 0x20d63e388349d0b 0x28a416f4e879ca6 0x3a263b787cc9453) (w 0x3a2e3d6828f1495 0x22fc46786cd1bc1 0x3a364e5831a919f 0x164c0f785d90b91)) (q (w 0x1a6c25a80ca9d1f 0x187a748c62b04a6 0x1644578859b08ee 0x92c34d461f835a) (w 0x18fc5f14e9384aa 0x1d8c3bf4be38b22 0x1dbc3d84e9580de 0x1ed40f047b1836a))) (q (q (w 0x1b1c73d4e9796b2 0x3a662b6871c9cf7 0x21aa74dc77108ad 0x3a761e283cb071a) (w 0x29ec18386ab0b71 0x38ac5774e9f8fd6 0x5940b681669c57 0x121e2438cb482db)) (q (w 0x34d265ac1ad05c5 0xcc10e4e4f9c9e 0x1af43854ea18446 0x96c12c81669d47) (w 0x2d460cf8b509d4b 0xb7c17080290f61 0x3a9e0e285b08f63 0x3aa6117823706fd)))) (q (q (q (w 0x2d32116c22d1931 0x159c40b4c998646 0x79c57f4eab8ad6 0x1cca57fc31511b2) (w 0x1b4c6f24ead876a 0x3abe07f84fa9bcb 0x3ac635c86c106b9 0x3ace162810d0609)) (q (w 0x10ca75ac6d31d1d 0x2afc4ca4eb780aa 0x172402f85c6932b 0x205c40381e2957f) (w 0x2bbe0eb8aee9d73 0x292a75dc6e11399 0x28ac43b4ebd8c2a 0x1d04363872a90ef))) (q (q (w 0x4740fd83169457 0x1eec5328ae09d7f 0x358418c4ec1835a 0xd6c2cd4d61862e) (w 0xb3c75f8c3286b7 0x3b0e367872a9d7f 0x141a762c10d1c0d 0x1b41054ec7821a)) (q (w 0x3b2e3b88dfc9d93 0x2e3a408c7711021 0x17445c7c31f083a 0x1ab46c14ecd8da6) (w 0x38042d44ecf860e 0x138c4094ed18b56 0x22c20c80409da7 0x3b5e08785029dab)))))))) (q (q (q (q (q (q (q (w 0x36e269ac6cf1a69 0x4343034db98d5a 0x362c28346078ada 0x277452d4ed98ada) (w 0xdc0b04a5b936e 0x40c18f403782c6 0x4444bd4edb8716 0x190c525497b8846)) (q (w 0x2bf411c8bc89dbb 0x3b7e54b8eb28473 0x1c72770c7930255 0xe4c6c589d7110a) (w 0x1ec2771c56d021a 0x2bbc170830501aa 0x2cb442a81df058a 0x2d543f586e11602))) (q (q (w 0x3aec44f89bf114e 0x16d456140d58726 0x15b46c58ed913ae 0x2c0608683931dc6) (w 0xf2a75dc5410c95 0x183c5254cd599aa 0x275c4424ed98c22 0x4346d7888593aa)) (q (w 0x6b416f4daf8726 0x3b9e0748bfa9dcb 0x3afa763c56d1d8d 0xb1c16f4ebf8642) (w 0x15bc32487169dd3 0x3bae3b7886a8adf 0x832776c86b0795 0x38a777c1a90516)))) (q (q (q (w 0x38e27482d70232 0x1dba646c38f1919 0x37c2778c13100d6 0x2ff2779c10d03ae) (w 0x3bd62c3858b0a82 0x3bde083810b0ee1 0x1bfa77cc06b1669 0x3bf65258efb8dca)) (q (w 0x269277fc4bb1495 0x1b843e449a58646 0x3c0e5fe858a9e03 0x3b3a782c08701a1) (w 0x3b3e0868049008e 0x3c1e1ca838f0f99 0x3662784ca951399 0x16c22acc7510ab2))) (q (q (w 0x59a21cc4410872 0x1a8c2dc44418076 0x3c3631f87c91e17 0x3c3e2c684710e05) (w 0x2cd2564c5451591 0x77c4bd4f118222 0x99c13685b892f7 0x124027820a9e27)) (q (w 0x108c2824f1583c6 0x21ea78bcef70ee2 0x127c680487b8a56 0x10d278cc5730a02) (w 0x113c06784af014a 0x3c7630d86fe9e37 0x82278fc06d0419 0x1fb41ce4f21809e))))) (q (q (q (q (w 0x1c4436f87169e47 0x3c9e1458b589e4b 0x2faa794c13f02fd 0xb9a648cc9106e2) (w 0x2f3469d4f2b8362 0x7dc2e64bcd9e1a 0x1c3c57d83ec9e5b 0x1b7c645831895f7)) (q (w 0x8463e4f2f8d62 0x84014820c98fb 0x3cce2ee8dfe9e63 0x3cd624b849f0ced) (w 0x66279bc1a705cd 0x6660d682c5034e 0xc7a79cc0a500c1 0xdd44924f3b8da2))) (q (q (w 0x23c41da4f3d91aa 0x2d62478c9950756 0x3cea79fc28d050a 0x17a42d848f191e2) (w 0x9ac0514f418c46 0x9ae1a481528147 0x2fac560834f1499 0x16a40ce82510d66)) (q (w 0x2dcc31185e91e82 0x1cca526c9950dda 0x3c827a1c185096a 0x1141044f218092) (w 0x11679085050096 0x16bc025c0391bd5 0x1b441d58c2c9bd7 0x6840cf83169e43)))) (q (q (q (w 0x1b441d5872c9e8b 0x3d2635c85a89e8f 0x202636786611011 0x30427a5c5d30b51) (w 0x18c40e44c11821e 0x3d3e0eb81e29e9b 0xe927a5c5931e95 0x265411e43a5932a)) (q (w 0xeb64ca83ac847b 0x20da56ec99515b9 0x265457a4837932a 0x24864ca892095eb) (w 0xda259ec9951679 0x26545b04369932a 0x2b1e4ca8ac696c3 0xd823dfc9950f7d))) (q (q (w 0x26544b84361932a 0x29564ca8a5492e3 0xed254ec9951539 0x265458443b5932a) (w 0x243e4ca890e9613 0x2f9a5efc99517bd 0x26545654be7932a 0x2fd64ca8bf49597)) (q (w 0x2f4a5e1c9951785 0x265446c4bd3932a 0x3e4ca800e91b3 0x298a567c995159d) (w 0x26545fc4a63932a 0x564ca801497f3 0x218200cc9950031 0x265465e4861932a)))))) (q (q (q (q (q (w 0x2f764ca8bdc997b 0x329a664c9951991 0x26546854ca7932a 0x323e4ca8c8e9a17) (w 0x1cfa698c9951a61 0x2654670473f932a 0x33164ca8cc499c3 0x34a251cc9951471)) (q (w 0x265456f4d29932a 0x2a0e4ca8a8295bf 0x35c26bac9951ae9 0x265470a4d71932a) (w 0x348e4ca8d229c2b 0x37e251fc995147d 0x26546f94df9932a 0x328e4ca8ca29be7))) (q (q (w 0x3ab2666c9951999 0x26545a84ead932a 0x393e4ca8e4e96a3 0x20c24cac99515fd) (w 0x47418a4831801e 0x3d4614a867e95ff 0x18da7a9c3910f99 0x3d5638884911d4a)) (q (w 0x206a7abc167140e 0x3d540b3481b8032 0xdec3768f569eab 0x6340c588a89eaf) (w 0x18f434f48a9915e 0x6400a8830915f 0x6ec31385aa9063 0x189c2d84f598bd6)))) (q (q (q (w 0x26527adc5eb0376 0x34245fa4995877a 0x3d7e1df8d8e9ebb 0xefc11e4f619596) (w 0xb4452787329ec7 0x1342db4f658d7a 0x16de0248504809b 0x36f27b3c6a705bd)) (q (w 0x5440d4dbd8bb2 0x3d9c380481b801e 0x6840ce82f89ed3 0x3db62c8859c9ed7) (w 0x29327b7c3bf0e5d 0x24c31b4a4d8e6e 0x3dc60b387110122 0x39de36783bf1ced))) (q (q (w 0x281a7b9c63d0e5d 0x31a7b0c7371ec2 0x1940974f758152 0xa8c157823c9eef) (w 0x24409f823c9ef3 0x3dee1b4816702c2 0x8f264cc1bf1931 0x1ca27bec3b90766)) (q (w 0x3dfe21a84ab095a 0x1827c0c9b71345 0x6a7c1c1e9015e 0x6e0078019002a) (w 0x113a7c2cacb0e1d 0x305452c4f878906 0xf0a297c1030a5e 0xb5c6f24c158512))))) (q (q (q (q (w 0x194c15786989f13 0xe8411e4f8b8bbe 0x3e3e321867c9f1b 0x17946f286c11105) (w 0x66e133819a9f23 0x88a7c9ce6f1822 0x28fc1124f799ef2 0x38ee0df8e3b0be2)) (q (w 0x2f7a7cac2ab0759 0x2f7e1b98363147e 0x20727c6c3a71f19 0x3a3a40ec119023a) (w 0x3a3e3698e090c0a 0x3de27cbcef70a09 0x3e446f2843f05aa 0xb7a7bcc5f703de))) (q (q (w 0x2cfc11e4247848e 0x31141e14f919efa 0x6846f288fc988b 0x17ac3118f489f33) (w 0x132433545eb9a4a 0x3e7667083ee9f37 0x3e7e08e811912a9 0x178c71ece3d0b99)) (q (w 0x3e8e30285c89f43 0x16c47d2cdbb0081 0x19f65b3867c9f4f 0x60a7d4c10b0edd) (w 0x22947864fab9c32 0x3eb6415882d10b6 0x3de47d7ceb70445 0x1814256823d055e)))) (q (q (q (w 0x178c4e5888304f6 0xc6c16a86c1062a 0x8fc5254f798d9a 0x3ece2f18d4e9f63) (w 0x4827dac1bb170d 0x195c2e44fb780a2 0x8f458b8c049f73 0x285650a8d82980b)) (q (w 0x3eee15181e90445 0x22e27dec10d0255 0x18fc54a4fbf819e 0x3f0e318823c9f83) (w 0x37dc5cd8b870479 0x884112826f1596 0x2d765ae877c970f 0x37de2f186610619))) (q (q (w 0x18e24bdc97b0ee1 0x3aaa7e2c5ab0912 0x200443c4fc7966a 0x173c31b8cd89f93) (w 0x6fc53c8b869f97 0x7ac150821c970f 0x1b1c39a8a769f9b 0xb440db823c9f9f)) (q (w 0x2d847e8c2f705fa 0x3f5620f8b469fa7 0x1b727ebc56b0976 0x36363a58d8d0d62) (w 0x35da75ec6131d79 0x19644334d778762 0x3f6e33287329fb3 0x1b0c5b588670afa))))))) (q (q (q (q (q (q (w 0x22942e04fdd8d6e 0x1404415882d10b6 0x170620f85730c92 0x1e527efc1ed12a9) (w 0x102c2d8487590ea 0x1b1c7174fe18c4a 0xdc432d8b3c9c5f 0xe546224fe386c2)) (q (w 0x3f9620e8500988b 0x35aa7f3c63d09b9 0x115a7f4c573083e 0x38643994feb9dee) (w 0x10442d84fed830a 0x3e947f7c5f10382 0x3e827d2c1c10822 0x1acc2d64ff183de))) (q (q (w 0xc5439289ca9fe7 0xf2a7fac1ef1bca 0x3fe62c68ff7944a 0xffa7fdcb6f0255) (w 0x178c7fa4ffd923e 0x40062ec8dd69fff 0x2f32801c4c30b19 0x20ac416885b114a)) (q (w 0x28fc1eb8e429057 0x2cfe1db8b3e87af 0x1a82721c3b9063d 0x1b347f85005899e) (w 0x401e2f788149fe3 0x872804c7b51d55 0x7320cec19d033e 0x1b247d0500b9d42)))) (q (q (q (w 0x220c21f82229f43 0x107c74d500d83de 0x1b042e8500f8846 0x404e3028882a023) (w 0x33a7f3c41d1fcd 0xa8411e50158156 0x15b44be5017855a 0x1bec4a28a130ea2)) (q (w 0x209c2db812ca033 0x24d22dbc10b0f2a 0x28cc31e898b1d6a 0x28ce3738d690f92) (w 0x406e0ef84231719 0x34da80ec36914c1 0xe347a94d378532 0x19841df8ba29ea7))) (q (q (w 0x3ee411e501f8d9e 0x3df418f86c105aa 0x3d2438550218da6 0x267a7a4c62f0816) (w 0x408e2b2856d18a6 0x130c14c867d1651 0x331c1b48cbca04b 0x409e1b4870e997b)) (q (w 0x162a814c189018d 0xfb25b3c67716ce 0x32e404a4f959f2a 0x2f7c7ca83f2a057) (w 0x29ec272418f831e 0x6660d5819897bf 0x406a57ccaf90a05 0x9c453141118222))))) (q (q (q (q (w 0x406e41685009f2b 0x230c46485e11a9d 0x73c20e8b8ca05b 0x572817c5c90b8e) (w 0x40c5e650318072 0x26dc53d89dd0a06 0x249c2f6892aa067 0x21243e18bde9257)) (q (w 0x16440d6859b10a6 0x368c1d24bdf858a 0x1a263448bdca06b 0x1bb439584b117c9) (w 0x34fe69f8cf8a06f 0xac43788c1b14c5 0x306e1f78bf9054a 0x40e6594883f1c49))) (q (q (w 0x22be15e84d5115d 0x2b3c1f8836317f1 0x13721b1c3a9031a 0x664171503b8caa) (w 0x40f631583a48333 0x5a60b3816902c9 0x1c341f5862b0759 0x410612881c8a07f)) (q (w 0x32fc67086550d3d 0x241437786f110ce 0x16ac2058e011b42 0x175c2c986230b52) (w 0x123429988669b43 0x19845f38a311406 0xe945f28d35206e 0x2aca501c9051b46)))) (q (q (q (w 0x3d342d64a3184fa 0x40f434c4d358b52 0x368e69486531c52 0x104620881c70b59) (w 0x380653c8a3f0445 0x3c327a6c6610b91 0x24d281eca7b13ba 0x3e8c2e650439f1a)) (q (w 0x368e2ee8da29f47 0x272c11e8a310b99 0x3102518c2d50616 0x4f404988670996) (w 0x41160b081670282 0x3e72823c6370e21 0x543fa4f9d875a 0x3d12824c019001e))) (q (q (w 0x2dbc173504b8752 0x33066608ce0a09b 0x3e2a81dc4272075 0x2d447a64f8b8c56) (w 0x2baa7a6c6cf047a 0x1ae46264aeb8816 0x1954234823c989b 0x1bbc37880950cae)) (q (w 0x413e314862b0d72 0x1c4c828c62b0479 0x1c3c35c86f118ce 0x41561db823ca0a7) (w 0x1a6264dc5db1935 0x1ef282bc62b049a 0x1b4c74650598552 0x50404c88669d1b)))))) (q (q (q (q (q (w 0x364282dc16102ce 0x2e241714d918caa 0x395e72b823ca0bb 0x348a744c2c71d11) (w 0x417e1b4837d0cb6 0x2e2232ec65d0d2d 0x39c46295061946a 0x1a063408d22a0c7)) (q (w 0x16ac221824b0d41 0x38145b944439da2 0x1d1c31186b10d66 0x110c2d44e058bce) (w 0x92c2d544438bce 0x154c38850659da2 0x73c7f345538dde 0x1a0631586809fcf))) (q (q (w 0x8f27b1c3b71ec5 0x419e35c86f118ce 0x3552834c41d1365 0x1b7c8154d558ba6) (w 0x1984691502b8d72 0x182c4ab82de9a47 0x199e3338ba292af 0x314a51bca371af5)) (q (w 0x3df441b506b8aca 0x3df43608a30a0db 0x12f42c54a31a0da 0x41c60368c86a0df) (w 0x41ce3dd88270089 0x395a7e1c6f11f85 0x395e38886311efa 0x41d631785610e15)))) (q (q (q (w 0x41de2bc857d2091 0x2bbc83cc7e51a75 0x3c0e3e78f02a0f7 0xda283ec067025d) (w 0x292a83fc70f203e 0x120c4455081858e 0x1c3c7e18712a107 0x40dc3334fc386d2)) (q (w 0x420e841870a8ccf 0x301a721c1f51c85 0x2602521cc6b1486 0x190476e4c078cc2) (w 0x421604984929dbb 0x18bc205856109a2 0x289e51383ca8ac3 0x2c32843c1a705bd))) (q (q (w 0x39c473b5061a0c2 0x390e3698e42a113 0x27745328b8905c1 0x2e261e187f70ff2) (w 0x40ea7f0c5e91fc1 0x11d4627503b8bba 0x1d61968074a117 0x319a6c6c3351b19)) (q (w 0x17746c84c678da6 0x3ab63688eac9b23 0x38ea408c3f71021 0x2d846024e3b8666) (w 0x3ffe1978ffe980b 0x3e927e9cf6b1fa5 0x1d0440a4fa580fe 0x3f466718fd0a11b))))) (q (q (q (q (w 0x417a827c5db209d 0x1a3c340505f8e6e 0x3dae7b58af48d03 0x3d9275cc3f71d71) (w 0xf941eb4f658d6e 0x40362f2900c87af 0x3b6275ec5fd1d79 0xfdc8074ed98bfa)) (q (w 0x3b762ff8edca01f 0x3a4204ec4f70139 0x1af47974e91856a 0x32461d88c909e5f) (w 0x3e4a297c2ff0a5d 0x6b42724f93800a 0x3f7635e8fdc89cb 0x41127f1c7431fc5))) (q (q (w 0x31ac5a250458312 0x32f62ef8cbc968b 0x111c2228fbb0c6d 0xb4411e84890836) (w 0x2412a81cb19c6 0x1b0c27d85a71b0e 0x157c17b86bd0e22 0x169e1bd80fd05fa)) (q (w 0x3d9210acd1d0429 0x1d440c74d1d8342 0x361e2668e90831f 0x14ba648c7431921) (w 0xefc7ee452f8e2a 0x3d961ba8fe29d23 0x37a272bc3691cad 0x247c6ae4de98d92)))) (q (q (q (w 0x2f944048e149fbb 0x33261db8cc89013 0x41427f1c2730479 0xda438787130de2) (w 0x423e214844ea0a3 0x139250bca1715dd 0x3e7a848ca7b0eca 0x1af418f50938116)) (q (w 0x3d7c82850958d62 0x191431f8810a12f 0x3df45dc8f90a133 0x3e460ea88109773) (w 0x38a22ddccd10b75 0x1cdc376901f1992 0x15f432f8bda9993 0x426e2158f3897b7))) (q (q (w 0x417284eca990f25 0x1fdc3fc89dd14ca 0x418683083c4a0bb 0x2e3284fc053089d) (w 0x28560868a150d56 0x42860978063089d 0x196432d846917e9 0x428e39a86c71582)) (q (w 0x3d7456585cf20ed 0x1cd436386ed1b4a 0xd9c11d50a59926 0x30147388f6e86cf) (w 0xefc7ed4f6f920a 0x197c1864fdb8afa 0x2732186c5930baa 0x384c3fb49cd9e16)))))))))) (q (q (q (q (q (q (w 0x3b3c0974f0b8792 0x26e44db8797214f 0x1f3a854c7f70ff6 0x3f42855c2910512) (w 0x415c38650ad9596 0x38a432983b50c56 0x173282bc6ed0e6e 0x1b0418c4fe59fca)) (q (w 0x380c6aa50af8d66 0x3e2c1da4d558b26 0x23fa701c7371c52 0x3ae247fce030346) (w 0xcb44ca4e03892e 0xc7c1c5871c9f17 0x173426e86c10c7a 0x2b9c281841d0206))) (q (q (w 0x15b436989b713ba 0x2b2c60e823ca163 0x640078402983b 0x1ae438750b3802a) (w 0x1b0416a8f4ca16b 0x42de0f783b51bf6 0x1ec2747c27b1d1d 0x145c4cf47b1844e)) (q (w 0x42ee2048866a173 0x162a85ec51712f9 0x3c1c511880d1c36 0x4184173823f0fba) (w 0x244c4c381ad20da 0x16cc4c983451246 0x1eb42c550bf8782 0x288c63a8e251d02)))) (q (q (q (w 0x1f543ee89dd0f36 0x261c0d690c185c6 0x430e4c989231226 0x3b6e1e28edb0255) (w 0x241481d8ba90b99 0x1774009819f0346 0x2b9c08190bea18b 0x29944db90730a06)) (q (w 0x261c0d682e70faa 0x15b428b89231226 0x1b4c86290572172 0x145c86150738bba) (w 0x1ab435283f909c2 0x42e44ff856d20e6 0x177436990c520ae 0x1b445c50738cda))) (q (q (w 0x41cc28890bca17f 0xb9c85887d4a0e7 0x430e2af905103ea 0x3a042c585691c05) (w 0x26dc51185b715ce 0xb9c3ea87dd14ca 0x15b42d990c311b6 0x138486045b792c2)) (q (w 0x6b42db86ad0d4a 0x252c486895d12c2 0x16de2b6866d1236 0x26ac38b8c751579) (w 0x211c4538e8118d6 0x25aa55ec3f90d4a 0x259a2dbd0570b6e 0x256a2dbc5b70e8e))))) (q (q (q (q (w 0x415e4b38e038a26 0x415a3a6c74d12f9 0x299417345b78b6e 0x16da861c1ad2183) (w 0x41cc47b90731936 0x37a22dbd0731186 0xf042db8935067a 0x266455089228b6f)) (q (w 0x41ce28b8913130e 0x40c4e8c9d10255 0x2b565fe8ad4a18b 0xb8a82ed05d0791) (w 0xb2408390c79ff6 0x432e63a8b44a193 0x1dbc7838a711e6d 0x19c2b690c920ba))) (q (q (w 0x41c4e84a7180d6 0x3c1c5c449d189c6 0x1ac53881a70ede 0x15b44e8829500ce) (w 0x26c64d8812a9713 0x3cac17381b31089 0x386c2948500a0bb 0x140a70dc80d0f96)) (q (w 0x1f2c70d85290216 0x433678390609c37 0x296a28eca650a39 0xf245e387f72132) (w 0x16dc8394a5b8ada 0x2a86550895ca0e7 0x3c1c1e250cf92ca 0x246c867890ca1a3)))) (q (q (q (w 0x25f22dbc5b720e6 0x178448650738a22 0x79602381e4a19f 0x3c0a869c6ef1115) (w 0x27744238f371ad2 0x1e543c9879d14ca 0x2f1c098838f072a 0x30825c4c56d1712)) (q (w 0x2e22724c6231c92 0x6945764b89852a 0x299462982e720ee 0x25ac39a83cb0ff2) (w 0x249c4a589611712 0x145c7248965052a 0x17542c98d650c7a 0x392628b905695db))) (q (q (w 0x219a576c5b715da 0x1bc4781caf709ce 0x26042e3823d084e 0x95457586d3120a) (w 0x164c20685a9156a 0x3c0c11e50578bae 0x267c3768c071b26 0x266482b863d1712)) (q (w 0x2ad42d482550c46 0x164c2eb8aeb081a 0x259c48289531326 0x14444b34f03926a) (w 0x3c0c86bc97d21ab 0x244a2dbc5b715da 0x27cc2db8aed9086 0x19f42c545b793fa)))))) (q (q (q (q (q (w 0x27745d282e28cfb 0x27f6423883b16aa 0x474781c0731e71 0x249a79cc1f70856) (w 0xeac81b50d98656 0x43761b188b0a1b7 0x23dc86187951c4a 0x249c3a5832b12ba)) (q (w 0x23dc86e50df9272 0x145c86f891aa1bb 0xcac49e50df8b6e 0x1b2436e85131252) (w 0x24f23abc6fb0eae 0x430c59b493d8a26 0x438641f812a966f 0x433c6a750e38b16))) (q (q (w 0x2424485832b0e96 0x353e2b68ce69217 0x27d43a590d90db9 0x242c86f85d50a2e) (w 0x3662485c6c90b6e 0x1d2c8164d998abe 0x242c45f88c10656 0x22e245fc5b70b66)) (q (w 0x162c03689fd115e 0x1a7a457c1ad19ce 0x218415e8be70cae 0x12e48268e251172) (w 0x326c6d1899f115e 0x6b4811890512ce 0x368429148af9332 0x230445789869183)))) (q (q (q (w 0x233449184fd1332 0xb9a457c5811226 0x6b42c5884716aa 0x1e6c5b648c1930e) (w 0xb9c05487dd019e 0x63460d8be707b6 0x12e426188b906c6 0x19b448283a91182)) (q (w 0x23068118987035a 0x113c064827d0c09 0xe44fe858b0972 0x34d431e81a50066) (w 0x175c2069057156a 0x6344cf85931246 0x40e445c89671217 0x244c49188c11406))) (q (q (w 0x19b481188cd0da6 0x1bc460748af915e 0x1ecc0f28afc9183 0x1f0c28e86710c8e) (w 0x211c41e89fd0ece 0x339c2c5806700d6 0x20e441341e5835a 0x2ff462e84e10a02)) (q (w 0x1d8c3b88811100a 0x12ec4e8806700d6 0x1e5433a851c8c8f 0x7943238131190e) (w 0x254c4c98987035a 0x16cc4b3890b13a2 0x40e445c873b1246 0x244c80c86fb1426))))) (q (q (q (q (w 0x24d4457874f1332 0x22fc46685b7128a 0x25540fb909a83cb 0x147607d80f51f3e) (w 0x22e47b888c12089 0x302c28e45b786ea 0x22e42db80fb01ea 0xf45ea451d8abe)) (q (w 0x175c2068ab51a6a 0x298a2dbc5930abe 0x2fca323c3ef054a 0x79486b48058c16) (w 0x22244ed41e5917e 0x1dc45fe48898dda 0x22fe32f8732915f 0xf144a448c1877a))) (q (q (w 0x1c42485c38b077a 0x252683683690c56 0x27f60d0819f0635 0x2b9a501ce550b15) (w 0x3c0a1fcc3f707f2 0xc7a57ec1f70856 0x127c4084b6d8586 0x1b4c4fe906c97e7)) (q (w 0x22c07d816693fb 0x303e05581849817 0x306e2c985d71569 0x2ac0c284a5019d) (w 0x18bc20985ae894b 0xfb47ca83f29b43 0x2db61c58b6c9b47 0x25148118b0705c2)))) (q (q (q (w 0x3c0e2f188149cab 0x39560f786d31caa 0xcbc7ff8a791ef1 0xf1253cc1ef0bc6) (w 0x29e44a282e116da 0x20043ce813100c6 0x3de253cc1ef0da6 0x16cc1978fff1f32)) (q (w 0x23044cf4b6d83de 0x15942b68b6d10ce 0x1c1453c88470b0e 0x1b4c27e81031caa) (w 0x23062ad854f0a7e 0x22fa53ccf032045 0x219c45fc99f1216 0x15b453c8705122e))) (q (q (w 0x1ffc42385870aca 0x2304095879b0f3a 0x1b4c29f854f0ab6 0x242e830899e9183) (w 0x37941c5832f128a 0x1af40f78103212a 0x277456949178dda 0x267c0958793136e)) (w 0x29e437689171e06 0x7bc36990b50e1e 0x122f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(27,8117414157133615939717),(34,103374078441400680801665031),(37,98967322140813),(38,886453927976544622506294968343),(58,8560113501852780404871),(74,9187550532977523703905),(78,66799497952345728448790661),(81,1216014784571498502),(90,113260906021007),(97,1148553160883421371),(106,314474553079777614694311190581),(107,126033542186047456325828627),(113,12282208403),(120,19949194611137382822494212),(136,3800421137435417001991),(180,8117414155483945795724),(182,8228238752157111845004),(189,8228238735114278961292),(199,9335065917328412975266),(200,39881383643390443131807643919503704200),(204,28320028710927873761723731219455199240286527176710),(205,10847144917140509089798),(206,1044936280432255139),(218,10773348923201055662084),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(238,11437445232199360462895),(240,10846928735012546469894),(241,1468229558850871302),(242,626467481986069718775355588628),(252,819750800968704134),(253,1035923583082487942),(254,1035927981128999046),(255,1035927981531652230),(265,1927609366165757972),(266,140754468380829),(267,6936791021115222950025),(268,900803498021822473),(278,38085074311363111413989420),(281,633898146676441616215547707565),(284,33249260523574189116170278),(285,8412562077158187901096),(286,102266259734690),(291,1387168612171005997),(304,1657386790648406055),(308,14093884491595489370191),(309,10478164999671319339020),(351,100615851262099),(352,8855301943827497287845),(364,837769598330101906),(373,292760365736050696),(385,11437445226701466550279),(390,1148554809681158351),(394,855785096552431766),(398,2892073),(413,1153058409375260853),(422,155039394127890),(428,1108009767241474203),(429,32644723813277031559643172),(432,869298643609600157),(433,77380587377133459648823441),(435,9335079424828760301736),(436,1139514621251829917),(448,9298023808193998979227),(449,1135012671898681500),(451,1135011022027219100),(452,38387896287284599256899625),(466,1148524020670759074),(470,106115691282594),(474,1148522920622260386),(483,209461327675440),(491,636375536251859229494211821730),(496,636364051456599911014700556424),(508,1540300898059345987),(509,1878056574447427625),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(515,178125984538628),(520,8560320698774204096645),(525,1026932878649892996),(530,7424248318089935559899494610419758),(534,76473745654672370307825840),(537,963883583378350214),(538,1035945575865442438),(540,8707894637619850805385),(541,292760365736050708),(544,66498188942734347585355909),(545,5192913425520880274340167749632168),(554,1513271053555212304),(555,15053020595190753755202),(557,923326993851793540),(559,77077913371520365246292130),(560,932334193106534532),(562,16913473660),(563,986377388634980484),(564,119860593524899),(579,1153060606586691772),(592,13209454080476299665487),(594,62568921720526574835605640),(621,1080987069898621072),(622,1071984270166769830),(626,7261835529744121302002566739337220),(644,1603340847750209572),(654,344406966260209359507734046621000157863952),(655,9445818464106941358256),(656,175926222856209),(663,631405037375556232685008658455),(664,124826092304153396034289690),(668,9371954918370892693659),(670,9224371956933029675165),(681,1139540462795194525),(684,1139540463197888669),(688,9335083938325132976273),(692,1585336894333083677),(695,14093884496543895789647),(701,122609976541310),(714,15436906723),(723,139100570427549),(731,5132021627240442073776506730184861),(733,1400676115538296870),(736,4685936913318104653886),(737,1612349146651058246),(741,1148554810352246968),(743,1148557009912176828),(757,77380587593330983257538729),(769,623994324093810174514053849224),(770,1144046262788087982),(771,38386973832963681350451225),(772,594282856124500891624589729940),(782,2271899778577775274351287710793772),(783,7383678546518012167724833513504809),(784,307042076661112988414421516332),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(803,5192923322692747408753945948192913),(805,314470321470415540720478142508),(806,15053047628335000698926),(807,13503584176538181550119),(808,106115154387079),(814,77380144848956864553672879),(819,633902378470275652120437309614),(820,1144046262788145326),(821,1144045712428351662),(825,12987016795678822875185),(830,4169459609949992255536),(832,77078356138431724882682018),(836,77078097884012491241300130),(855,1909593318791725106),(874,7932969250889076744342),(885,32039854985043497856811012),(892,1144052860663316666),(911,15237506057473788264470),(912,1126035161940942995),(919,1153061708313116862),(920,108313439240333),(927,9445602261634590720145),(934,1157564209100103776),(939,76473745614136116242808886),(945,1751936540138848260),(946,3481897),(947,1769950938648330244),(948,1855551772463710237),(949,16711745622),(950,1751958533056086060),(951,1823994134176776196),(952,1842008532686258180),(953,7748447747163028619411),(954,8117553784115428565140),(955,84632998583164668930629640),(956,292768064196722724),(957,1445717610041311280),(958,14020088513050473963612),(961,3252489),(963,3350797),(964,3318031),(965,3481873),(966,3547409),(967,1769972931565568044),(968,11363649242107861958661),(971,3449113),(973,3514649),(974,3547417),(976,3318043),(977,3350811),(978,38388006967726499579748405),(979,3416349),(980,3514653),(981,3547421),(982,277330608654923736974124138512),(983,14647165178680061501444),(984,6247229765882024544791083056513030),(986,3252519),(988,10920936384940078211079),(990,7674638264415596716168),(991,869298644079460514),(993,3547433),(994,14499618272979467206722),(995,14794766178158820032578),(996,14093884496544566927454),(997,14942340130748496445506),(998,1819512527466643500),(999,1842030525603495980),(1003,38388006967750141026107440),(1004,136905304703072),(1007,170977615298580),(1008,2398355982998929981462),(1010,3137847),(1013,3547447),(1018,109960961769604),(1024,3547457),(1025,3252549),(1026,77380587539282838315892845),(1027,3252551),(1028,42540468506039465927846805389405028514),(1030,3318087),(1031,3318109),(1032,3763487110841554223108),(1033,1878068121400131634),(1034,1153058409375260841),(1035,14610298737421724516418),(1036,1544801748974714930),(1037,1135026966690889852),(1038,1008906931979452512),(1042,13245334269153927553118),(1044,3449175),(1045,849282484289657082271209676894),(1046,3514711),(1048,981897982156111924),(1050,12876304794493026664514),(1051,8523251547150365327510),(1052,1878056574514536489),(1055,2892057),(1057,16711483432),(1058,6247244621162274576897000062631940),(1061,1121523316177813670),(1062,3449189),(1063,3481957),(1066,1711436586065731685),(1068,3449191),(1069,3481959),(1072,626470506219228780348556198033),(1075,136354073264332),(1077,14905446628855839596585),(1080,34156213174254881468710950),(1081,3481969),(1082,1265570875697807396),(1083,1661881595122647120),(1085,15237452008780970213426),(1086,13135468948546837192740),(1087,563012082606710825),(1088,8560329705973257527462),(1089,8560329705973257527465),(1090,115759333124481663594061846),(1091,8892375604550803497161),(1092,1153061709319733421),(1093,77380587633869427754893516),(1095,3121509),(1096,69823878703367138647023751),(1101,1121499673590669445),(1102,77078282130749907755303060),(1108,88514981232656),(1111,2292174757820739162940198124306436),(1113,900799093062967305),(1117,995374690807808016),(1119,53174191047890164780608860251674304638),(1120,3434659164714981219757668075621478585482813460),(1123,37783433377478384785596454),(1125,136905304703000),(1127,616566985904869154411413684248),(1131,1153061708313116865),(1132,77075810226508334890238102),(1144,77075773310498890396647488),(1145,100617462030469),(1146,70124486763723117422510215),(1151,9408979020804250853545),(1153,1040432681274720431),(1157,76775939553963615793356820),(1159,9445602263833815302289),(1163,23386847556019525514605751688968718437766020669460),(1164,1337631218984419376),(1167,9076694401758298259591),(1168,9445602261634255175837),(1173,1121524412534521910),(1176,226505905651804),(1181,11843025890646184722440),(1182,136902083346496),(1184,15385147574504980783196),(1187,1157562001888608320),(1188,344407298587490712921875069428004063256726),(1190,34156139337704901708029969),(1191,9408970012502665863330),(1194,136349240836228),(1195,8744211608380318826532),(1201,9445633791779986120720),(1206,74960337620641672521244806),(1207,563017030878896190),(1208,626453277144609765429198618758),(1209,563017030878896176),(1211,846777897163571333),(1213,8296391996328619533850687310020612),(1215,896315842521899142),(1216,8781695141208258961583),(1226,77075810226505036154028182),(1227,25503432811),(1232,2271904730338006202848682145497134),(1233,12618036870511105556559),(1234,9076653868811761819798),(1235,1148555359906676919),(1236,1720444885033271358),(1237,1720444882952806462),(1238,3416421),(1239,34156213174253781957345348),(1240,3468379737509561810964),(1241,3468379737509561810952),(1242,1121500773102297238),(1243,3383639),(1244,3383607),(1245,2287643984011888607240),(1246,2287643992258225815572),(1247,3416445),(1248,563009333559525456),(1249,37783433354953239219109968),(1250,4612235516962065334364),(1251,4612235513113774637133),(1252,2039894),(1253,1071984270166614182),(1254,945894393560868001294238335014),(1255,2810137),(1256,423386195406520339),(1257,13023973324872827199510),(1258,12655038443398636167190),(1259,1540282755446104086),(1260,1396149973036736534),(1261,1153061709319864540),(1262,3383679),(1263,3137917),(1264,3121521),(1265,38388006967746293205270608),(1266,1387137825643929625),(1267,1387154318519672857),(1268,981885336094474395),(1269,1148557009912430812),(1270,9335174030110769250488),(1271,1612349146651205702),(1272,16711581748),(1273,1474612),(1274,16711680064),(1275,1572928),(1276,153),(1277,16711352344),(1278,1040432681274671254),(1279,24),(1280,2892061),(1281,945892588104301574292937302095),(1282,3121473),(1283,1148557009375428796),(1284,1148557007965921461),(1285,3579091739247999860758),(1286,4686022494356415168604),(1287,38387896287281850679541840),(1288,3121461),(1289,141295700901952),(1290,31133049957879182753316889),(1291,11400551742402673942569),(1292,1148519072331514006),(1293,9408663724294946341006),(1294,1148519072331612310),(1295,8707894651363880632489),(1296,3579091739247999860806),(1297,3514721),(1298,2892097),(1299,436900846270685232),(1300,176475173437476),(1301,9408965514403885097150),(1302,1878030185027371028),(1303,115465033918161135642271766),(1304,2832529516614737011465909914832707029879226518),(1305,63475667403339058339986763196408717377),(1306,3137857),(1307,34156213174254881670037540),(1308,77077913200372033191690400),(1309,1044961022799282309),(1310,1112492474403037332),(1311,869296994543542434),(1312,1860020734655873062),(1313,572019282264440880),(1314,9445872508951536042172),(1315,1153060608666992819),(1316,226505905651792),(1317,262470492037476332793191841836),(1318,77078356138427326098120900),(1319,9408924976506190790818),(1320,846777897163399315),(1321,103366442524819),(1322,633883637574137181230851162269),(1323,9445872513898734166197),(1324,9408695262688423854230),(1325,21103786585557416277402213784951504900),(1326,8560158544446727987336),(1327,1153060608666992797),(1328,5192923328738667914020240177209492),(1329,77380587498732848208527522),(1330,3416373),(1331,1139543210634780829),(1332,154484940881940),(1333,8781695141206178586793),(1334,7010591510958125162646),(1335,210560839303216),(1336,11601851317853579094846516602816652825531158528009),(1337,120959433859220),(1338,1148557009912398008),(1339,9445854497302006636713),(1340,633901773195425339744516300887),(1341,3383655),(1342,1720444883154198590),(1343,950360688727212182),(1344,1955517017344461406220),(1345,633898145016018457555637633181),(1346,70126220762169645747732615),(1347,292763116193054756),(1348,5192928283521324121560996096958642),(1349,38388006967746290789105712),(1350,115465033918152339079282710),(1351,15237582613719651172374),(1352,10478313637148706897932),(1353,72845197092194933510815880),(1354,1612356293946564678),(1355,20871389246),(1356,1860016886029533206),(1357,37783433305389451108917273),(1358,77380144655277889709949088),(1359,169882936098908),(1360,68916150924605842356772884),(1361,1711437685778554909),(1362,4686036011753105244222),(1363,1261037034399662085),(1364,7121289990348647751840),(1365,4612235510912603635741),(1366,2531625),(1367,9076870067985174544455),(1368,2629929),(1369,628941247698974383220416757902),(1370,1044961022799585444),(1371,9076816018191502762162),(1372,1108009767845454002),(1373,37783433305389451108974621),(1374,8762315419401186631636537515335745),(1375,9076870068535266394247),(1376,9445881522749001547998),(1377,38387896201690914952200230),(1378,2150190453584585897409895756611588),(1379,76171182117838041390874820),(1380,1585335794821341201),(1381,1139514621721690274),(1382,3449129),(1383,633883637721715641268445642897),(1384,1540278906014556182),(1386,1062275868309898563590751469634),(1387,59488125434957518210386168877912178758),(1388,194072191909980),(1389,563017030140919888),(1390,76171182117838041390874757),(1391,76473450290564718738555040),(1392,169328482099236),(1393,114861087508182335874703396),(1394,828762948898160788),(1395,12618144956902162448454),(1396,120960373129285),(1397,9335097462319832735945),(1398,1376296),(1399,11437445230550093045801),(1400,13134545706772720951337),(1401,4686022487209388245054),(1402,74355727132377067843403924),(1403,9224412492627606724791),(1404,28412966863738020437475350),(1405,63475829722052425678556531675922161758),(1406,8523301086194295775367),(1407,855785096552431751),(1408,314473646016451012195346997273),(1409,208915733127260),(1410,309519165886913842518499532841),(1411,436900847075991614),(1412,633898145016036472505312231584),(1413,9076843046387409543207),(1414,292768064196722708),(1415,15385147566807594008612),(1416,563017030140936284),(1417,828762948495548566),(1418,188572754493532),(1419,1148555905367113890),(1420,1540347076876484630),(1421,40877493286893088974928084159380529160),(1422,28412966809694825110355993),(1423,16711598134),(1424,7121298999747529801885),(1425,17047691390),(1426,1080994217999302821),(1427,9224227824150620029085),(1428,1585329197751713809),(1429,8117414157133615890579),(1430,1711436586065731629),(1431,21476286529),(1432,963880279943684191),(1433,193528073035868),(1434,1787965337157812228),(1435,3726481016211246317576),(1436,9445602263833815408807),(1437,75868175800576053846638739),(1438,633901471333153050184327233708),(1439,9408839379524223475862),(1440,1080989268317282413),(1441,1261030437330010129),(1442,7748194942241286616875219410231340),(1443,3579091736498750930966),(1444,153941761531924),(1445,1080994217999442085),(1446,846777897297813668),(1447,62870636653085369849487502),(1448,1040433780048076967),(1449,8117414171977224265868),(1450,3547445),(1451,1121496924677243028),(1452,1783483730447679532),(1453,1040441476292984872),(1454,940942028867029695485570678852),(1455,9408708773487305965734),(1456,851279847053607069),(1457,563009333223759920),(1458,8117414171977224265876),(1459,4169459615997507649616),(1460,4169450602750603296816),(1461,1148538865957093533),(1462,77682671429237805780639894),(1463,2531609),(1464,89464680070542517336350758),(1465,9445872513900143747260),(1466,1337624621243465764),(1467,9076843046387410083975),(1468,828761849185280148),(1469,9445881518900173889726),(1470,15237582613718174720022),(1471,900799097895395409),(1472,1121499673590669476),(1473,154487894016080),(1474,1148524020133961878),(1475,76473118411300978417803400),(1476,1416251146015577951320248078331387962582048788),(1477,163279154626568),(1478,26297162157928486757777430),(1479,6937193211099269804917620864696407),(1480,1878069770264682516),(1481,9408965512754617868478),(1482,1148553160883396798),(1483,1261038134985170951),(1484,2629913),(1485,1022420481855627428),(1486,2398355979149095649300),(1487,9224227824150620070042),(1488,900805695770468445),(1489,9445881522749001547966),(1490,1720444884026638387),(1491,1589839394112970772),(1492,136903023714438),(1493,188567922065416),(1494,1022418282630906004),(1495,175929444278313),(1496,77380661420849018577494191),(1497,1067447680156934276),(1498,8449626707038779580580),(1499,8523224525002509566087),(1500,549700692145365843807141281937),(1501,7674750854956036792455),(1502,9298023808193663434908),(1503,8449437547608159715461),(1504,9076874545743393079471),(1505,633902378470018916152197423266),(1506,9076626847213997645974),(1507,4685968442362645954608),(1508,1612349146651205670),(1509,8523251547150365376687),(1510,7748766889280406320438368174661726),(1511,13577375657532561612848),(1512,1080943079768596521),(1513,77075810226509984157679766),(1514,66497856797758229383905413),(1515,1116971876787560489),(1516,633901773785977887723682726069),(1517,9408879922918737887377),(1518,77078097884015240020369570),(1519,32644797613767974375989252),(1520,1121500773102297223),(1521,38387564200851427920691238),(1522,9445881522749001416894),(1523,1139516821281816738),(1524,77380661335251488196714671),(1525,633902378211998707192077582498),(1526,767600205018338591858888204310),(1527,77380144655275690485457056),(1528,1130533264211607716),(1529,4095636590559383044100),(1530,77380661402821424854696098),(1531,633901773084911518939671339176),(1532,869296994543485073),(1533,3456759802610970293228846808983953707041439748),(1534,123314603042287727034376258),(1535,13577312605488041033805),(1536,1261023840260128773),(1537,13208364209366676987945),(1538,9408654724793481052317),(1539,9408884439714383716527),(1540,3023129),(1541,8117414157133615865989),(1542,1117003218305556617),(1543,8191286718314249896081),(1544,1396163717401862163),(1545,1396149973036507155),(1546,1441214007528112175),(1547,869298094457921700),(1548,1080994217999442092),(1549,127008962584740),(1550,77380587498728999716487330),(1551,2031831),(1552,76473745654667421699965096),(1553,9445881522749135503548),(1554,2031702),(1555,14942159953224739758086),(1556,13208440776058035019846),(1557,62871559003799854209179781),(1558,9408979023552426025150),(1559,9408924951217557602464),(1560,53199119357155448965939336),(1561,9076667383459068944534),(1562,1585329197751697485),(1563,13134644792563942072388),(1564,1711437685778686053),(1565,9445602263833278414911),(1566,208915598762076),(1567,208915598639163),(1568,74961075566961964667256977),(1569,16644644950),(1570,14094753694022032171055),(1571,1720444882952527919),(1572,1148557009039663292),(1573,614076294861681134167680811156),(1574,75869282744861757118472289),(1575,342311506240749574),(1576,869298094457921684),(1577,1153061709319749815),(1578,77077913330981370322133154),(1579,1148550409084174481),(1580,14021128846212858519629),(1581,1139516820879220884),(1582,178126320082948),(1583,1603340847884836932),(1584,9445881522748330090677),(1585,77380661164111953577566384),(1586,168797668150216573936684183442075429158916),(1587,8892375605650314944687),(1588,9335174032860353331369),(1589,210015244607582),(1590,519972560299795235629690440237428496515116),(1591,9445881516150925017278),(1592,1603406269162233892),(1593,1153060609606778989),(1594,14094897809210108289103),(1595,14021128846213328445508),(1596,19949194611138482535448580),(1597,108312969494662),(1598,1333088032240345093),(1599,14020966716625669070893),(1600,5172638446277990141194655717916862),(1601,10920927381589449711621),(1602,1265537886321950728),(1603,1771072098453726330888),(1604,14094897809208564785231),(1605,1720480069539807326),(1606,1720444884026400827),(1607,631425893670518123384370798754),(1608,77078097884006443927224477),(1609,1148557009375109293),(1610,9445602263833748349104),(1611,572024229194113086),(1612,1031427681043259561),(1613,16175145191),(1614,13577366650332836921392),(1615,9408947493957323702462),(1616,292768062317445140),(1617,76473265944715673285705885),(1618,238045945315336),(1619,77078097884006443927306402),(1620,30528992813375150933442568),(1621,106115154485405),(1622,1139547059999424718),(1623,4612194980717195395140),(1624,4612235513113841639501),(1625,9445818439365111021713),(1626,11363649242107862130708),(1627,1117003217700716560),(1628,1720506457818873950),(1629,7674638251220450508936),(1630,42540427923886377437964624076519784605),(1631,1117025213370474697),(1632,633901773564567400001813487778),(1633,1638486),(1634,631425893781140035533712720034),(1635,9076883578782177681577),(1636,9408979020804250837154),(1637,572025878663118940),(1638,981897982156251301),(1639,9408961006405741690977),(1640,2941239),(1641,633901773084767401552370876584),(1642,436900847075991600),(1643,1914052384171261960),(1644,1148557009912430780),(1645,1771072099553237975048),(1646,77078245480477032680317118),(1647,1585335794821480477),(1648,1085473625552068770),(1649,103366442524835),(1650,154487894032464),(1651,3579091732646768836616),(1652,49872359509706200636923921),(1653,99515802632220),(1654,7121271974300132548756),(1655,292768064330940438),(1656,37782510824075525693349910),(1657,1711505855499567196),(1658,563012082002829357),(1659,25569009712),(1660,609136625549358428175966994566),(1661,31132238211059700178690070),(1662,633902378359595187678180262094),(1663,1144052860663341242),(1664,1720444885033402462),(1665,66498484090639526938181777),(1666,1153061709319905485),(1667,7674638264415596716172),(1668,9445881521099734130863),(1669,6789217068525882196125),(1670,86),(1671,108210667235642776568184879),(1672,1067478469435760772),(1673,7674638256168252850309),(1674,77077913394053208803508400),(1675,175926222888977),(1676,77078097884011393944461510),(1677,4612235516962065334301),(1678,77077913330979720920457388),(1679,515044718053547161499015979150),(1680,1035950524204638342),(1681,633902378470208066786254225570),(1682,9445872513900143747292),(1683,963885232645791878),(1684,9408924972108614082722),(1685,77380144830940816776732848),(1686,1540298698834763798),(1687,1603411766250586180),(1688,631425893670518123384773476514),(1689,131404995559591),(1690,626467786025566774630070681732),(1691,13577312604388260847633),(1692,4169450602750603173905),(1693,14093884491596093440062),(1694,202866405638224),(1695,40878608940755437874414784485063458950),(1696,4612172463818771496996),(1697,4538335942979625869334),(1698,4612122919274464075798),(1699,68915560935102388437680260),(1700,62870636653085369849487496),(1701,120960977502356),(1702,8892375604550803300525),(1703,38386973832971925674164232),(1704,1148554810352263352),(1705,1153058409979633848),(1706,596758434119240263244606505128),(1707,9445854497302611009720),(1708,9150490364358582894632),(1709,1121526065091354820),(1710,9187519006128649724039),(1711,9335174032860353700024),(1712,609136019573626447386241253544),(1713,140204712665245),(1714,1121527164602982497),(1715,1153058409308528824),(1716,1720444884026613847),(1717,33249260510085932839911446),(1718,10810269458237556883522),(1719,38387896287284599861264464),(1720,77380661294719091550208157),(1721,1148557009912316094),(1722,58337681405932864185581713),(1723,1148555360644874433),(1724,1035925232349929606),(1725,1603340847884836900),(1726,3579091739248268337174),(1727,436899747497435158),(1728,563003285842878486),(1729,12617964804669589348377),(1730,9224480049372071608498),(1731,626470506219255790949660500104),(1732,1261037034668236822),(1733,103670074941846170930438166),(1734,9335174025162362724533),(1735,9445881516150320775343),(1736,9076883578784056991945),(1737,9408884439714182586569),(1738,9445881521099398504670),(1739,1067452079008948356),(1740,1153060608667033757),(1741,9445872513898734166173),(1742,1153061708514320574),(1743,1139548160517439645),(1744,1139536614974398628),(1745,633901772789642016570379354272),(1746,1148557009711145135),(1747,2924853),(1748,9187347846801680384148),(1749,30528992813381748808515604),(1750,1441187619047546897),(1751,38388006882169101775986713),(1752,9335137996365948010660),(1753,71637304344289428509073540),(1754,1261055728110739464),(1755,169328482099220),(1756,169334790578229),(1757,138554573168781),(1758,1040457421158686884),(1759,1153061706366836926),(1760,11437553318590417379350),(1761,93696436884977388666396697),(1762,1135039063399170237),(1763,1860038328989663302),(1764,4685968444013859700798),(1765,72845344589573134576918664),(1766,67),(1767,9445854497302006735029),(1768,77380661380308926490812592),(1769,70126147164355531113824388),(1770,70126147096801536703266948),(1771,70126220762173494038659208),(1772,29058670640),(1773,238051851247657),(1774,1148518522240155798),(1775,1148557009375502556),(1776,9335174032860353724600),(1777,140204713017569),(1778,8523224525002509721750),(1779,169336803598356),(1780,1139547611097522360),(1781,71335072983970160288530573),(1782,1031424932129874068),(1783,1044961022799282325),(1784,103374594981762691779313686),(1785,77077913146324988097437841),(1786,1144046262788145329),(1787,9408961000907847622825),(1788,5192923329041194566386265514852509),(1789,8523251547150365376678),(1790,15053034108739421585474),(1791,9408924972660920205478),(1792,70124818818631641123307656),(1793,16711745632),(1794,76473745681695617137934504),(1795,15237433991081509568534),(1796,1040457421293019305),(1797,1121496924677243037),(1798,4686036005155297280092),(1799,9335137998564367016093),(1800,99516138307731),(1801,15237433991081979469849),(1802,77380587633858430155210914),(1803,8560068465856640852101),(1804,131957436235919),(1805,4516366426594739012669546754088781122900607001),(1806,115465033918153988346724374),(1807,945889557857517472536567668758),(1808,563017030140936221),(1809,1540353673946349590),(1810,1261030437329993745),(1811,950360688592978068),(1812,1148557009375518910),(1813,38387896273748508990152742),(1814,9408961009155191931064),(1815,1148554810351878313),(1816,1337628469735735332),(1817,115457101809203891151839319),(1818,14093884498193632993367),(1819,1148554809747972277),(1820,1585335794821365789),(1821,69218419633349396719222920),(1822,609136625549358436973267959942),(1823,1031445275041407124),(1824,1148554810352263394),(1825,1040432131183337622),(1826,1080994217999302797),(1827,131957302001805),(1828,2039904),(1829,138003474841748),(1830,1400648624526098452),(1831,631425893670518123384773517474),(1832,7674633757517434462344),(1833,12839492372788973019164),(1835,626473226191728011716364353693),(1836,193528073035870),(1837,1148557009173881015),(1838,1540278906014343187),(1839,1153058409979240617),(1840,9408965501757622247602),(1841,9408979012556504359090),(1842,9445872508950931742893),(1843,10330518992783858008070),(1844,12617996332616565071891),(1845,990907380232937620),(1846,66498668616648501276983430),(1847,1396163716931960851),(1848,140204377366732),(1849,77078245489497428155007166),(1850,9408884439712303276198),(1851,1148555359436914863),(1852,1080973868241920017),(1853,1148557009912447198),(1854,869295344739205270),(1855,124809335308436),(1856,193520556818509),(1857,1010265461440143036158426333250),(1858,252559716987521837668862312452),(1859,2515281262251981717995589676318748),(1860,2150098842092411620113823582699524),(1861,152464114477142015958780054190553332850734),(1862,71939646596753318401589398),(1863,628946084324734182053226406057),(1864,77078171576397250046582941),(1865,8892402627796626940069),(1866,19948751844240868136501252),(1867,262460819745340580137078677510),(1868,14093884489946423287870),(1869,262470492037476332790507159556),(1870,14906410421716555063337),(1871,130881457479341079802462230),(1872,8560118009301034123397),(1873,1153060608667254963),(1874,8744747577974843482260),(1875,8707908163811694452869),(1876,864795044384989340),(1877,119687567288493311217205314),(1878,77078245444448234050519202),(1879,990907379897245829),(1880,1022421581635739802),(1881,11437373172956055117849),(1882,1071983720276615337),(1883,963883583378350217),(1884,32040297760945562395926534),(1885,21104030009139818081447655068085469228),(1886,309519165997544756919495245870),(1887,609136019684333933426464112808),(1888,1337624618357661737),(1889,9445881521099197178046),(1890,15237433991081509568537),(1891,103367843486942513972305945),(1892,10920688686960707051537),(1893,269899643983874462136911577092),(1894,56829324605287432133439569433671221335),(1895,103374594950219900188172295),(1896,71335183677961894102401192),(1897,15385134050510213890067),(1898,69217054412140212074381445),(1899,12617996332616565317651),(1900,279807395833728110513388732462),(1901,6491064393946224564979733360746516),(1902,279808000370424893023302664236),(1903,3210026236889792946201),(1904,226501073223700),(1905,38387453493357689371549721),(1906,1387164214124494889),(1907,28317776302989068642130713966038496449290116964356),(1908,169328750534692),(1909,2150098845719447346883892655210500),(1910,14906410421716555087913),(1911,10920927390935567114248),(1912,1002816059063685925770140729350),(1913,846844682422672907173628289049),(1914,1010265462141191375150966882370),(1915,15089828501747556081668),(1916,119988322751631005075972102),(1917,208915598770235),(1918,63140865368411048762361011645593272364),(1919,18777495616067495222851165422361100332),(1920,14093884498193834369118),(1921,1153058409308151977),(1922,7674638256168252801037),(1923,14905541226988472623148),(1924,945894393560868001294238400574),(1925,28412966787180675398500377),(1926,115465624213973144219402278),(1927,14021110831814080692301),(1928,119989097627488584571437060),(1929,1612345298024652847),(1930,98538375230493961503506473),(1931,8296352310013454361379438493581316),(1932,115465033918169381509677135),(1933,38552277361872608571644550915801882760),(1934,1711436586065633325),(1935,10920688686960572833809),(1936,1148557008100139191),(1937,14462814842529937571886),(1938,945862663279975253389777682526),(1939,119687567144357779625852969),(1940,7010605009111415439502),(1941,1387164214124453908),(1942,74357498236005667501957255),(1943,115461676867485035196833886),(1944,1333091880732368901),(1945,9408924972109151125670),(1946,1657386792527716423),(1947,1387137825308483604),(1948,1040442027123286151),(1949,9408695262138332397718),(1950,9334903781686459678748),(1951,14610330271413866733609),(1952,9335137994714801275044),(1953,631424986976067851716553605270),(1954,1107989974287311011),(1955,9445881521098123124919),(1956,77380587552798586611278025),(1957,1085497268072390852),(1958,631419546256495266526410383522),(1959,98530332310453589293457414),(1960,13577312604387119996969),(1961,14905446628856175190060),(1962,5132068672287477190466749028606100),(1963,631425893006340754539971584148),(1964,1085493419445690537),(1965,1085493417432424617),(1966,633902378359595188227398795426),(1967,1153061708514443439),(1968,77078356138423477673042082),(1969,140200551743650),(1970,5172611206156221633643797888123037),(1971,169333045501988),(1972,14020912673430140526628),(1973,9076626847213997441172),(1974,1603338098971279396),(1975,633902378285772162791825047709),(1977,1153061707239112815),(1978,6494042131851214160008),(1979,1261021641035620359),(1981,626464157218677832465591206033),(1982,105015642783906),(1983,633902378359595182179548192902),(1984,15237474528977861886031),(1985,7305698876042572267655),(1986,77380587633858429484122274),(1987,71637415024765417651994760),(1988,8523224525001905586323),(1989,77075773283475643096572054),(1990,869299743725289634),(1991,13577312601638340788271),(1992,252563344687385440337195581444),(1993,93702598165064096694992915),(1995,1012738318503120918144163717124),(1997,76775681952659249403863214),(1998,633898145016036473604085661856),(1999,136351724003460),(2000,616563963369094323334083297414),(2001,628947897750361596845895303334),(2002,76171182104311845520310405),(2003,5111761501465224958596606862622853),(2004,122406949266701350246432772),(2005,72544367756494956485935258),(2006,12655038453846748413990),(2007,4706048928651060985213798170566822),(2008,428359293447726618612752400430),(2009,1153058409308160169),(2010,9335097462319832473769),(2011,7896026202252887867529),(2012,74357830281905344559308966),(2013,72846340749790159054110855),(2014,1261055728110739476),(2015,74961075454363176883257360),(2016,13208440781556264263750),(2017,77380587539282836839481501),(2018,623994323909329235073576566948),(2019,2150175607069896720337864199553028),(2020,3023169),(2021,77078356174462170833584300),(2022,70126220762169095992148113),(2023,9408979025202364457129),(2024,6936804533563708219540),(2025,6789217066326523355284),(2026,31133418946813199999688726),(2027,4169428084752130891798),(2028,9408956502806651158732),(2029,1148555360443424943),(2030,616568497025452864129841119367),(2031,9150409312211687325828),(2032,1085493418036633764),(2033,1076462577402609826),(2034,6937193221074420643400537814523986),(2035,1044962114592628775),(2036,38387453520385335926317078),(2037,2150158273491163044391430960373764),(2038,5172633493308612027649046307143830),(2039,1062975419631083653),(2040,616563963369094323335022846086),(2041,1112516666678870180),(2042,636378257774015576790543966358),(2043,23689961520),(2044,436899746759057456),(2045,169876224393236),(2046,609126650177158998776142250116),(2048,69823915520293541906776200),(2049,1585329197751697425),(2050,77380144848956864352297136),(2051,1153058409173934249),(2052,89162190343223924555874370),(2053,4706083584322330994628697534021797),(2054,69823804916390844010201257),(2055,262474421489161483201370275844),(2056,9076870067983295602854),(2057,5152326322788259321894618845790377),(2058,7674777876553801015432),(2059,837766848812695697),(2060,9482766000938252165184),(2061,1932095923027591238),(2062,42540427909027167551590758236629999764),(2063,1153061709319823535),(2064,596757225156310956348273868950),(2066,4169459609949992132625),(2067,77380587633858429014261917),(2068,6493961058811382956168),(2069,945862059296734858826667008094),(2071,40878588658345834222172338505426288662),(2072,56825601668094157741260933),(2073,8377090783555639134358773678399570),(2074,9408979014204631015586),(2075,9445881522749001294014),(2077,1085494517682479270),(2078,15237582624166085640230),(2079,5192923331761461956805541234081954),(2080,851279296895164548),(2081,9150454360302924611638),(2083,626473226597592430477972045996),(2084,119860593524936),(2085,1107991623554752675),(2086,154484940767252),(2087,76473819477679111768170593),(2088,77380587593326032367927453),(2089,42540427923886377474907663915743109282),(2090,1148522920018280610),(2092,8892267488468502978696),(2093,614084758006532751171349880980),(2094,762603104460553606615871422470),(2095,77078356138405333248000157),(2096,4685896368825488023572),(2097,9445881522749135487159),(2098,71335183677961894102442152),(2099,5132071149981424160061995609325730),(2100,7342227527531808079880),(2101,1153061709319430239),(2103,1585320401457242129),(2104,1771072098453726330897),(2105,16644644960),(2106,9445872513899338244253),(2107,140202699489480),(2108,11474446833129337110590),(2109,314470925933343354736255344681),(2110,1261030437330010119),(2111,633902378470293661570473148573),(2112,2150158270771006118239079124811820),(2113,77380587633869427754893521),(2114,71334740861516989099909265),(2115,1387137825644060713),(2116,9408965513853659611311),(2117,418872699906048006),(2118,9408961001455388909737),(2119,70125372315538792245166215),(2120,8621046651157975999391358970568708),(2121,9150409305613543809165),(2122,1130507972356915350),(2123,633902378470253124226024489117),(2124,38387564236863727164506116),(2126,1265541735216627734),(2127,70125372288515545213755527),(2128,693316547372101469488722157590),(2129,631425893781198603771828601004),(2130,77078356174462718710292642),(2131,846844688952788766475218501639),(2132,11843201538727361036295),(2133,15089945617330784911409),(2134,76471347307691621823561876),(2135,1022421581367271574),(2136,8377209640308586640280944152076370),(2137,124809201172684),(2138,1153060608063275196),(2139,631419546256306113692793381026),(2140,17047298174),(2141,1117012568181383365),(2142,15034032224),(2143,1116971875176751113),(2144,229251731456020),(2145,1878056573507805204),(2146,5571340096459516354580),(2147,1955580071587468197908),(2148,3209972179398599802899),(2149,63477776521383864667660945580599287852),(2150,1000293939048493144323872096276),(2152,14906410433264178700332),(2153,77380587588826833874542796),(2154,2031841),(2155,2031712),(2157,77380661434359818600587447),(2158,77380587408663604910022672),(2160,194065480204308),(2161,3579091732646768853012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c7f8805d1105 0x3a8412a81cc95a7 0x93c7be4e55843a 0x164c38883171caa) (w 0x2b4c35c86c10346 0x178c1978b6d0a2e 0x3dc60f786d309fa 0x3de63698de7063d)) (q (w 0xef44cf856d20c1 0x7bc0818f790716 0x38744cf4f79928a 0x3e562708abc9c3b) (w 0x1d7c2b685030cda 0x8b27ccc945133e 0xb1c7f8c2410512 0xb84173843b1942))) (q (q (w 0x23fc4cc87151326 0x1e4c3ce89b71f32 0x3dc44a28f790256 0x7942d988c1122e) (w 0x32b62a78cac9183 0xc7c6ee838b1215 0xb8416186ad218a 0x29e478189451217)) (q (w 0x8f27b8c1ef0da6 0x37ec1a7827184e2 0x2b4c12686c10346 0xcbc5b68517043a) (w 0x32827bcc1ef0bc6 0x2664081843b1fe2 0x15b44cf88ff1bba 0xb8448582c3058e)))) (q (q (q (w 0x264c17381ef0da6 0x6947b88f79128a 0x79427e88c105ce 0xdfc0c48e509183) (w 0xb547518259047a 0x2e41c588b9063e 0x12e448b83cb078a 0x162c03181030a7e)) (q (w 0x2514098812b0b0e 0x1b4c53c8f03120a 0x2d245b6490b83de 0x15b445f491789fa) (w 0x1c1465685870aca 0x42c2382c6d30a7e 0x1d7c33685df1f2a 0x25140f785b3133e))) (q (q (w 0x3d3470b8954917f 0x22e44b385e515fa 0x1b0416a82d70986 0x22fc47f8ddd1332) (w 0x22fe48281ef0b16 0x87c47fc5e50a45 0x7bc12a824f14f3 0x9341288a7895fb)) (q (w 0xb5411e8afd0e22 0x267c3768ddd1cee 0x1c1445f85650ada 0x4c409580630206) (w 0x1fe44858917120a 0x29945aa879b1446 0x13f446087d50fba 0x25f2382c1e503de))))) (q (q (q (q (w 0x27cc38288bf9c92 0x2306827870e8e0b 0x1c163828b1f1269 0x1d2686a87491e05) (w 0x1c143a485131269 0x1d2c781470583ca 0x28fc47f8ea08e93 0x39f418b8f9f05aa)) (q (w 0x7bc36983270752 0x1d2447fc4fd120a 0xc9c3a48905031e 0xce43a58fb2831f) (w 0x1c140c789350e93 0x156c00d418f83ca 0xa44783401b8a9e 0x1c166f38eda83cb))) (q (q (w 0x242e12a824f043d 0x18f426e89cb171d 0x1a944d587170716 0x26dc369856d2162) (w 0x404c2e4491793ba 0x100c1ff888294f3 0x68c11a8a7895fb 0x375a11ac1ef0da6)) (q (w 0x2bf41878f7d0372 0x3ad2187c11d0232 0x5f40644a799d1e 0xf140f283ca82fb) (w 0x2e3e012859c9693 0x1b3c39c85771011 0x1dbc5a445778dda 0x202614383c88e73)))) (q (q (q (w 0x32861da82d5063d 0x37ea6ebc2c705c1 0x18f41c585d10d82 0x141c51789ab083a) (w 0x1b4c4db89dd0a06 0x18f455785008ba3 0x27fa38ec71d1356 0x15542bb418f831e)) (q (w 0x2abe2718e849357 0x381c6f3cfe7145d 0xec481b4e179d8e 0x2cae07a8b2a9cfb) (w 0x2aba747cfbd031d 0x384c70385030732 0x2abe0868dcd136e 0x15de4828577133d))) (q (q (w 0x3ad617382410795 0x25aa76dc55f20fd 0x29a47474f71a172 0x385a0c7c18f058a) (w 0x15b408689b713ba 0x1fac453871a9c2f 0x3de619c8fb29d1f 0x3e561628a691f79)) (q (w 0x256a0c7c18f13e5 0x29d45914fb38a2e 0x140c27181989fcf 0x7546e6856d072e) (w 0x141a0ccc2c5060e 0x1ed47c94ff1809e 0x23327ffcb590ede 0x63e0c789fb031e)))))) (q (q (q (q (q (w 0x2352809c55f204d 0x67c0f781eb20a2 0x12b400a8432a047 0x2d4420985cd0b92) (w 0x1aec37886ef09f6 0x409e2ec85930d62 0x1ae435d8e6b1105 0x10dc6934e6b8bca)) (q (w 0x408473f869f023a 0xdf463382a30cae 0x177c8298cbd20a2 0x349e2af81ef0da6) (w 0x1af436f8cb91d99 0x26dc4ee8c8b0d72 0xc7c49a4c8b8dbe 0x155428890269973))) (q (q (w 0x179426f8fe48aab 0x122429184fb1cfe 0x157c38584fd1116 0x1c2e07688e68913) (w 0x83243ec1ad10f9 0x40c2e84ecd8526 0x5400c83fc9fcb 0x409e20c841308d2)) (q (w 0x1ce2816c1f520a1 0x40e607480ef00ce 0x322c48b85d90911 0x15b42c086d303de) (w 0x394480e4489936e 0x20b44528a330312 0x259c3e58e1b196e 0x2d2445c84b90976)))) (q (q (q (w 0x161c5948e810b16 0x157c24487f71076 0x241447389451332 0x16cc49a899312a6) (w 0x245a244c2010ada 0xa8c72a4a3383de 0x37e482890230c46 0x23bc46a833f0abe)) (q (w 0x349c4734e1b8bbe 0x13f42448e1b120a 0x435c0c780ed01ca 0x148c20783fc8913) (w 0x40c1be89fc9a4f 0x322e64585d10e1e 0x3cbc27d840f1f3d 0x322c0fa90130d76))) (q (q (w 0x160427e89dd0a46 0x322e482855f0ada 0x40e45a48fa9025d 0x3a407787f70f26) (w 0x25144cc89131916 0x239c49a899312a6 0x40b2645c0ed01ca 0x17742914e1b833e)) (q (w 0x414432b89031396 0x2414473855f1c36 0x12241a28c8b126a 0x16040c780ed09fa) (w 0x177c5194489a1ae 0x3bc08587389917 0x46457e473981d2 0x3cbe58c84fa9cab))))) (q (q (q (q (w 0x1d7a7d4c05d0629 0x4076244871521aa 0x29fa816c41907f9 0xdf48105045823a) (w 0x12243a6901ca0af 0xda434187108e9b 0x1afc7dc85c9203b 0x407426e506d8d76)) (q (w 0x148c7358437198e 0x239c2af906d09f6 0x13f436981ef120a 0x2042663c5df0b02) (w 0x331c49a501d8092 0x16043af80ed01ca 0x13f42914cc78e2a 0x19c408506d8b02))) (q (q (w 0x28bc3ce849f025e 0x26dc4ee8f990a0e 0x20462b685810e2a 0x207c41984551ca5) (w 0x161c2c580670ec6 0x1e4c41d812f1686 0x19b42b686fb1022 0x254c38a85810ebe)) (q (w 0x364485d84fa88ab 0x25242a986b90d76 0x27f4117862b06fa 0x40c2af89050da6) (w 0x239c489906d08aa 0x3bc07680e50b66 0x1c542c0875f01d2 0x331c1a28cc7126a)))) (q (q (q (w 0x11560c784890e9a 0x1c3c53086310aa9 0x368a244c559032a 0x3e343234555832a) (w 0xdd40b38ea50e62 0x261c0d6894c8ab3 0x364471f89131332 0x25f429188b91cd6)) (q (w 0x219c2ac81950326 0x1aec37784fb090e 0x366485a870f0c16 0x239c36983750abe) (w 0x39427e8935120a 0x156622a818f01da 0x19c02781ad1951 0x148c71f9099130e))) (q (q (w 0x137c35484fb080a 0x13f42818507145e 0x10164ee89b70abe 0x130c05f878d108d) (w 0x16dc28e8b29052e 0x62c0b3808712ce 0x157c0c780e5024a 0xdd447f891312fa)) (q (w 0x2b413f40879332 0x219c0fa8663054a 0x16dc30485531946 0x24c0488f8d12ce) (w 0x2d0c45c819302ce 0x244c04384050f26 0x26641ba855f11fe 0x24d448288e72032))))))) (q (q (q (q (q (q (w 0xf042ac87510e9e 0x3b407780e908aa 0x2fca043c18f01ca 0x4bc2838a2f00ce) (w 0x1476085907c88ab 0x14f2043c0871245 0x14f62af86ef09ce 0x20b44538e1f21ad)) (q (w 0x25146e087e90fd6 0x43470f4559821a 0x21c2ac89228b6f 0xdd43a884888ab3) (w 0x13c76344898abe 0x4344db8e07155e 0x229c70e47318ada 0x1c5475989d50fd6))) (q (q (w 0x4ba3a6c56d021a 0x4262408ce85008e 0x13ec01d89550086 0x1a9426f88a70e2e) (w 0xc1c58e8af90fd6 0x62c59581671022 0x1cc43c9874d0732 0x15b41628dcd021a)) (q (w 0x13f4100848912fa 0x157c1ba89990b66 0xdd43a885548077 0xfa41528f7a8913) (w 0xe2c5a1818b1172 0x25f41ba810d0e9a 0x1e4c482855f0912 0x12244be856d080a)))) (q (q (q (w 0x157c01d83411226 0x39448288e71332 0x21c2ac810d05fe 0x63c07480ef01da) (w 0x34440ca84408077 0x13ec4338d910a46 0x1c3c35886bb0dde 0x299c6cc8a45216a)) (q (w 0x1d3c47383750abe 0x39427e80ed0076 0x2aba01dc559031e 0x26dc0868e071fe2) (w 0xee01d8922810f 0x65646a8a3311bd 0x39fc6fd8035061d 0x47428b8fa10d82))) (q (q (w 0x2db419781ef103a 0x13f449488f9102a 0x2d6a202c5e30a26 0x107431e84dd0a2e) (w 0x10142b68507145e 0x27744db85e30402 0x178c5b68814880b 0x394404089268883)) (q (w 0x22b425c81891ef6 0x1ffc5118b290b16 0x24a449987390ada 0x3734477892f124a) (w 0x65420281030882 0x1d2407680e509fa 0x37ea202c5e30a26 0x4bc3608063061e))))) (q (q (q (q (w 0x8d4220851715a6 0x1c5427e832f03de 0x1104081803b0bc6 0x13f42028793163e) (w 0x24c211ac03b031e 0x237c0ca84058ada 0x2ea20cac53f0abe 0x39fc251841b0012)) (q (w 0x3ee43148623085a 0x37e465e86570546 0x408c47788d520a2 0x8d43a38e5f0a2e) (w 0x1b240728513032a 0xec2f1818f01da 0x8d65c5820c832b 0xbaa20dce490075))) (q (q (w 0x2af481c842d852a 0x11543cd879d0ffe 0x277463580e901de 0x140c270850707ee) (w 0x243449c89b70ada 0x3bba22ac5b30a2e 0x3c1c3fd8489959a 0x296c4ae87390ede)) (q (w 0x3a407785d51296 0x128e14a81250216 0x3c1c3fd848912b9 0x1ce43b7855f1cae) (w 0x7d44a588db14b6 0x128c48b902b033e 0x3a407780ed052a 0x42c2b689dd18d6)))) (q (q (q (w 0x243449c8965024a 0x40e2092c51708aa 0x259448689611296 0x1e4c3fb812f0a2e) (w 0x1ce222ac12513ee 0x28c2244c9611296 0x8bc72189fd0db6 0x239445b81891ef6)) (q (w 0x24e2251c6c91202 0x145c73c84a30912 0x40c2c3858b0a7e 0x4943fb883b08aa) (w 0x3b438a80e509fa 0x63c58f856d0b02 0x49620d81950076 0x67c0fa901311b5))) (q (q (w 0x3b44ee89172056 0xaa434f44558ada 0x236c45990510cae 0x14fc25c890d11ee) (w 0x3b42c3858b025e 0x386c82b44898ada 0x40c47b88db20a6 0x20ec2c384890a7e)) (q (w 0x145c19e84550f26 0x4946f487470bb6 0xec364841b0ada 0x4960ca818f01da) (w 0xdd42af818b15f5 0x1d2c49388db0656 0x39242b6851713ba 0x2ca4458419581da)))))) (q (q (q (q (q (w 0xdd42af8da30326 0x23dc4b288db0656 0x15b40ca883b124e 0x1d2c28b80ed1c92) (w 0x11564608e0e832b 0x1d5c46a8f3d0abe 0x6546f485db0656 0xec09283c10e96)) (q (w 0x2a32092c18f01da 0xe4c6e08d8b0fca 0x1d244fb41958ada 0xeb2244c10d032a) (w 0x3b1a251c6471d4a 0x4344db8e071f22 0x64c25145558ada 0x15543c98b431162))) (q (q (w 0x13ec2439049092a 0x366438786bb0dde 0x23dc46d855f06ea 0x27dc3a585171086) (w 0x16cc20d81950912 0x3bc076803b01ca 0x494086818f01d2 0x157c1ba84548077)) (q (w 0xe3c43541258e8e 0x27ca0cac3cb078a 0x157c2bb403b8076 0x23444d588de8837) (w 0x106c4be445591d2 0x63c076803b08aa 0x11563768eda8837 0x157c4448d232025)))) (q (q (q (w 0xec4cf44878dda 0x128e20e8b188913 0x140c282856b2039 0x7dc69384fa8aab) (w 0xafc52c83150d86 0xef43678f450abe 0x367c4858636857f 0x10dc2048e7506d2)) (q (w 0x157c37684fb1c7e 0x157c27d84470bca 0x367c72281648ab3 0x7ac1fe8369027a) (w 0x156420784091122 0x157c37684fb1c7e 0x1c5e20484fa8aef 0x25c79d836902d1))) (q (q (w 0xffc43387250cc2 0x220c6c985c90856 0x1b0c35f84e909ce 0x1b3c0f785e50ab2) (w 0x25e48284870abe 0x6240b4c94d1171 0x261c3058609035a 0x240c1b48e571b3e)) (q (w 0x3e7c20784fb0d86 0x157c3768581057e 0x25c4898999120a 0x39427e8097068a) (w 0x63c3858d6312ce 0x8f204bc41b0912 0xda46cf8b270c6a 0x364c392866110ce))))) (q (q (q (q (w 0x137c35f84e7205e 0x1bb42f285770d86 0xafe48284550d9e 0x13ec7bd84092111) (w 0x155445c84df0312 0x157c37685b300da 0x20bc1758967120a 0xafc48982951bb2)) (q (w 0x266407480ef01ca 0x4346b1894512ce 0x25c19f8935058a 0x63c244870b1ac6) (w 0x1cdc22a40978836 0xec482899f11ce 0x25e04b818f01da 0x236a01dc03b1646))) (q (q (w 0x15f473d42bf81da 0xafc47b84548837 0x63c01d87350a2e 0x18f44d3403b812e) (w 0x15f42ad8830812f 0x36546848e150af2 0x1bb447687371c52 0xec491418f8d9e)) (q (w 0x140a15fc03b13e2 0x121e2b8845589c2 0x3dea244c4e31dad 0xafc4ff45558312) (w 0x182c25c8f50857f 0xa5414c88aa8ab3 0xcb40898f888aef 0x182605280c88227)))) (q (q (q (w 0x430c41c80e515d1 0x19363e7864c8e17 0x1c4c378862b1f39 0x2ab417347318e1e) (w 0x1b4486d4739841a 0xb9c1648c4e8e9b 0x75c84e812a8ea3 0x36da3abc10d058a)) (q (w 0x4aa3f2c12b16de 0x207e076881194d2 0xb82418c2c5021a 0x1e4c53289b713ae) (w 0x24d2419c12b0f2a 0x174c6aa48919062 0x157c0c587308ba7 0x22b607688329157))) (q (q (w 0x230635a86c3062d 0x6123abc0ed0ead 0x2a4252817f0a72 0x14e60868b42894b) (w 0x23561b983a51c9d 0x11a446fc4e70d89 0x33620d0c1a10346 0x1b1c46a83a50c56)) (q (w 0x23a61a886c491ab 0x22f646988311179 0x5411e840111d1 0x16542348019001e) (w 0x35cc7148d9d0af2 0x234e3638da50dda 0x684231857d2145 0x222438788d31c2a)))))))) (q (q (q (q (q (q (q (w 0x369468286ed1bbe 0x145c3fa41a18d8e 0x367400c800f002a 0x234e0d0854f1a0a) (w 0xb6220dc6590835 0x1b1446983b7077a 0x100c36384690802 0x64376800f002a)) (q (w 0x34140d0854f0836 0x100408084fa8343 0x11a400c800f002a 0x32d21dbc62f204e) (w 0x214c3e18b5518fa 0xb140d68bdf1af6 0x1ab4573440383ae 0x213c3058c708837))) (q (q (w 0x195c3ed8699012a 0x37a45f383db05be 0x1ac27248d38bb6 0x3b040d6885b0412) (w 0x1d5c18388e10fce 0x23a608682c503ae 0x23e60768ffb1969 0x21d247fc98311c6)) (q (w 0x22ec04a8b430b1e 0xeb400d8cb30caa 0x182c827862b0e1e 0x163e46885db0df6) (w 0x1c4c3868c4d0035 0x23e446888d30b1e 0x384a00dc5db035a 0x29944dc89b70332)))) (q (q (q (w 0x3b409587950f26 0x26244c288e10ada 0x43447488ff0036 0x6e16288bd13fe) (w 0x23ac47d840311f9 0xdd470787310c16 0x6c2af81250316 0x4963668b1e8037)) (q (w 0xd8c3cd88b30261 0xb9c195904b0fba 0x6b40768517163e 0x210c092851711b6) (w 0x66628b895c824b 0x49600d89ff024a 0x23bc358832b2095 0x62c1ba87310e1e))) (q (q (w 0x6e00d81250abe 0x1a8434c84a7001d 0x2dcc1b983db0392 0x13d42d485b10d72) (w 0x38146af854f0ab6 0x49661086230bce 0x6e092851b0035 0x3a8a092c2c51dc9)) (q (w 0x163e18f82c312ae 0x3b4398d04d0261 0x22ee2af8d9a90eb 0x188c4f684f50b51) (w 0x23467038ee0917b 0x3492469c2c5103d 0x195427a90270dde 0x23863118d651ab6))))) (q (q (q (q (w 0x2e3418386a90b75 0x145c47b90a48b77 0x285435685ba91d3 0xc246688c028b77) (w 0x35cc73d838b0c7a 0x2c9438648eb83ae 0x36a435e903e91df 0xd9c5fb8ce109ee)) (q (w 0xd9e1b7833519c6 0x357c45ec6b31179 0xcd41b385e711f7 0x1af4477436793ee) (w 0x13dc6d488ef85fa 0xdbc19a8bf70ab6 0x23fe6d382e691fb 0x12da485c57d1ebd))) (q (q (w 0xdd445549258166 0x24a61d88d9c9157 0x75c2ddc10d0b75 0x252606c8100925f) (w 0x3aca4abc5d91e99 0x407c60e47df8fbe 0x26ae0d688749307 0x246a4eac0ed0261)) (q (w 0x1002201c90d0806 0xc9c631446988d2 0x27c67328c1c93db 0x4152092ca170249) (w 0x63a485cd9d1216 0x1f2c435418f9992 0x28562a3858c90d7 0x2fda50bc2830791)))) (q (q (q (w 0x16442504a3186de 0x309c4e88ef09467 0x296e2078eae94b3 0x347a50bc395142d) (w 0x3b4212bc0cd04ae 0x291435c837306de 0x8f21b9c6231a4a 0x6340664a618552)) (q (w 0x29a60758c6494cf 0x1f2a556c10d124d 0x3a04557cb490ad2 0x2ba60728e3e957b) (w 0x34ec3e4834b0735 0x1f2435290328697 0x2c6630585a895f7 0x31ca592cce311d9))) (q (q (w 0x26b4385887d0d76 0xf141488f528e17 0x12fc50a487d8796 0x157c07e8f56942b) (w 0x2db641a854c96b7 0x6b477287511071 0x2e2e2af8f548ea3 0x30025c6c06b1ded)) (q (w 0x1ac5534ba980d6 0x190420f89ee97bf 0x27744db8a0297e7 0x1dc427185049407) (w 0x20a45734c019dee 0x162c63a84971142 0xa2c1e54c038ada 0x107427f90a0983b)))))) (q (q (q (q (q (w 0x31361678e629843 0xbb636282ed1c7d 0x162c2c3854317f9 0x319631f8d6898c7) (w 0x3c42635c7cb10f9 0x1cec46b410f821e 0x31c650a8c6a91af 0x1dc2639c10d1b11)) (q (w 0x405263ac0ef01d2 0x1cdc84b4c7d8996 0x32a640687b69947 0x32f62f8840d089d) (w 0x2bea5c3c5f1170d 0x6cc5c74afb93ba 0x17c455a4b8f954e 0x120c23f85a8998f))) (q (q (w 0x3b43824cc989ae 0x42bc107831e8e0b 0xb9a668c6c10d66 0xb8a671ce7f01ca) (w 0x2ba616186c315d2 0x2daa688c38f1589 0x47418f4b6b89ce 0x1dbc08783029a3f)) (q (w 0x43e1c68f5316b2 0x3a181c0e913a1 0x141a691c4c9099e 0x39a2693c10b0846) (w 0x309c43e4d5589c6 0x108c38f4d5f8256 0xb1c3d8471f8216 0x36268538d5e8f63)))) (q (q (q (w 0x2e7a6cac2971e3d 0x7dc68f43a18742 0x366e28d89669a3f 0x36963a3874f1289) (w 0x37064b3874b1271 0x100e4af840312b9 0x246c4b583930249 0x4964af895d121a)) (q (w 0x25942b6839320f5 0x256c486891b12d6 0x259c39a874712be 0x37e668290629bd3) (w 0x182c3ab8d9911b5 0x257c49c84031186 0x246c6e08d9b121a 0x6c46a8d308807))) (q (q (w 0xcac36686dd0bf6 0x256c47b8939124e 0x246c2018dc112ce 0x29d40d085fa8037) (w 0x259c1e082ff067a 0x6c092801b1b36 0x1f42092c01b1bd2 0x1c2a201c29d0eda)) (q (w 0x1d5e3dd870b94ca 0xa2c3ca89ad0c3d 0x82230fc2eb025e 0x40c2c781cf0eae) (w 0x1dc443183b90c3e 0x252c37d80e901de 0x236c2af81ad0b22 0x157c8288b371356))))) (q (q (q (q (w 0x19b447b89ab11b6 0x47404587f48b1f 0x2a425280c70232 0x414415483b90312) (w 0x23dc07688db0abe 0xa2c3b790cc894b 0x8642528a712192 0x13f42c7806300d6)) (q (w 0x1b340d6894b12c2 0x25ac2b688c312ce 0x108c4d944a592b6 0x12942c7c10b00ce) (w 0x259c0d0896b0ada 0x1c2a0d0c95b1186 0xf2c46d87f90abe 0xa544ae8aa101da))) (q (q (w 0x3bc3088d10894b 0x28dc5e3823901d2 0x12944b2461f9712 0x257c09289270342) (w 0x366c461895d121a 0xa5430f41258036 0x25ac4b2856d0c7e 0x6b409287350e8e)) (q (w 0x25844a5890d1186 0x259c4af895b12ba 0x6e48d8d9b0036 0x6c092c51312cd) (w 0x2bd427b89f08037 0x1ffc63541a1978a 0x2c046c58d2c894b 0x292a30fc56d021a)))) (q (q (q (w 0x285c2b48e81071e 0x1ffc4238a8d1dde 0x1e744db89dd0eca 0x107c3c987990f36) (w 0x1c2e2b689b3025e 0x2964546838f1dd9 0x20043ce89b713ba 0x3fa23abc8471076)) (q (w 0x162c74087ad0936 0x19c03687570ad2 0x1b340d081030e16 0x15b430f8927064a) (w 0x19b41b388e912d6 0x16444a588f712c2 0x85446d890d12ba 0x256c4b3851b1186))) (q (q (w 0x1fdc3c98d5e8343 0x25ac47585651c0e 0x434497861f0846 0xcec49c892703ae) (w 0x6842fd896511fa 0x85428d88db1186 0x25844ad89670036 0x24344af895d1296)) (q (w 0x1fdc41d8abc8343 0x169c57d88db0e17 0x249c33e83250976 0x146c14a88c30c0e) (w 0x25ac4b2856d0c7e 0x6846e087350e8e 0x256c4b0894b121a 0x6e00d896712be))))))) (q (q (q (q (q (q (w 0x6a0d0c1f312a9 0x1fdc1e2401b824a 0x249c1c98e170eaf 0x146c15f833b1186) (w 0x3ecc3a3801b0bb6 0x23a44b547bb92ce 0x259c28d82bf0f76 0x22244c147bb8036)) (q (w 0xe2c2b28f0a90c7 0x412432f90371582 0x249c431854f0ab6 0x25ac4b28cc5052a) (w 0x1b2447b890d1186 0x6c15f87bb12ce 0xafa46ac9670a36 0x6c4b388e98a36))) (q (q (w 0x7d47f28bc49237 0xf2c47b87f71596 0x15b400d82cf19a6 0x181c4934983852a) (w 0x26ae4b282951186 0x296628d89f19086 0x334c2ad84f711dd 0x240c56548ef97ee)) (q (w 0xb3c42189831202 0x6c36488ef14b2 0x24061c58dfa91df 0x146c477832513e1) (w 0x259c3dd88d51236 0x1fd246ac9671f66 0x2b2c4b8889b01ee 0x2f847a2831703ea)))) (q (q (q (w 0xafc3648325059e 0x24541c989088feb 0x242636c85a691df 0x23bc48ac9ab12d5) (w 0x1fd600d838b0fea 0x318a477c9151219 0x288c6aa89158ee2 0x19c3fb87ff136e)) (q (w 0xa5458d83c900d6 0x230c4b589650ada 0x25844a5890d11b6 0x1fd447782cf064a) (w 0x6c36482bf1212 0x1eec4ad851b0e6a 0x37043ddc96711aa 0xafc47e89388feb))) (q (q (w 0x6c4b387f50f76 0x23a23fac9670a36 0x1eec3fa874706ce 0x259c289801b12ce) (w 0x1ba41cb871a8037 0x171c119823c86cf 0x1ae437986f518ce 0x1d0c3298d291d86)) (q (w 0x3fc5df42338756 0x95434086368e37 0x2e0466c85cf0b4a 0x1c622d2c33b1786) (w 0x1d1c4704681946a 0x133c3358e928f77 0x1bfa335c22f08b2 0x26fc38147f58c16))))) (q (q (q (q (w 0x238623e808891ab 0x1954285891f0865 0x23a62e485cd0636 0x17242e3805f03f1) (w 0x1ac435b8b2683f3 0xd7e1af8ce08d6f 0x19ea477c6b3158d 0xc9c53648fd9f92)) (q (w 0x246e02f831e9213 0x2f9a48fc51321a9 0xf3e19383cf14da 0x94e2d582531da1) (w 0x2daa4b8cb39062d 0x17c42d849838aa2 0x8409549ab881a 0x108c2dd49f1825e))) (q (q (w 0x27c43b845bb83be 0x1fec4dc87971826 0x11c74d4a598fee 0x15ac4f8812f1592) (w 0x1e5c5118c130612 0x1fec3ff89b91c26 0x4346c083c50fee 0x31fc61f8b5894db)) (q (w 0x1c44376875e94e3 0x2eb451d4a758e26 0xd4c1c24a8d838e 0x150422b415982b2) (w 0xa1c14487ac86a7 0x2af625f8bfe9543 0x2a2257ac5d50b59 0x93411e8b1706a2)))) (q (q (q (w 0xeac5f483f107da 0x2a261b0816686a3 0x7d441b827b1d19 0xb546704b01845e) (w 0x16c258dcd6107e2 0xb840d286a70fea 0xb143ef47f585ce 0x1d403e8afc8fbf)) (q (w 0x44c19681ef0442 0xccc3df8fd080fb 0xcb62f38dd28227 0x2bf636387350ccd) (w 0x68c0cf80131c79 0x1bb439b8b72833f 0x2a8e5088aa28347 0x23b6476836f1649))) (q (q (w 0x4c00b800d12a9 0x4e4058406801b 0xf12592c7610e55 0x14243c84b378716) (w 0x14260d98a65135a 0x343c8c51711ed 0x2ce614a8c86801b 0xb143ea90910fb5)) (q (w 0x2e0614c83ca96d7 0x19a25c4c2c519dd 0x2efe2e685c704f2 0x1fac42d88a71e19) (w 0x253c1f64bc38fce 0x5724a7c72f07e2 0xa5c33f4be98122 0x145c4aa4bff8986)))))) (q (q (q (q (q (w 0x321e0838e949827 0x15142a0856b1495 0x2cb40d88f6699a7 0x119c609904899b3) (w 0x119e006845b08c2 0x14fc2a48ceb09f5 0x33ae1678e609827 0x14125dac24b1769)) (q (w 0x1bcc46f4d118d4a 0x8bc1d7838491bf 0x7b410d4385869e 0xcc22743af8646) (w 0x16a412a84830392 0x16c5af4d29958e 0x16e1678321170a 0x343a698c0e90ecd))) (q (q (w 0x1822687c5911e26 0x28145d7460980e6 0x26fc7b44a058e06 0xe346694d5f94ca) (w 0xf142c6858b04c6 0x40242444cd38796 0x98c1cf44899f26 0x3a40d690c8873f)) (q (w 0x2a160388a849b33 0x24ba6cdc5450b19 0x16441ad4dc1883a 0x12a4063435b83ae) (w 0x374e0c984a981a2 0x20f26f4c7551aad 0x2dbc0974e059abe 0x37a2707c10d15c2)))) (q (q (q (w 0x16a26f4c6cd0656 0x38762f38e1b8c4a 0x1bf270fc2a506c1 0x2d544db88991a22) (w 0x42740974e3d8faa 0xb7c35388549c8b 0x214c4278b55112a 0x3a727c60d1af6)) (q (w 0x39462ae85511ba6 0x394e2ae8551001d 0x3ae2730c0ed05cd 0x3ddc14e4e63893a) (w 0x1e3c3b787d30216 0xf2c1e282630f9a 0xf14131822c9ccb 0x12642634e698796))) (q (q (w 0x59a263c58d0b0e 0x2bd21c0c15f0702 0xdbc6e24af58b26 0x3a6e31690049cd7) (w 0x3a8e22c84630ac5 0x2832665c56d1995 0x2c2c2834eaf9a86 0x2c2e08689b71d8a)) (q (w 0x3b0e5d78fc90cf1 0x75c7d68bc31be1 0x2c043028e8c9787 0x240804b018a16) (w 0x2b6656c85849be3 0x33965a184c319c9 0x2dee3638b7b0129 0x3a7e44c8e9f1119))))) (q (q (q (q (w 0x38c60d78e311905 0x2e5c08481d52139 0xa5c7644ed18d5a 0xdc432b8b3c9d93) (w 0x22144d44ed786c2 0x2a741538360910b 0x221254ec9210316 0x2b3a442c56d021a)) (q (w 0x34aa52aca551c3e 0x2f9c6604acf899e 0x18947a54cc1854e 0x387e870858c9a57) (w 0x329a76dc1c1198d 0x3eac3994ee18da2 0x3bbe3138f4a9ddb 0x2e02778c9a31495))) (q (q (w 0x3c22512d003144a 0x3c2631f8a7b13ba 0x95a660c74f1981 0x95e152818d0152) (w 0x32f2682c7371a09 0x13ea785c0770852 0x3c3620684e901ea 0x37c2788c6e51495)) (q (w 0xd841f44df18022 0x3cf605280cc9e3f 0xa945fc836116a5 0x31be3a18c6e96a7) (w 0x124a26dc4db0925 0x2b027a2d0270c4a 0x1bb43968e1504f6 0x293e5278eac9583)))) (q (q (q (w 0x31da70ac6e11c41 0x19a263bc9ad137e 0x17647da4f4b84f6 0x3bc6984f558b26) (w 0x280e2b68a029a63 0x9361a7824d04e1 0x3ca2138c4d10c11 0xd3e0c48bf90746)) (q (w 0x4fc18f80b502fd 0x37ac24940b585aa 0x231407688dc8c13 0x94203491d923a) (w 0x1404354804c9bd7 0x13653d89b70a0e 0x23e20a808f0925 0x3ca6369842b1e59))) (q (q (w 0x1dca275c4eb156d 0xc4616782f70622 0x7d44c0827b063d 0x221c21947738da6) (w 0x12b4302811b0032 0x4444085c9063e 0x1b1458b83570dee 0x1b4c2c982cf09d2)) (q (w 0x221e1188237002e 0xd5444380f70621 0x1b4c27486c506b2 0xbea188c2cf0b26) (w 0x16ac12c835981ee 0x164c0fa823d0386 0x221e1888017059e 0x1c9c2d586271e95))))))))) (q (q (q (q (q (q (q (q (w 0xc6c362823d05e2 0x36406e8773063e 0x12b41888017059e 0x164c44385c91102) (w 0x96417d40dd8da6 0x6212cc1c30b56 0x39b2377caeb0dde 0x10cc36286ef19fe)) (q (w 0x301c3b9811b01c2 0x12b406e8259047a 0xc4444388810b92 0x164c3698011002e) (w 0x386c00a40dd859e 0xd5c36284e7204e 0x1714219805d063e 0x319c6a6823d059e))) (q (q (w 0x1954369800d0b26 0x7dc0e3895481c3 0x16b451d83fc8623 0x1a0c19d831086af) (w 0x3842e681f706ae 0x1b4c006859301ba 0x7dc1ab8c7b0b52 0x3742c980e10b9a)) (q (w 0xd5a070c6d3001a 0x171c0fb83ff038e 0x3406e85930b92 0x71c23343118da6) (w 0x13cc2d6435786ae 0xed436281c304b2 0x1dcc18f86050e4e 0xd5c0fb888100ba)))) (q (q (q (w 0x3406e82cf0b26 0x255212cc3110da6 0x10342d486830676 0x9640708f290822) (w 0x38606e85930622 0x342c980dd06ad 0x1b4c2188f2c81bb 0x164c07080dd04b3)) (q (w 0x38607c804081bb 0xffa188c3a91bf5 0x175c4b343ff8232 0x19a206ec0dd0baa) (w 0x1c42231c6f908c6 0xa0c11644f38ab6 0x1bbe3698d1e8b8b 0x3e343df81c3182d))) (q (q (w 0x1c6653787188df3 0x1c9e32f88df0029 0x3d546d0904109e5 0x164c369831f076a) (w 0x18bc37681f701ba 0x22062c98da08ee7 0x255a279c6ed09e5 0x2204279904104a2)) (q (w 0xb5431780dd0b26 0x148a128c0150ee6 0x173442585d71bc6 0x94402e8117023e) (w 0x7dc2c986d30c5e 0x212c4b34117802a 0x7dc36985cd0bae 0x1de44a242518b26))))) (q (q (q (q (w 0xb0c1c583ab1246 0x7dc0998bb7062a 0x94612884668267 0x18cc279d0270b51) (w 0xb542de8661047a 0x1d1484a831f0e56 0x1d162c986d30756 0x301c0dd8ca10479)) (q (w 0x1dce36985d91b7a 0x409c3b983451431 0x5402e874501ba 0x944006851303ee) (w 0x365c6ad474588ce 0x148c220902715ea 0x10ac21880dd0e8a 0x10c6233825100ba))) (q (q (w 0x146c0a381331435 0x15740c884da8267 0x92c11886330266 0x3740d2804b0392) (w 0x17402a842b002a 0x409c233825100b2 0x2c92099c4310a2a 0xed441b90950652)) (q (w 0x16bc2d686330b7a 0x409c28d85150266 0x540fb85930da6 0x94402e800d022e) (w 0x1d208bc43108ce 0x45c2ec8f8b0376 0x34128805d0862 0x1214304407588ce)))) (q (q (q (w 0x45e24784910916 0x409c2798db315e9 0x356a099c5d50b26 0xd120a3c4910916) (w 0x64618f8315059e 0x292a128c40d1ddd 0xf14381826308e2 0xca663f8c3f0796)) (q (w 0x66e0f18ca90335 0x121622c845d0afd 0x2ea4245c51d1669 0x1ae437a8f4c89b7) (w 0x26a41368d008a2b 0x15fe09f818284db 0x1d322decb5301a1 0x1d0c49446098e76))) (q (q (w 0x92612488e08e8b 0x2a323a6c3a71211 0x17a4567477381fe 0x1be61d386f8906f) (w 0x22aa06ac7a501a9 0x1cd42d247a58e9e 0x8ce36882328b4b 0x66a440c0fb1da9)) (q (w 0x17fc326419b809e 0x139616284e48c9b 0x2ee2443c6b120cd 0x1d3c1b948ab8312) (w 0x237e0c98b5286e7 0x4322470c29320e1 0x434468490981d2 0x248e2378e8691a3)))))) (q (q (q (q (q (w 0x23a2115c22b1541 0x29943a848e98da6 0x8ae1158e8a8ea3 0xca2494cc3d14e1) (w 0x3a941c04329987a 0x17f437f49579b76 0x26062058d2a8bfb 0x286e36883b517d5)) (q (w 0x2ef251dc00f08cd 0x1d546e74a6f845e 0x1b8c293870094e3 0x2643168492951b) (w 0x2a860868a0a8133 0xc5a55bc2410b35 0x1df2567c3211f1a 0x4d40a84b258dc2))) (q (q (w 0x24c1384b538302 0x940108daa84e3 0x3b04570820916d6 0x6b42c882c503ae) (w 0x2a0e1958a82976f 0x4346c18e630a05 0x2ef673f85ac9773 0x8f2603c1c10832)) (q (w 0x305e36082d51eb2 0x336a61ec3691b3d 0x3bc2724ca180da 0x1d943f18a65196a) (w 0xc1c272c7e710b6 0x32a6074900e90b7 0x2d4267fc5b5145d 0x2976199822314ba)))) (q (q (q (w 0x23a60f7900d11d1 0x12b48068b011d6d 0x272c4418a3f1c02 0x423419786c105aa) (w 0x211c5014a3f83de 0x892580c7930f3a 0x1745594b518382 0x43e0ee810e9a3f)) (q (w 0x2f0e086856d1785 0x34ae37981411dd9 0x2dea6cbc1a906b5 0x1cb25bdc73d0ca6) (w 0x7ea6d0c6f30af2 0x332699cd33213e 0x50c0ae448f891e 0x36120a1c0c117f2))) (q (q (w 0x206c16a86f709ce 0x1b4c6338d91047a 0x26041288593120e 0x102c7c385a88def) (w 0x241e7558c629037 0x26060788b350ee2 0x35026d6c8011b59 0x350630682f9034a)) (q (w 0x2e360958b8d0261 0x36ce145861b16c5 0x159c22b8bfd1b35 0x18ea6cdcef50ad6) (w 0x9b231dc25b0922 0xf1c77d4dbd8ada 0x202c6f543c7871e 0x14746278e67171a))))) (q (q (q (q (w 0x190c0e985b89bc7 0x36be2b68dae83a7 0x366a700c2cb19dd 0x76c52cca2314b2) (w 0xa241e487e10ffe 0x29643ff41db821a 0x43485447e1821a 0x26dc568830494b3)) (q (w 0x7cc11e43059372 0x35865e08d6095a3 0x3652530c2b514c1 0x3c646364e1b863a) (w 0x26dc4ee8a171e3a 0x20f441d8801137e 0x3c72731c6e1108e 0x285a67bc28b19ee))) (q (q (w 0x28d46de4e67946a 0x288c5014e87942e 0x3fe2745c7f70ffe 0x18b434d4ea58a92) (w 0x159c2708a208c5b 0x223e4478c5e9d6f 0x1f62ec81bb00f9 0x10e404280351d4d)) (q (w 0x87480082ad049e 0x17485b81bb00fa 0xd60f78e090bb2 0x1f611e8b1715ed) (w 0x16a4042c48d158d 0x176637687608873 0x2bde2a483290b19 0x382661f8c7f1cd1)))) (q (q (q (w 0x1bf256bc6d115ad 0x11c62a2858508e2 0x2eea2c2c4e91c7d 0xc625ddc2bd09aa) (w 0x2d423a6c74d182e 0x96c5d94b5180fe 0x7fe02981fe84b7 0xfc21f0c3e10f7d)) (q (w 0xd7e3aa83ed06be 0xdbc660823b19c1 0x29145fb423b8572 0x2aee3708aba948b) (w 0x27ca5d9c7bf13e5 0x18fc33e4bf786de 0x3a9e232899c9cd3 0x16742cd84771bc5))) (q (q (w 0x378e01586ea88ef 0x3b061b582b107dd 0x3b5636786f30e59 0x37be5cd8def05f9) (w 0x237e1b088df1ee9 0x33ba1aac3550479 0x275e6c5856d13ae 0x60a3bac5510ee9)) (q (w 0x15fa6c5cf630afa 0xac65fc82b1075a 0x29e22bfc08b0195 0x7bc6fd8de5006a) (w 0x29e67e087c8806b 0x1cba44ec89d13e5 0x4742334eed82e6 0x2fbc1d6835e9ddf))))))) (q (q (q (q (q (q (w 0xd7e3c883350eaa 0x25923c8c5b51d8d 0x27cc1af8bef8a2e 0x3ec07a846686bf) (w 0x2a963708aa49deb 0x3e6a42dc1d710b5 0xf4434c86a104f6 0xb142728aee87a3)) (q (w 0xe1c1d48b1a89cb 0x2c2472f8adf1aa6 0xb6c19586cd1506 0x14e2541c8f70eaa) (w 0x2b7e0868e070f26 0x22c43b58b098ada 0x24343aa8b1b9966 0x187278cca83124e))) (q (q (w 0x138437f908708e2 0x22343ea883b083e 0x4347038b1d15f2 0x252c28789590ada) (w 0x75c37082c512c2 0x2a0c493895f176e 0x145c486835f17de 0x3c641c58e2a9e5b)) (q (w 0x359431e865706c2 0x1b8454d88db11ee 0x38ae5418927058a 0xb14561856d0ed5) (w 0x2b0c1c58b1a9587 0x3b5a561c7550dc2 0x38ac5618b1b87b6 0x236c48686fb11ee)))) (q (q (q (w 0x249c16286e11536 0x326c3aa8d531506 0x38ae44289589587 0x385c3b54ed78a1e) (w 0xaf44588b430f26 0x3b5c1c5830107de 0x23dc3aa85971636 0x1b8454d88db0df6)) (q (w 0x4192180cc9b058a 0xe2c76b4f198d0e 0x195c1b08f1907de 0xc044ae8d650b26) (w 0x3cb46a98c9b1586 0xb6c3708a9b11b6 0x249c16288f70eaa 0x24341af8bef1506))) (q (q (w 0x1bcc82443018a2e 0x189c1d28a2b1b7e 0x2f7434c869f0a3e 0x179c36388f70eaa) (w 0x1e6c7de876a9587 0x236c07689e50fba 0x2f7616288f706c2 0x27564f28b6f13a9)) (q (w 0x1b044ea8b2711b5 0x338478c8219162e 0xb6c1f782bd0566 0x196c48682c511ee) (w 0x2b0c32d8bdd0762 0x249c3aa895d0bce 0x1392561c96b1506 0x196c4af83611876))))) (q (q (q (q (w 0x257a272c8f70ca6 0x1ae47208ee516d6 0xb1403583b11456 0x2dae3aa82bd09ca) (w 0x257c3ed81d719ad 0x28ac35c8e411dca 0x2dac1d881ad058a 0x13963aa82bd09ca)) (q (w 0x14e44ac857b1921 0x22c2515c96b11ee 0x25ac3638a2b09ca 0x1e545328ee489cb) (w 0x2d4a272c2c509ca 0x1ea44ac857b0762 0x23e43ee8103021a 0x236c076854913ca))) (q (q (w 0xc044b58ac309ca 0x2a0c49382c5121a 0xd7c28b8bef0a36 0xe2c3658e2a8603) (w 0x38bc1f886dd12d6 0xc0419c82b90bea 0x2fbc54189270eaa 0x236a180c35f0a2e)) (q (w 0x1b2c1ba89591062 0xce415c8c6907e6 0x129c82443f38eaa 0x153c2ad86990d42) (w 0x179c1b98cc10c46 0x1dac47b87550036 0x249c180896907e6 0x2fbc1af85171506)))) (q (q (q (w 0xc0628b8e0313fe 0xd7e48681ad1cc1 0x36dc1f9ce5f124d 0x1b72272c0ed0eaa) (w 0x1e6c63989590d96 0xce43aa85f50fba 0xfce3aa84e507e6 0xfce1f9818b11b5)) (q (w 0x4bc46d81930431 0x1fa4532879b13ca 0x4340eb83070fc6 0x1e6c23b44e5858a) (w 0xd7c3ed87dd109e 0x6b46cc818b11b6 0x249c6f4895d0b22 0x354c4ac895f09ca))) (q (q (w 0x24344a587550a1e 0xd7e28d830107e6 0x63446d821913a9 0xcac49382c50316) (w 0xc041f9890d06be 0x19321afc5170a36 0xd7c4fd43f38c96 0x1a94579435f8a36)) (q (w 0x363223bc56d1416 0x11dc29f8a450bea 0xdbc11d83eb0716 0x236a272c3350eaa) (w 0x1b840c5857b9c42 0x23dc08684e512d2 0x1396289895b0ada 0x236c00d8e1512d1)))))) (q (q (q (q (q (w 0x249c6558de91cbe 0x144c4ad856d09ca 0x2342272c9fb0eaa 0x73c56f46cb83ae) (w 0x5d4619827f124e 0x329c32d856502e6 0x258c1f5836b0f7e 0x38bc344890d0762)) (q (w 0x13944b586c71c6e 0xcd43aa851711ee 0xc041af89f313f6 0xc065f789c90a36) (w 0x216a1afcaa31cc1 0xc044cc44e5858a 0x216e0738fc68d13 0x31245048b4b05f9))) (q (q (w 0x23cc4f9436f86de 0x115c755906e91e7 0x604259817e91ef 0xc8619089f282ff) (w 0x119a164c2c91da5 0x119a08dc11f0236 0xacc74d411f8232 0x14c02883148567)) (q (w 0x275662a89f291f3 0x2f9a515ccab13e5 0xd845b24a45a0b2 0x2a0e0c582a719c2) (w 0x2db2551c53f1c7d 0x151475d4ac39d02 0x1d543a0866895bf 0x164c7e28af48cd3)))) (q (q (q (w 0x373a5a5c1c90baa 0x23f41e54b538e96 0x20a420d82de91fb 0x38d445388a116aa) (w 0x175437b89688837 0x67460b88e88def 0x319c19790070d1a 0x35720cec5930baa)) (q (w 0xe2c474c1f71f52 0xb0c16b877918f6 0x1de60d280dd13e6 0xf125b2c6c91fb9) (w 0x46418c838b0d02 0x1b843bc8b6507fa 0x16a42d5803f1ee2 0x18f436486830db2))) (q (q (w 0x17542c980951c82 0x13bc59d872087fb 0x11fc08c8ccd09f2 0x1b242d586a118f6) (w 0x3740ce8f190caa 0x1a062ea8593012a 0x8f481684eb0031 0x1b2434086270c4a)) (q (w 0x164c04a865518ce 0x106c46e44eb8baa 0x94c0d28f7102ca 0x2aac30585ab0ba6) (w 0x361436f853b12de 0x13e427a84ef204e 0x17418f841d0716 0x13ac0fb82591aba))))) (q (q (q (q (w 0x1954720863d0d92 0x17542c98095033a 0x13ae1fe80dd13e6 0x189c0078ab90479) (w 0x13ac6ad832d1c3a 0x67432a8c670d92 0x3742ea8593012a 0x31c0c488dc865b)) (q (w 0x2ddc02c841b1576 0x3dc423f84d904b2 0x1a841298c7b034a 0x10742d485ab0886) (w 0xc2c11e884b0c4e 0xcb416182d705aa 0x160436483fd1ace 0x19546338e410c7a))) (q (q (w 0x164c04a819d1e32 0x3406e89f30baa 0x2b4c220419d8dee 0xc34099801884a7) (w 0x1b2439084630de6 0x2d2c118822f0b26 0x1b6476a425981ba 0x10c41de8a190af2)) (q (w 0x3574217805d0c0a 0x8bc12c846703ee 0x94c4ff81231696 0x17542c9809501ba) (w 0x38142c3430b833a 0x143c28b830a865b 0xff636c872c8617 0x25cc1e586a71451)))) (q (q (q (w 0x694305857712d2 0x3744f98af50382 0x10be18584171ab6 0x8645e8893b0a41) (w 0x6942178911116e 0x146c0e78af50382 0x116421985cd082e 0x164c2ea86c90012)) (q (w 0x866185850f033a 0x5bc0ba83fd1439 0x1b0c10c80d10196 0x1f458b83b50582) (w 0x10cc2e68bbf03ea 0x18cc0e080330a1e 0x105c6648d5b15ea 0x164c3648459028e))) (q (q (w 0x341e085810baa 0x2b741858009033a 0xc2c0ce85d50b26 0xafc4ac407d8a2e) (w 0x143c06e807d028f 0x1f658f851b0a2e 0x145c58f8de91272 0x1f603e89f482df)) (q (w 0x357456e825908c1 0x164c334860508b2 0x1d043a5800d0baa 0x10ca0cec32b1ace) (w 0x198c13d884b11d2 0x143c28b819d03ea 0x28fc01a419d8656 0x674195800d0baa)))))))) (q (q (q (q (q (q (q (w 0x164c04a816f00fa 0x1bfa01acb1f0baa 0x284437f407d8d4e 0xd601a8e48812b) (w 0x1b04441850b04a5 0x3fd4392831702df 0x20540f7832f0d92 0x5bc18a419d8bc6)) (q (w 0x7bc19786c9062e 0x51c3ae416f8bc6 0x13dc12590468433 0x1d7410c90ad05ea) (w 0xf5c1268513001a 0x7bc197800d0d92 0x1ae47a58459102a 0x9ec30288830d82))) (q (q (w 0xd428b819d02de 0x395210cc50f0bc6 0x864750822300a2 0x1b046f281ef001a) (w 0x5bc13d86051106 0xcbc2f18517033a 0x220c3608de5022a 0xcbc0ce827b0c0a)) (q (w 0x67628b816f0bc6 0xafc462891d1739 0x57449c85130eba 0x3ff4018802f16f2) (w 0x5e40b8830f1efa 0xa041eb824d0232 0xe2c40a81ef001a 0x5bc28581150206)))) (q (q (q (w 0x1b242f1832f0a2e 0xbc75083fe805f 0x178c0f7832f001a 0x3a344e583bd00ba) (w 0x145c0b7819d14d6 0xbe2f1832f03de 0x39d208acb150a0d 0x2cac233417183d6)) (q (w 0x402c7e641799816 0x5e41b8836103d6 0x1b643ae82b7150a 0x3de20bcc5e3001a) (w 0xbc58f419d8e82 0x86614c88fc805f 0x94e14b89191b29 0x271212ccd5509b5))) (q (q (w 0xb8213dc6e30ace 0x25635686a5012a 0x3bb203ec07d05c1 0xeac5af83510b7e) (w 0xc945c287411c6e 0xeec5e542c1859e 0xc3e1d38bca8617 0x119a1a8c6891285)) (q (w 0x21fc4ae43d781c6 0x2fbc4f9814712d2 0xd458f83250662 0x366a1fec02f121a) (w 0x42aa1ffc7711446 0x22646cd83cb1df6 0x29945aa8a230ff2 0x145c1fe44178fba))))) (q (q (q (q (w 0x10be3b88d9a87fb 0xff2218cb8d1b35 0xc3c3df43fd8a1e 0x2572219c2cf1136) (w 0x21fc4b44441806a 0x48c22089590076 0x110616d850f17de 0x2bfa221c51b1185)) (q (w 0x110422144638752 0x110601788430a2e 0x2f841c58ba115e5 0x3dc4233856d0dc2) (w 0x32ac7538d4701ee 0x145c00d82cf0866 0x252c58289688867 0x10cc49c895d12c2))) (q (q (w 0x210c28b801b001a 0x11fe0fb84628867 0x10ce4f984331a19 0x236c26cc5491409) (w 0x342c4ae89390c1a 0xb04167830b0a2e 0x33142328843001a 0x11044f98433001a)) (q (w 0x2c7c017803507fa 0x26fc571402f97de 0x3eca160c60d135a 0x300a017c513005e) (w 0x3c0c58f430b9cc6 0x51e0a3896887fb 0x51a219c3bd16f5 0xcc42ed833b0a1e)))) (q (q (q (w 0x145c58f802f1aa6 0xbc2ed8432828f 0x432a198cb1f1c92 0x1dba219c83d113e) (w 0x1f3452580ef0842 0x26fc77482e70bfa 0x271c2a0843314ca 0x36645888cf71d0e)) (q (w 0x27cc0d6856d0dc2 0x114c185442187ee 0x3ba4772864d0d5a 0x271c2ff843314ca) (w 0x6b4210841b19ee 0x1b8458885411d0e 0x664185c56d13e6 0x19b401a85b313ee))) (q (q (w 0xcac0a389c913fe 0x392458f833b1aa6 0x210a0a3c02f0bb6 0xcc4591814707fa) (w 0xb3c4818d0a828f 0x51c3aa89f48663 0x1d1c4b443fd805e 0x2cda210c02f028e)) (q (w 0xbc645816f0fee 0x1dac1fe8b1f1c92 0x5bc185890c82df 0x16cc16d895d0886) (w 0xbc724866d006a 0xd6210876b07fa 0x2c7c192819f0661 0x236c01785db0d92)))))) (q (q (q (q (q (w 0x39242b684fd1c42 0x27cc21086e10ed6 0x26a201ac517006a 0x38220b7c3c5146a) (w 0xd4591419f9132 0xbe01781470e7a 0xd636485db14e1 0x11520a3c2d306b1)) (q (w 0xcd4676430b8ace 0x7ac14f821c8663 0x26b44df8b5c86b3 0x3f419843fd8c1a) (w 0x37da210c9f30663 0x10ce07e8fd3175a 0x2bd42098dc51bdd 0x3eba220c5930b56))) (q (q (w 0x7ac0b88fdb0542 0x3f40db8fd30a2a 0x178c00686c90866 0x1f741704171866e) (w 0x366c7324433858a 0x265c1e582410f9e 0x1e6c51187f705be 0x1fa44dc8a65137e)) (q (w 0x110e07780e90fc6 0x1f3c37f8dfd0e01 0x26fc4db89971a22 0x1e543c982410ad6) (w 0x4bc70782eb1366 0xc1c7428047009e 0x3b7c1c8838d0886 0x3a4162810d1b9a)))) (q (q (q (w 0x16cc100846501de 0xbc09182db0076 0xbc08687e513ee 0x366c73c829c808f) (w 0x1db43e78cd30fa2 0xe443ce88471b9a 0x1e6c3ff83c5071a 0x11060df84408887)) (q (w 0x18044c88855130a 0x80401785170886 0x1e544df83370bc6 0xbc086812b0876) (w 0x1f3c1c881da8887 0x110a0edcdcd1b36 0x178c7e783371aa2 0x145c0b888e48887))) (q (q (w 0xa4412188b71522 0x1ffc2218d170876 0x4ac3ca879b0f4e 0x3544017810d09fa) (w 0x1ffc63f4171866e 0x90e3ca879b137e 0x27cc19b8d5117dd 0x151424487708887)) (q (w 0x26fc51187031b36 0x296401089b9136e 0xbac3fb87f90ffe 0x110c14886150796) (w 0x8046e685b30452 0x76a114c02f021a 0x29643f08a23071a 0x3802221cdcd0ffe))))) (q (q (q (q (w 0x304474a4453871a 0x3b3c4f88dcd14da 0x211c3f5879d025e 0x114c0ed883b136e) (w 0x3ffc7a94455821a 0x27c476784550722 0x1fac3ce89b7025e 0x37340ed88471076)) (q (w 0x258222ac10d08a6 0x8a422a84898a2e 0x2fbc2d9802f0402 0x27cc19b8d5102e2) (w 0x11c4f98fcf08ca 0x67459185e313ee 0xa6451340479646 0x8a630989c082e3))) (q (q (w 0x11562a086e315b1 0x3bf2275c51b13f5 0x117409944f5965a 0x373c15f41338e4e) (w 0x35da285c6c90e96 0xcd45184515929e 0x109c5ed453b8e96 0x16fe12790648aef)) (q (w 0x2b022e6ce1113e5 0x274c33945d38e6a 0x2a41df81828bfb 0x30145b08be88c03) (w 0x3ce079813d0c02 0x1fdc2a289b71771 0x1dc45d78a0509c6 0x37340ed8d9b0c2a)))) (q (q (q (w 0x1ac0868d8108a6 0x10b414a8ff700ce 0x3e007846883b7 0x1012234c39308ed) (w 0x346c46d44059c2e 0x36bc4b444779682 0x5451d46019272 0x11a608684688c0b)) (q (w 0x1aba302c0190c09 0x7e230ac599109e 0x119a0fcc5c91552 0x3e8c07f80f703e2) (w 0x1efc5cd800d0226 0x29721acc00d06b2 0x8dc14f86c116ee 0x29440898da908ce))) (q (q (w 0x6f4006836d01fa 0xd42f1819d06b2 0x7e201ac6c9066a 0x92c36082d11fc6) (w 0xdb419883e91b52 0xcd401782ff0d92 0x39e445b4113801a 0x169c36c8214833b)) (q (w 0x3f44f941f993e6 0x3e00a800e8663 0xd662b385431af9 0x178c4f983370881) (w 0x25a46d789588883 0x13ac01785170a1e 0x35446348b231c92 0x18ce4f986c9066e))))))) (q (q (w 0x1d5a326c7bb0035 0xe2c2b286639c26 0x18045918b7b199e 0x145c28789590c9a) (w 0x176c2758e49005e 0xc044fb8bef0c66 0x25840ed890c8bb7 0x16cc71b851713ee)) (w 0x43472485db13e6 0x76e591802f09d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,163),(7,981900731069595794),(9,224305472905220),(10,119860593524871),(12,119860593524883),(13,1139536063473451095),(23,16711999542),(26,9187518986336299458717),(27,8117414157133615939717),(29,76473081297118850762317849),(34,103374078441400680801665031),(35,75264155427950332706742297),(37,98967322140813),(38,1022627332297918447693611843624),(45,1148524020133961863),(58,5172608729973948614067075218030724),(62,14020912673431214268436),(66,623994324093810188260768194756),(67,8376949633909195151582347344945156),(71,8707854109071897665669),(74,563009332619681812),(75,1148555358832615535),(76,72845898136035275568423069),(78,66799497952345728448790661),(81,1216014784571498502),(90,4989982851225372839189438702731408),(97,1148553160883421371),(106,38388006967746290789048373),(107,126033542186047456325828627),(110,127008962437301),(112,59244043621148172366184581),(113,12282208403),(120,19949194611137382822494212),(121,631416522096983577911708770449),(135,3456759802611396243640586916833859183545827332),(136,3800421137435417001991),(137,41376927459820189562889435286498156692),(138,3579091739247999762454),(139,8449626711986783191181),(141,118209782145156),(143,100615448477828),(146,1843400),(153,23295459122616046743833533921442569923996003917956),(161,32071438929596323254228307310650990729),(163,103366241058963),(172,9298154414233064145051),(180,614061784984505345747435421721),(182,8228238752157111845004),(183,572025878461554750),(184,4169401061504629350417),(188,192333435595275013806577593802254379706140352398467217),(189,8228238735114278961292),(190,67405289009711401925705864),(191,932349587209011350),(199,9408979020804250681396),(200,5030646706240392600735480630411414),(202,14906410433264178700329),(204,16711975012),(205,3763487110844574400551),(206,8855337954478413062225),(207,1069676912657280242655338962998),(208,9150409315510222209156),(209,1148557009375502524),(218,10773348923201055662084),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(233,13208377720165357707305),(237,616564265784809461460729782324),(238,11437445232199360462895),(240,10846928735012546469894),(241,1468229558850871302),(242,122106193763037305243164721),(252,139104932306996),(253,1035923583082487942),(254,1035927981128999046),(255,1035927981531652233),(265,1927609366165757972),(266,140754468380829),(267,6936791021115222950025),(268,4169459615996366561297),(276,4612194978517769388109),(277,18611342099260499994968268333807779889),(278,38085074311363111413989420),(281,77077913376038257987870882),(282,1771072098453726347272),(284,33249260523574189116170278),(285,76473450290564718604460194),(286,102266259734690),(289,1265580220942393389),(291,1387168612171005997),(292,1207024624592855044),(294,105016045478050),(296,1085494519158874285),(297,34156139261143708042731537),(299,62871669760841434258440337),(300,8052963448264860111174443603304473),(301,130302598029444),(304,1657386790648406055),(308,14093884491595489370191),(309,10478164999671319339020),(310,1720444885033271343),(312,7564070381717485133959),(317,4612172460519632625751),(344,549703714644382321117173522574),(345,77380144830927622167339181),(351,1139537711398584407),(352,1878069771674361892),(356,15385134050510213914643),(364,837769598330101906),(373,292760365736050696),(374,5071211536631588105248280392671397),(384,16711688304),(385,423386197285609491),(386,15237402456538739040278),(389,1540284404982276118),(390,1148554809681158351),(391,8523265057949247488175),(392,8523265057949247488166),(394,855785096552431766),(398,2892073),(400,106115288719412),(404,7708107968795103873711117114556481),(406,4612122919274463797284),(408,10537312308),(413,1153058409375260853),(421,7748667836847487804650263450927150),(422,155039394127890),(423,58337201673477412225163406),(424,16107044928),(425,1010196854899879905402200621122),(426,1130507421997170850),(427,70126147164347283568476294),(428,436899197472710678),(429,32644797613767974040444964),(431,38388006895661207014055961),(432,869298643609600157),(433,77380587377133459648823441),(435,1720444882952609847),(436,1139514621251829917),(439,631425893449098647704700362900),(441,76473450466229845700911272),(448,5111711971772587458231506138464396),(449,1135012671898681500),(450,9408974489714014150812),(451,1135011022027219100),(452,38387896287284599256899625),(463,11732696719070832541745),(464,9224241334949502181530),(466,1148524020670759074),(470,106115691282594),(471,55315034761450421757214855),(474,1148522920622260386),(475,5132036482521614609736889760186520),(483,4686036004053637881904),(487,626455997522892336470261244054),(488,42540448193915069576445252782882545849),(491,100615851131012),(496,5213094309532466498055125240782984),(505,21103766337811040899765554716277588012),(508,1540300898059345987),(509,1878056574447427625),(510,15385147569556373078084),(511,71282386854973059135045576566601990148),(512,950348591616016516),(513,277330607474187983474303238160),(514,574473998380409086857487769625),(515,178125984538628),(520,8560320698774204096645),(523,6267574086694326884336513531265089),(525,314474552969070140199497277476),(528,1121502421094473780),(530,7424248318089935559899494610419758),(534,4169256917175804018696),(535,58488567395543243858346433611403673604),(536,479164098140114835557433659434000065962004),(537,235299179765780),(538,1035945575865442438),(540,76171182117838041391014084),(541,292760365736050708),(544,76171514195261264894435380),(545,53337808911876694850844180705544863769),(553,35738087776278),(554,563003286044237904),(555,15053020595190753755202),(557,923326993851793540),(559,77077913371520365246292130),(560,932334193106534532),(561,869295895434543239),(562,16913473660),(563,9798992004),(564,38386973855493774786355225),(568,114860939934234693262360653),(571,594280135008100825567893135454),(575,1040437629144195207),(578,1144037465621446861),(579,1540300897656692758),(580,2039915),(581,983009019209995691254668738564),(583,66800826302577616448790670),(592,13209454080476299665487),(593,1540347084392816662),(594,8681151116851648422435048407965751),(596,7637744768020833730696),(611,106397868842561390946910224),(620,37783101313559910500605981),(621,983009019209995691254937231378),(622,1071984270166769830),(626,31133566345106709893292054),(629,2039832),(633,8707908163813708087502),(634,517249969381994382514134057650763080417326),(644,15385071001762416197637),(645,76473745614136122753089623),(650,5192928283218686667149282085453984),(654,1261055727171215367),(655,9445818464106941358256),(656,175926222856209),(663,631405037375556232685008658455),(664,124826092304153396034289690),(668,10330568524684251570193),(669,76473745596115676929892520),(670,139103120875677),(681,1139540462795194525),(682,76472675441733133644497041),(684,13577871106268465733673),(688,9335083938325132976273),(692,1585336894333083677),(695,14093884496543895789647),(699,1148544912465666193),(701,7379400259753355255902),(703,62870636581019528467644549),(706,1031445274436993171),(711,3800452665380647936007),(714,15436906723),(722,77078356174431381488050338),(723,139100570427549),(731,945889557857517472536567668761),(733,463918594066161671),(734,4462645154196358473610754666889352),(735,70126147164346734819516584),(736,4685936913318104653886),(737,1612349146651058246),(738,2555846072995808093765112258986025),(741,1148554810352246968),(742,84672462872628),(743,1148557009912176828),(744,8377207150223629689048501349703702),(745,77078356174465468966076578),(748,77682892880257378365997248),(749,136904700723252),(757,77380587593330983257538729),(766,2576145827663911225812140891185174),(769,623994324093810174514053849224),(770,14631420108),(771,38386973832963681350451225),(772,1148557007093506231),(778,36876222449883555029352498),(782,2271899778577775274351287710793772),(783,38387195238940657437827097),(784,307042076661112988414421516332),(790,72846562326909970040619181),(795,1080994217999302828),(796,1135039063399170220),(797,138554371768461),(803,5192923322692747408753945948192913),(805,314470321470415540720478142508),(807,13503584176538181550119),(808,106115154387079),(814,77380144848956864553672879),(817,3468379734763266039833),(819,633902378470275652120437309614),(821,628946386297930151885490462885),(825,12987016795678822875185),(830,4169459609949992255536),(836,16107708528),(859,1112493574183149725),(869,31133308234805965547053076),(874,7932969250889076744342),(885,32039854985043497856811012),(887,1040435979809603719),(892,8449478085502700003490),(898,53175367506875337320618076055888175129),(901,68457817928749320208497366255691898909),(907,990907380501389460),(908,4686022494354267422768),(909,1031425481885761669),(910,63477573991950504935607605853692813374),(911,15237506057473787895815),(912,1126035161940942995),(919,1153061708313116862),(920,238710573137821704),(924,1955571067137730707464),(927,9445602261634590720145),(930,140203907473601),(932,1139547610426122409),(934,40878649498135518818456321110381445270),(936,15385039462821129428998),(939,27649384510),(945,1751936540138848260),(946,3481897),(947,1769950938648330244),(948,1855551772463710237),(951,1823994134176776196),(952,1842008532686258180),(953,1044961019980849285),(954,986391683225854100),(955,84632998583164668930629640),(957,1445717610041311280),(958,14020088513050473963612),(961,3252489),(963,3350797),(964,3318031),(965,3481873),(966,3547409),(967,1769972931565568044),(968,6936898554770341732061924385153049),(971,3449113),(973,3514649),(974,3547417),(976,3318043),(977,3350811),(978,1139543209829220509),(979,3416349),(980,3514653),(981,3547421),(982,277330608654923736974124138512),(983,14647165178680061501444),(984,762601289780520574314646487046),(986,3252519),(988,10920936384940078211079),(990,7674638264415596716168),(993,3547433),(994,14499618272979467206722),(995,14794766178158820032578),(996,14093884496544566927454),(997,14942340130748496445506),(998,1819512527466643500),(999,1842030525603495980),(1003,38388006967750141026107440),(1004,136905304703072),(1007,3210012722242485690388),(1010,247727118241415188),(1013,3547447),(1018,940927525705320017646215143444),(1024,3547457),(1025,3252549),(1026,77380587539282838315892845),(1027,3252551),(1028,1441187619047596049),(1030,3318087),(1031,3318109),(1032,238718269719232532),(1033,1878068121400131634),(1035,14610298737421724516418),(1036,1544801748974714930),(1037,70126147164360480325681288),(1038,1008906931979452512),(1039,238718269987692566),(1042,13245334269153927553118),(1044,3449175),(1045,849282484289657082271209676894),(1046,3514711),(1048,391843407708004377),(1049,3468379728163712974868),(1050,12876304794493026664514),(1051,9445818459157327061168),(1052,1878056574514536489),(1055,2892057),(1058,6247244621162274576897000062631940),(1061,1121523316177813670),(1062,3449189),(1063,3481957),(1066,1711436586065731685),(1068,3449191),(1069,144295842390971137499199812168315419279364),(1072,626470506219228780348556198033),(1073,77380661434351573135696034),(1075,136354073264332),(1077,2150158270771006118245676664365097),(1080,34156213174254881468710950),(1081,3481969),(1082,238710573406298120),(1083,1661881595122647120),(1085,15237452008780970213426),(1086,14906410425567597305911),(1087,563012082606710825),(1088,8449347462419258081413),(1090,38388006895679900456771609),(1091,626473528865958842727098843298),(1092,1153061709319733421),(1093,77380587633869427754893516),(1095,1715930838569099332),(1096,9150404763524431847449),(1102,77078282130749906077515828),(1108,88514981232656),(1109,67102135271651103778979985),(1110,3468379728163981434902),(1111,2292174757820739162940198124306436),(1113,900799093062967305),(1117,1153060609606557853),(1118,76473745681695617339662520),(1119,1835104),(1120,950363987329343654),(1123,37783433377478384785596454),(1125,136905304703000),(1127,616566985904869154411413684248),(1128,3468379729264097042452),(1129,247727118509875222),(1130,229256563884124),(1131,1148557009174118593),(1132,77075810226508334890238102),(1135,4462608014786254092587878518456456),(1136,2398261396959851085841),(1141,5172640921854877449831331848855574),(1142,1139516820946182196),(1143,76171440408285519812329668),(1144,77075773310498890396647488),(1145,100616656429108),(1146,70124486763723117422510215),(1147,67798660490775583349783266487892983825),(1148,855785096552194183),(1149,9335174030110970650808),(1150,4169459615996366561328),(1151,196266382622740),(1152,8523224525002509697087),(1155,67798660490777699302040510613112242205),(1156,391842307055493139),(1157,9445881516149313994914),(1159,9445602263833815302289),(1162,58488323989294119294436829104760209412),(1163,1022608598670481767612419940439),(1165,74356280566225577106915463),(1167,225),(1168,9445602261634255175837),(1169,307041169708493862060008423452),(1170,8781650092566125265071),(1172,119697677108564913964982318),(1173,1121524412534521910),(1175,3800421130838347161625),(1176,226505905651804),(1182,136902083346496),(1184,15385147574504980783196),(1187,1157562001888608320),(1188,6641530511650326749316),(1190,34156139337704901708029969),(1194,136349240836228),(1195,5111761502976050173715964948095124),(1201,9445633791779986120720),(1206,74960337620641672521244806),(1207,563017030878896190),(1208,5192905983371837441557511305314479),(1209,563017030878896176),(1211,846777897163571333),(1213,8296391996328619533850687310020612),(1215,896315842521899142),(1216,3925084980185476490402000250748499459504652292),(1217,17114554525),(1226,77075810226505036154028182),(1232,2271904730338006202848682145497134),(1233,12618036870511105556559),(1234,9076653868811761819798),(1235,1148555359906676919),(1236,1720444885033271358),(1237,1062975419631083684),(1238,3416421),(1239,34156213174253781957345348),(1240,3468379737509561810964),(1241,3468379737509561810952),(1242,1121500773102297238),(1243,3383639),(1244,3383607),(1245,2287643984011888607240),(1246,2287643992258225815572),(1247,3416445),(1248,563009333559525456),(1249,37783433354953239219109968),(1250,4612235516962065334364),(1251,4612235513113774637133),(1252,2039894),(1253,1071984270166614182),(1254,945894393560868001294238335014),(1255,2810137),(1256,423386195406520339),(1258,77077913330981370321977396),(1259,38386973832963681820270614),(1260,1396149973036736534),(1261,1153061709319864540),(1262,3383679),(1263,3137917),(1264,3121521),(1265,38388006967746293205270608),(1266,1387137825643929625),(1267,1387154318519672857),(1268,981885336094474395),(1269,1148557009912430812),(1270,77380661164111953510400169),(1271,1612349146651205702),(1272,153933305790469),(1273,1474612),(1274,16711680064),(1275,1572928),(1276,153),(1277,16711352344),(1278,1040432681274671254),(1279,24),(1280,2892061),(1281,15238595941778422685775),(1282,4612194984565083217961),(1283,1148557009375428796),(1284,1148557007965921461),(1285,3579091739247999860758),(1286,4686022494356415168604),(1287,38387896287281850679541840),(1288,3121461),(1289,141295700901952),(1290,1585329197751574557),(1291,1441221704109383721),(1292,1148519072331514006),(1293,77380661380303427321823394),(1294,1148519072331612310),(1295,8707894651363880632489),(1296,3579091739247999860806),(1297,3514721),(1298,508960090381361169),(1301,106115154288692),(1302,1878030185027371028),(1303,115465033918161135642271766),(1305,13209454080476500992079),(1307,34156213174254881670037540),(1308,77077913200372033191690400),(1310,1112492474403037332),(1312,1860020734655873062),(1313,572019282264440880),(1314,5132046379694072084993725678362760),(1315,1153060608666992819),(1316,226505905651792),(1317,262470492037476332793191841836),(1318,77078356138427326098120900),(1319,631424986791600399434116333730),(1321,103366442524819),(1322,633883637574137173534135525521),(1323,9445872513898734166197),(1324,1445703312832929799),(1325,990907380232790149),(1327,1153060608666992797),(1328,1085469776657268881),(1329,77380587498732848208527522),(1330,3416373),(1331,7674714826158011170956),(1332,168797668150216573936684183444274720972806),(1334,20771337609743961784390301034488209425),(1335,1135012671898640540),(1337,120959433859220),(1338,626472622134718654160500687036),(1339,9445854497302006636713),(1340,115465624213973144219402310),(1341,3383655),(1342,1720444883154198590),(1343,950360688727212182),(1344,1955517017344461406220),(1345,72845898068465885713244308),(1347,292763116193054756),(1348,544751954376560335575319740556),(1349,38388006967746290789105712),(1350,208915598663771),(1351,15237582613719651172374),(1352,10478313637148706897932),(1353,72845197092194933510815880),(1354,1612356293946564678),(1355,20871389246),(1356,1860016886029533206),(1357,37783433305389451108917273),(1358,9445818439364708155549),(1359,169882936098908),(1360,29319919527919614859599897),(1361,1031439776878854237),(1362,572025879401316414),(1363,1261037034399662085),(1365,4612235510912603635741),(1366,900819986870902807),(1367,479170744320658579344101478790298560110621),(1368,2629929),(1369,628941247698974383220416757902),(1370,1044961022799585444),(1371,13134568224772871036973),(1374,13577312605488041173069),(1375,9076870068535266394247),(1376,77380661434359819607441570),(1377,58488547095799759462933123253595029532),(1378,2150190453584585897409895756611588),(1379,76171182117838041390874820),(1380,1585335794821341201),(1381,1139514621721690274),(1382,3449129),(1383,609124836751527081486377599138),(1384,6863013048720970498183),(1386,1062275868309898563590751469634),(1387,7261734054629727131314445433454662),(1389,563017030140919888),(1391,2576175538225075449395465035399212),(1392,169328482099236),(1394,828762948898160788),(1395,12618144956902162448454),(1396,93095737710014636380037156),(1397,9335097462319832735945),(1398,1376296),(1399,11437445230550093045801),(1400,13134545706772720951337),(1401,4686022487209388245054),(1403,63145470000283397004500115044417675293),(1404,28412966863738020437475350),(1405,1022594089789506730268404990039),(1406,77078356174462170967818414),(1408,1265581320789745743),(1409,208915733127260),(1410,309519165886913842518499532841),(1411,436900847075991614),(1412,314466089639593433929370247185),(1413,8377244302933689243461209767206937),(1414,292768064196722708),(1415,15385147566807594008612),(1416,563017030140936284),(1417,828762948495548566),(1419,1148555905367113890),(1420,1044961022799544429),(1421,348491019297543399918651723892460975571101),(1422,28412966809694825110355993),(1423,16711598134),(1424,7121298999747529801885),(1425,17047691390),(1426,14020097521898996146268),(1427,9224227824150620029085),(1428,1585329197751713809),(1429,990895282853224595),(1430,1711436586065731629),(1431,21476286529),(1432,963880279943684191),(1433,193528073035868),(1434,1787965337157812228),(1436,34154552665510234036535304),(1438,633901471333153050184327233708),(1439,9408839379524223475862),(1440,1080989268317282413),(1441,1261030437330010129),(1442,7748194942241286616875219410231340),(1443,3579091736498750930966),(1444,14906410433264648798273),(1445,5111783786803857670274693641601156),(1446,846777897297813668),(1447,62870636653085369849487502),(1448,70126147051758943091368069),(1449,9335174032859749425333),(1450,3547445),(1451,1121496924677243028),(1452,1783483730447679532),(1453,9408979013654069641373),(1455,9408708773487305965734),(1456,851279847053607069),(1457,563009333223759920),(1459,4169459615997507649616),(1460,4169450602750603296816),(1462,307041169708493860410606764060),(1464,89464680070542517336350758),(1465,9445872513900143747260),(1466,1337624621243465764),(1467,9076843046387410083975),(1468,828761849185280148),(1470,15237582613718174720022),(1471,900799097895395409),(1472,175929444278289),(1473,154487894016080),(1474,1148524020133961878),(1475,76473007604735746594119816),(1476,292768064330965014),(1477,626473226597592412882832957588),(1478,123622995624126564679229460),(1479,107604728577300715888910341),(1480,1878069770264682516),(1481,9408965512754617868478),(1482,1148553160883396798),(1483,1261038134985170951),(1484,2629913),(1487,9224227824150620070042),(1489,9445881522749001547966),(1490,1720444884026638387),(1491,1589839394112970772),(1492,1261030437598470149),(1493,188567922065416),(1494,1022418282630906004),(1495,175929444278313),(1496,77380661420849018577494191),(1497,869298643609600052),(1498,1031448572636569773),(1499,463926290647785513),(1501,8892235973166716035207),(1502,8560320695475333529748),(1504,9076874545743393079471),(1505,314470925933356879279032705049),(1506,9076626847213997645974),(1507,4685968442362645954608),(1508,1612349146651205670),(1510,7748766889280406320438368174661726),(1511,13577375657532561612848),(1512,1080943079768596521),(1513,77075810226509984157679766),(1514,66497856797758229383905413),(1515,1116971876787560489),(1516,633901773785977887723682726069),(1519,1261037035473543173),(1520,1121500773102297223),(1521,38387564200851427920691238),(1522,9445881522749001416894),(1523,1139516821281816738),(1525,633902378211998707192077582498),(1526,767600205018338591858888204310),(1527,16712073328),(1528,1130533264211607716),(1529,13208377720165559361615),(1530,77380661402821424854696098),(1531,139101174472756),(1532,869296994543485073),(1533,3456759802610970293228846808983953707041439748),(1534,123314603042287727034376258),(1535,13577312604388260651025),(1536,1012738318503066872746860396548),(1538,9408654724793481052317),(1539,8560320695473521459333),(1540,3023129),(1541,8117414157133615865989),(1542,1117003218305556617),(1543,8191286718314249896081),(1545,63475837468670134038831197),(1546,1441214007528112175),(1548,1080994217999442092),(1549,127008962584740),(1550,175926222889001),(1551,2031831),(1552,5679649156072255228988891484184601),(1553,9445881522749135503548),(1554,2031702),(1555,14942159953224739758086),(1556,13208440776058035019846),(1557,62871559003799854209179781),(1558,9408979023552426025150),(1559,9408924951217557602464),(1560,53199119357155448965939336),(1561,9076667383459068944534),(1562,1585329197751697485),(1563,13134644792563942072388),(1564,1711437685778686053),(1566,9335178530957926088861),(1567,208915598639163),(1568,74961075566961964667256977),(1569,16644644950),(1570,14094753694022032171055),(1571,1720444882952527919),(1573,614076294861681134167680811156),(1574,9408979012556504359093),(1575,342311506240749574),(1576,869298094457921684),(1577,1153061709319749815),(1579,1148550409084174481),(1580,14021128846212858519629),(1581,1139516820879220884),(1582,178126320082948),(1583,1603340847884836932),(1584,9445881522748330090677),(1585,1010265461698437987236542169117),(1586,14093884491596093415511),(1589,6490650879657268016648745269076023),(1590,519972560299795235629690440237428496515116),(1591,9408924972110560370878),(1592,479170744036687511012086748975743252226077),(1593,10330568524685056909337),(1594,15089733919008555704326),(1595,1878069771338817604),(1596,19949194611138482535448580),(1598,7637857366808617689224),(1600,5172638446277990141194655717916862),(1601,10920927381589449711621),(1602,1265537886321950728),(1603,1764733055693061634021262897496068),(1604,14094897809208564785231),(1606,1720444884026400827),(1607,631425893670518123384370798754),(1609,1148557009375109293),(1610,9445602263833748349104),(1611,572024229194113086),(1612,1031427681043259561),(1613,16175145191),(1614,13577366650332836921392),(1615,9408947493957323702462),(1616,1771072099553237975057),(1617,77078356138423477672886429),(1618,238045945315336),(1619,77078097884006443927306402),(1620,17614360255194815450199061698120425476),(1622,139104865722574),(1623,4612194980717195395140),(1624,4612235513113841639501),(1625,9445818439365111021713),(1626,11363649242107862130708),(1627,1117003217700716560),(1628,74962477469973070807744566),(1629,7674638251220450508936),(1630,8449545644995675234440),(1631,1117025213370474697),(1633,1638486),(1635,1031448572972048548),(1637,572025878663102551),(1640,8375677594009993519254),(1641,479170744280076426255796122605867265089580),(1642,436900847075991600),(1644,114859316620751259287593005),(1645,1771072099553237975048),(1646,77078245480477032680317118),(1647,1585335794821480477),(1648,1085473625552068770),(1649,11364216787479929724964),(1650,34155733495824480477560849),(1651,3579091732646768836616),(1652,49872359509706200636923921),(1653,9408965501757622247605),(1655,292768064330940438),(1656,37782510824075525693349910),(1657,1711505855499567196),(1658,563012082002829357),(1659,4612235513111626752041),(1660,609136625549358428175966994566),(1661,31132238211059700178690070),(1662,633902378359595187678180262094),(1663,7748727257969004527485739950465046),(1664,1720444885033402462),(1665,66498484090639526938181777),(1666,140204713058509),(1667,7674638264415596716172),(1668,9445881521099734130863),(1669,6789217068525882196125),(1670,86),(1671,13209309965288424874031),(1672,1540298698364862486),(1673,7674638256168252850309),(1674,77077913394053208803508400),(1675,175926222888977),(1676,77078097884011393944461510),(1677,4612235516962065334301),(1678,77077913330979720920457388),(1679,628941247698974383220416692359),(1680,1035950524204638342),(1681,1085487370991116421),(1682,9445872513900143747292),(1683,12618036868861837647879),(1684,343044507402265591544174252189366915236005),(1685,5172623587974540044272982874652829),(1686,1540298698834763798),(1687,1603411766250586180),(1688,14499438108649850052614),(1689,4848070368971887026478075889385639),(1690,626467786025566774630070681732),(1691,13577312604388260847633),(1692,4169450602750603173905),(1693,14093884491596093440062),(1694,202866405638224),(1695,40878608940755437874414784485063458950),(1696,3732411555168788437774706762621020),(1697,4538335942979625869334),(1698,4612122919274464075798),(1700,62870636653085369849487496),(1701,120960977502356),(1702,8892375604550803300525),(1703,38386973832971925674164232),(1704,1148554810352263352),(1706,1540282755445891091),(1707,9445854497302611009720),(1708,9150490364358582894632),(1711,1878069770264682532),(1712,609138741132487128346504085672),(1713,140204712665245),(1714,1121527164602982497),(1715,1153058409308528824),(1716,1720444884026613847),(1717,33249260510085932839911446),(1718,10810269458237556883522),(1719,38387896287284599861264464),(1720,77380661294719091550208157),(1721,1148557009912316094),(1722,58337681405932864185581713),(1723,1148555360644874433),(1724,1035925232349929606),(1725,1603340847884836900),(1727,436899747497435158),(1728,563003285842878486),(1729,12617964804669589348377),(1731,626470506219255790949660500104),(1732,31243166039176475030297330561909417869935424774166),(1733,77076658727187332730142862),(1734,9335174025162362724533),(1735,9445881516150320775343),(1736,9076883578784056991945),(1737,9408884439714182586569),(1738,10920981420936351916049),(1739,32644797613767974040477737),(1741,1010265462141191375150966825026),(1742,1153061708514320574),(1743,1139548160517439645),(1744,1153061708849963198),(1745,633901772789642016570379354272),(1746,141304224686144),(1747,2924853),(1749,30528992813381748808515604),(1750,1950094376940412945),(1751,38388006895679900658098201),(1752,9335137996365948010660),(1753,4612140932571649646633),(1754,1261055728110739464),(1755,169328482099220),(1756,169334790578229),(1757,138554573168781),(1758,14093884498192760496175),(1760,7342268059930467835929),(1761,93696436884977388666396697),(1762,1135039063399170237),(1763,1860038328989663302),(1764,4685968444013859700798),(1765,72845344589573134576918664),(1766,67),(1768,77380661380308926490812592),(1769,62569032400989367489888392),(1770,70126147096801536703266948),(1771,169328750534676),(1772,29058670640),(1773,238051851247657),(1774,1148518522240155798),(1775,1148557009375502556),(1776,9335174032860353724600),(1777,32039854985043497856811029),(1779,63477573957288180182837350397078986774),(1781,178125984538633),(1782,1031424932129874068),(1783,8560320677882342318244),(1784,810733705035423879),(1785,77077913146324988097437841),(1786,1144046262788145329),(1788,9445881522749135790263),(1789,8523251547150365376678),(1791,9408924972660920205478),(1793,16711745632),(1794,1589839394112970788),(1795,15237433991081509568534),(1797,1121496924677243037),(1798,4686036005155297280092),(1799,3209981195944441618440),(1801,15237433991081979469849),(1802,572025878663118877),(1803,1022608598670229528097451335705),(1804,131957436235919),(1805,13023910245339240800273),(1806,9187564042126802657476),(1807,3579082725447514112020),(1808,563017030140936221),(1809,1540353673946349590),(1810,1261030437329993745),(1811,950360688592978068),(1812,1148557009375518910),(1814,9408961009155191931064),(1816,32644723813277031559536645),(1817,115457101809203891151839319),(1818,14093884498193632993367),(1819,1148554809747972277),(1820,1585335794821365789),(1821,69218419633349396719222920),(1822,93394131737687874263891990),(1823,1031445275041407124),(1825,1040432131183337622),(1826,2029367048981818032136),(1827,131957302001805),(1828,2039904),(1829,138003474841748),(1830,1400648624526098452),(1831,4612194981816908029988),(1832,547227834528895546174341185669),(1833,121509860581509),(1835,626473226191728011716364353693),(1836,193528073035870),(1837,1148557009173881015),(1838,1540278906014343187),(1840,1387137824704405529),(1842,29233155003409967067571156671857217047057819385860),(1843,1724948480633724969),(1844,38387564200849228897583152),(1845,8855504620655411175605),(1846,66498668616648501276983430),(1847,1396163716931960851),(1848,140204377366732),(1849,77078245489497428155007166),(1851,1148555359436914863),(1853,1148557009912447198),(1854,9445881522749001294017),(1855,124809335308436),(1856,193520556818509),(1857,1010265461440143036158426333250),(1860,2150098842092411620113823582699524),(1861,1445725305884565583),(1863,1400689311288639550),(1864,77078171576397250046582941),(1865,8892402627796626940069),(1866,19948751844240868136501252),(1867,262460819745340580137078677510),(1868,14093884489946423287870),(1870,14906410421716555063337),(1871,14056914436754229215254),(1873,1135030266232430748),(1874,4612122911576070422557),(1876,864795044384989340),(1877,119687567288493311217205314),(1878,77078245444448234050519202),(1879,38387453493361539474448406),(1880,1022421581635739802),(1881,11437373172956055117849),(1882,11807303351597028188180),(1883,436899747497435206),(1884,32040297760945562395926534),(1886,309519165997544756919495245870),(1887,609136019684333933426464112808),(1888,77378373754332165681971345),(1889,4169459615995359789097),(1890,15237433991081509568537),(1891,103367843486942513972305945),(1892,10920981420936486133777),(1893,269899643983874462136911577092),(1894,10920765248154238066696),(1896,373829008393183239),(1900,279807395833728110513388732462),(1901,1031448572972048517),(1902,279808000370424893023302664236),(1903,3210026236889792946201),(1904,77077913330981370322059426),(1905,38387453493357689371549721),(1906,1387164214124494889),(1907,28317776302989068642130713966038496449290116964356),(1908,169328750534692),(1909,2150098845719447346883892655210500),(1911,100615448576132),(1912,3813571725788089097428966604677465285943738412),(1913,846844682422672907173628289049),(1914,10537312390),(1915,15089828501747556081668),(1916,119988322751631005075972102),(1917,208915598770235),(1919,18777495616067495222851165422361100332),(1920,14093884498193834369118),(1922,7674638256168252801037),(1923,14905541226988472623148),(1924,15237582624166085443646),(1925,8449545648294411444359),(1926,1031445274437066899),(1927,14021110831814080692301),(1928,2535605765745977991584529250631724),(1929,1612345298024652847),(1930,98538375230493961503506473),(1931,8296352310013454361379438493581316),(1933,38552277361872608571644550915801882760),(1934,1711436586065633325),(1935,477902285929783029324777259165),(1936,1148557008100139191),(1937,14462814842529937571886),(1938,945862663279975253389777682526),(1939,119687567144357779625852969),(1940,8560329705973458854023),(1941,1387164214124453908),(1943,103371275027230123304206358),(1944,1333091880732368901),(1945,9408924972109151125670),(1946,1657386792527716423),(1947,1387137825308483604),(1948,1040442027123286151),(1949,9408695262138332397718),(1950,7674638256168252833927),(1951,14610330271413866733609),(1952,9335137994714801275044),(1953,631424986976067851716553605270),(1954,596756318056275521535634677900),(1955,9445881521098123124919),(1956,77380587552798586611278025),(1959,98530332310453589293457414),(1960,13577312604387119996969),(1961,14905446628856175190060),(1965,1085493417432424617),(1966,633902378359595188227398795426),(1967,1153061708514443439),(1968,77078356138423477673042082),(1969,140200551743650),(1970,5172611206156221633643797888123037),(1973,9076626847213997441172),(1974,1603338098971279396),(1975,633902378285772162791825047709),(1976,2080894),(1977,1153061707239112815),(1979,1261021641035620359),(1980,1153058409308233897),(1982,105015642783906),(1983,633902378359595182179548192902),(1984,15237474528977861886031),(1985,7305698876042572267655),(1986,77380587633858429484122274),(1990,869299743725289634),(1991,13577312601638340788271),(1994,391843407707971604),(1995,1012738318503120918144163717124),(1999,136351724003460),(2001,628947897750361596845895303334),(2002,76171182104311845520310405),(2003,5111761501465224958596606862622853),(2005,72544367756494956485935258),(2006,12655038453846748413990),(2008,428359293447726618612752400430),(2009,16711942240),(2011,7896026202252887867529),(2012,74357830281905344559308966),(2013,72846340749790159054110855),(2014,1261055728110739476),(2015,74961075454363176883257360),(2017,77380587539282836839481501),(2019,2150175607069896720337864199553028),(2020,3023169),(2021,77078356174462170833584300),(2026,31133418946813199999688726),(2027,4169428084752130891798),(2028,9408956502806651158732),(2029,1148555360443424943),(2031,9150409312211687325828),(2032,1085493418036633764),(2035,1139547610493157502),(2037,2150158273491163044391430960373764),(2038,5172633493308612027649046307143830),(2039,1062975419631083653),(2041,1112516666678870180),(2046,609126650177158998776142250116),(2049,1585329197751697425),(2055,262474421489161483201370275844),(2056,9076870067983295602854),(2057,9445872513895646904477),(2059,837766848812695697),(2061,1932095923027591238),(2063,1153061709319823535),(2064,596757225156310956348273868950),(2066,4169459609949992132625),(2067,125908712800453),(2068,6493961058811382956168),(2072,56825601668094157741260933),(2074,9408979014204631015586),(2075,9445881522749001294014),(2077,1085494517682479270),(2078,15237582624166085640230),(2080,851279296895164548),(2081,9150454360302924611638),(2082,950360688727212167),(2084,119860593524936),(2092,8892267488468502978696),(2093,614084758006532751171349880980),(2094,762603104460553606615871422470),(2095,77078356138405333248000157),(2096,4685896368825488023572),(2100,7342227527531808079880),(2101,1153061709319430239),(2103,1585320401457242129),(2105,16644644960),(2106,9445872513899338244253),(2107,140202699489480),(2108,11474446833129337110590),(2112,2150158270771006118239079124811820),(2113,77380587633869427754893521),(2114,71334740861516989099909265),(2117,418872699906048006),(2119,70125372315538792245166215),(2121,9150409305613543809165),(2122,1130507972356915350),(2124,38387564236863727164506116),(2128,693316547372101469488722157590),(2133,15089945617330784911409),(2135,1022421581367271574),(2137,124809201172684),(2142,15034032224),(2143,1116971875176751113),(2144,229251731456020),(2145,1878056573507805204),(2147,1955580071587468197908),(2150,1000293939048493144323872096276),(2152,14906410433264178700332),(2153,77380587588826833874542796),(2154,2031841),(2155,2031712),(2158,77380587408663604910022672),(2161,3579091732646768853012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25744b08dcd1609 0x1a947118bec8c03 0x26fc4dc89b710aa 0x257408687950f26) (w 0x18cc29c89628c67 0x1b6c48686011272 0x76c2f085d50dae 0x176c4f986c91646)) (q (w 0x76e01784eb1c92 0x243449c8ce512c5 0x27cc2f086d70db6 0x178627585db1c92) (w 0x236c0c580fd0225 0x337c28b89f31272 0xe2c2f08e171076 0x76c2b68daf110a))) (q (q (w 0xbc275810d1c92 0xd601a89f281fb 0x1d7401a851708ed 0x110438a856d0dc2) (w 0x3f42f18a77008e 0x16044f984eb0d92 0x39242ed86fb0cda 0x153c82440359392)) (q (w 0xc345658f850b9e 0x1bb428b801b203e 0x11c591800d13e6 0x1cd427589c91c92) (w 0x6e01a84651646 0x27dc3a485e10a15 0x119400d856d08d2 0x48c01789c9021a)))) (q (q (q (w 0x6e01a8e4909d6 0x1d243a58d670a75 0x6c29f89f3066a 0x44e77189f681fb) (w 0x2df4303883b0ce5 0x4342b6811313ee 0x13ac01780fd1392 0x218a07ec5db1c92)) (q (w 0x119407e8b230e6a 0x3401a801b0a7e 0x14cc302401b93e6 0x1bb439a85cf0e1e) (w 0xb6c01d89c8806b 0x3f627581230036 0x44e2a7855b0c09 0x2a6a0edc3011271))) (q (q (w 0x7c003879f069a 0x2a440a881050212 0x1e6c3d481310256 0x37344f285490fba) (w 0x6c076802f058a 0x20fc801430d89d6 0x36da234ce250883 0x1f3223bc6ff1422)) (q (w 0x3bec33b867f04ca 0x29944df887319b2 0x99630687e30fce 0x3de40c581791161) (w 0xb6c18688db1652 0x15b438a866d01fa 0x385c41d8daf1272 0xbc00d89c9008e))))) (q (q (q (q (w 0x13ac28b895b0bc6 0x256c02384050a7e 0x13ac01785e30a26 0x5e62cb89c90a2e) (w 0x6c0bc887f1219 0x110c5d741798a2e 0x3e8c2568132880b 0x8c416c822f1096)) (q (w 0xb6c07e80091696 0x175469f80110036 0x164c4e484fd0a2e 0x4ce01782ff0d92) (w 0x2d0c45881931861 0x15c18387e90f36 0x101449c8133039e 0x2ddc5a5823f0b7e))) (q (q (w 0x359446d8d3f0012 0x804289895b061a 0xb1416d82ff0d92 0x43427e80fd0036) (w 0x19b401784eb1392 0x25742ea859312c2 0x3bfa02bc1790a2e 0x20ec740858b165a)) (q (w 0x22141cc8397111a 0x11c3708e170ada 0x2434289895b1b02 0x25844ae85d500ae) (w 0x272408685171b9a 0x15e0bc802f09d6 0x25a2099c0ed0fbd 0x15e28b80fd00ae)))) (q (q (q (w 0x3f628b80fd12d1 0x145c49c80570601 0x13ac07e89c91b5e 0x91c37f40fd805e) (w 0x145c07e8e0282f3 0x11c70140fd9646 0xc044b28d51067a 0x272402b80fd0e2a)) (q (w 0x48c00d82db0a2e 0x6e01782ff09d6 0x30e2017c33713e5 0x370a023cf0113be) (w 0x32ba02bc39320f2 0xe4c5c440fd8b22 0x18440d88a368463 0xdb44f942478522))) (q (q (w 0xc3619a89f285b3 0x434a19ac54915b5 0x190c14d433788ba 0xbd214dc6770cfe) (w 0x2c9a1b5c1c306d6 0xdb61b682d10746 0x36aa1d1cfb7019d 0x153c19b44438366)) (q (w 0x15b40868eae866f 0x14ee60989f28a17 0x3d0a2dfc97713e5 0x1c5c29145cf8afa) (w 0x176e2be8c0e8bab 0x10ac37781f72021 0x2a3419441f78da6 0x178e6a089f28bc3)))))) (q (q (q (q (q (w 0x41c755801f1669 0x4c466f8a910216 0x1e5441e87a90256 0x15240768b910426) (w 0xb1c1318ef08c03 0x15041e283cb0d5a 0x26dc3ff82e11d6a 0x1e4c3cd8a651722)) (q (w 0x26d44f946338f2a 0x61c0ab81848c9b 0x18cc2a28b908cd3 0x12fc11446738f2a) (w 0xb4e16989f28453 0xb82319c6330261 0xf2c1318eb52102 0x15045884681878a))) (q (q (w 0x13044e046af8dc6 0x1cf46ce44c18c32 0x1b5e1de8da08d93 0x424082801f0edd) (w 0x21f4095813102aa 0x416400879d0f56 0xf1414483490459 0x200467a81050796)) (q (w 0x27ca082c7ab02a2 0x6dc4f9410986ee 0xbd617a89f2836f 0x27ca17cc2f913e5) (w 0xc944f942f785ee 0xbee17d89f2864b 0x40217ec2fd13e5 0x3e44f9410185b6)))) (q (q (q (w 0x3de07b89f281f3 0x27ca07fc0ff13e5 0xccc4f942f185e2 0x6f60de89f28667) (w 0x27ca10bc21713e5 0xb3c4f943238646 0xdde16d837e859f 0x27ca174c2e913e5)) (q (w 0xd944f942d185a2 0x6fe0df89f286cb 0x27ca0e1c1c313e5 0xb6c1a241c7838e) (w 0xd0616d8340868b 0xcfa19ec2db0679 0xb6c0e4433f85b6 0x73616d81cc8393))) (q (q (w 0x27ca1bfc2db0705 0xbcc4f942ef85de 0xdee1bd89f285e7 0x27ca1bcc37913e5) (w 0x3dac4f94383969a 0x1b6e5b089f28db3 0x27ca37bcb5713e5 0x2e144f9433b8676)) (q (w 0x1c965bc89f28e2f 0x27ca393cacb13e5 0x2f4c4f9474992da 0x1dae5e289f28eab) (w 0xe1a3b6cbad13e5 0x2f644f9438785b6 0x1eee61989f28ef3 0x27ca36ac6d513e5))))) (q (q (q (q (w 0x324c4f947bf98b6 0x1f7e64a89f28fa3 0x27ca3f0cc4b13e5 0x28244f947e798a2) (w 0x20fe68589f2902b 0x27ca421cc8f13e5 0x2f844f9473f8e7e 0x218e4b189f29097)) (q (w 0x27ca441ca3913e5 0xb6c6ea489b94ae 0x23166f689f2916f 0x27ca46ecae513e5) (w 0x37cc4f948e59c16 0x240e73689f291d3 0x27ca10ac21513e5 0x38dc4f9490d92fe))) (q (q (w 0x246675f89f29223 0x27ca48ec2db1d51 0x34744f9493b934a 0x253e7b089f29287) (w 0x27ca4b1ce3b13e5 0x32644f9496d980a 0x25fe51e89f292ef 0x27ca4c2cd8d13e5)) (q (w 0xb6c69a45a78b4e 0x265e7b789f29323 0xea208c41113e5 0xb6c1db403b85b6) (w 0x26965c389f2876f 0x27ca176c2ed13e5 0x1dcc4f949b596b6 0x16962d289f28ee7)))) (q (q (q (w 0x252215fc2db057d 0xb6c1c0494985b6 0x274e16d8d288703 0x27ca4efcceb13e5) (w 0xb6c82049e59cd6 0xebe1d789f29413 0x12a513ca5313e5 0x16c4f9404b85b6)) (q (w 0x28a662689f280b7 0x27ca06ec0dd13e5 0x3844f946f98df2 0xd5e1ab89f281c3) (w 0x27ca08bc2db022d 0xb6c6f84a319a9a 0x1c6e38d89f2946b 0x27ca16dc2db12ad))) (q (q (w 0x389c4f94957959e 0xf861f089f2946f 0x27ca51ccec113e5 0x51c4f94a3b9bde) (w 0x28f652d89f2828f 0x27ca11dc23b13e5 0xdbc4f94a3f98c2 0x3ce07989f286df)) (q (w 0x27ca528cb5313e5 0xdb44f9436b86d6 0xa941b0814286db 0x15743024143801a) (w 0x39fc2d749f38aa2 0x1ccc2ec872e94a7 0x75c49a45d98d9e 0x23f631e88fc94af))))))) (q (q (q (q (q (q (w 0x296e5d78b910ff1 0x116a52ecf9f1155 0x60443380a5027a 0x3e7c69585db030a) (w 0x29600686d1077a 0xd96168836505f5 0x16b212bc2571765 0x130c7df445b8eda)) (q (w 0xd3c45c45ad8972 0x62c48284c30b5a 0x16b61d8899e869f 0x8a20d8c1b11c9d) (w 0x12044334a6b8a8a 0x1e5c12c4a718a66 0x9663fb87fb136e 0x15b43e58817032a))) (q (q (w 0x274253bc5470a86 0x2d6428e8b35184e 0x285c5d4838f1e0e 0x3a2c58083c5183a) (w 0x31b253bc56d14ee 0x277442385691d02 0x30743c9879d1602 0x39c4e84a85942e)) (q (w 0x28cc714898a951b 0x14841e287ad0716 0x264c4cc8ddf130e 0x150c5d78a9b92a6) (w 0x161c2c58e810a7e 0x211c4cf8cdf133a 0x1e4c3ce8a8514f6 0x254c4c9825909b6)))) (q (q (q (w 0x39c44a74259951a 0x2d54416850113ce 0x205c42f885d092e 0x14fc2a18d051536) (w 0x161c2c58e81133a 0x24144a9899319be 0x125e12c8baf1332 0x2d62542c6a51c41)) (q (w 0xa0c3c2824904d6 0x96460e85211752 0x24ec4898cd5160e 0x1eac3ce88011326) (w 0x20f44df8703108e 0x20ec4db85030206 0x24d41de86d119be 0x2e42135ca851542))) (q (q (w 0x337c41e826b01da 0x1f444858cac84d7 0x1e7449a8c73129e 0x161c738884718a6) (w 0x9ac4ce8d050e6e 0x26fc03e4905920a 0x379c283407d94ca 0x24ee4ee89b71c0e)) (q (w 0x1cca122c245156d 0x205a1ecc72907b2 0x2a6e0778b351d02 0x102c31285e90b51) (w 0x17c40df85b08817 0x2e8c12686988c4b 0x2aa61428f8e8d33 0x13ca55bc5491721))))) (q (q (q (q (w 0x13ce2b190b30c46 0x3e345a889490e99 0x17a428c800d064e 0x1d3615c840d1eb6) (w 0x22dc20084c91e15 0x103400684e9001e 0x2e0c71244018bd2 0x25f445c8913119a)) (q (w 0x357c0728aa29573 0x153c2794aa385ce 0x56c71f44f38abe 0x13a4273800e9577) (w 0x118403b908e9597 0xae43a1883688c3 0x2b4e1f28316959f 0x2e4a56cc565194d))) (q (q (w 0xc7a56dcda10d06 0x2b76227805300a2 0x12dc06180b30479 0x246a571c6590afa) (w 0x70c2d8491b80ba 0x33fc0434ae58c4e 0x15b40868ec51d8e 0x1cca57ac9dd136e)) (q (w 0x13ca341cf5d0d06 0x1cdc6ef86970962 0x10343118d05149a 0x327a279c5110bd2) (w 0x2bfe2be8a4d8d66 0x2e7a200c4e70801 0x14dc7708a4f06fe 0xed437985510a66)))) (q (q (q (w 0x1d6c7c68ad286ff 0x1a5c35986c11af2 0x42ca34bc5a90d36 0x25b42ae85511fb6) (w 0x5142b146f38d72 0x2ecc4b6840b06ba 0x3d7c35886b3047a 0x14440068ca71286)) (q (w 0x1d0c20685e915ca 0xbc434383ea828b 0x348432c8a4c86bb 0x246e48d8adc9287) (w 0x246a4a1c9430869 0x2b940068ad39efa 0x2ad4360840d1fe6 0x3d8c4cf4add8bd2))) (q (q (w 0xeb44a24b059b5e 0x25f40068b15960a 0x10342f48ae50a22 0x143428b8975126a) (w 0x1dc4b14b2d93fe 0x267c56c8ec4966f 0x2b6629c8b090f26 0x32c067819304b5)) (q (w 0xaf4039844f00b2 0x244c0eb8ad91172 0x25f44ff800d166e 0x2b9428689750a22) (w 0x17a420685b11fe6 0x24d40048c1b1316 0x152446a40598a2e 0x4ac47387951613)))))) (q (q (q (q (q (w 0x182c22d80e50662 0x2b6c00a4b3b8b62 0x267c59d834308c2 0x2cb402c89f71b5e) (w 0x2456e8935021a 0x27fc28c800d0022 0x145c4ba851112fa 0x16c47f08ff30a1a)) (q (w 0x17a455a86b9081a 0x2b6c5718866802b 0x36bc582899f1286 0x255202cc6b912ea) (w 0x231646288f301ee 0x39fc0ac8f9f0b99 0x1bec4aa814701ee 0x267c56d856282b3))) (q (q (w 0xa0445c856d1882 0xf2c29085870716 0x225c4008a23078a 0x2c51e87031132) (w 0x24d4462891302b2 0x27fc00689f700b2 0x1bec572850d12ea 0x1ae47f08c1b1fe6)) (q (w 0x5429d85b10c16 0x1034288851712fa 0x1662f48ab50d7e 0xc843dd87731f3d) (w 0x18f428548f38df2 0x14cc5f5869f133e 0xa9c2b183cd07be 0x2ecc16c8e7f05f2)))) (q (q (q (w 0x1b044be814701ee 0x9f468988b8879b 0xf6c0eb869f15b2 0x244c5d983df07ba) (w 0x1dcc07f833305f6 0x23cc49a83cd12aa 0x3400a853b00b2 0x2b94288897d13fe)) (q (w 0x3f842068ff30df6 0x14344ba8c1b1316 0x2ad435f86c10a2e 0x394c04e40158bd2) (w 0x332c4cf4059947a 0x39fc5388729013b 0x1ae429d895501ee 0x14e4489427d8d7e))) (q (q (w 0x25144238b370f3a 0x267c2b68daf0b16 0x24d413e8b2d0e56 0x14344ba8ff3001a) (w 0x1a4434284b90d72 0x25f44ff88b90b62 0x112c02c85110a2e 0x1afc00a84d50992)) (q (w 0x10342f48ae5156a 0x1eec29089f684fb 0x26a41c5812f0206 0x20ec400879d13ba) (w 0x1b42b6858b108e 0xed439543cd93fe 0xebc1e6891287bb 0xebc4798158875f))))) (q (q (q (q (w 0x16413e83dd133e 0x1a5434286911172 0x12e426a84c90896 0x16c435c86bf002a) (w 0x25f40068ff3156a 0x143428b89750a22 0x5620685e915ca 0x14dc2e681031a89)) (q (w 0x14ec4aa80f71cfe 0x32fc00a81c7081a 0x15b426784c91596 0x14344ba851112fa) (w 0x7cc4ab40598a2e 0x27da0acc2cf1232 0x3df402c81591d9a 0x15b42c588470f86))) (q (q (w 0x10342f48ae5001a 0x14344ba80dd034a 0x1b4288897d0972 0x6fc48984d51172) (w 0x1acc4ff8517002a 0x3ab43458a1a80b3 0x1ae402c899f1ce2 0x10342f48ae5001a)) (q (w 0x2ae202cc517099e 0x39419888e70a92 0x235441e415992fa 0x38fc29f89c084fb) (w 0x1642d4860b02b2 0x135426784c91596 0x14444be85190972 0x6fc20685e90a2e)))) (q (q (q (w 0x9f466f4059802a 0x239c4ef899f0ada 0x56629f85510a6a 0x9f6370856d1389) (w 0x9f44cf8cf313bd 0xebe4ba883d137e 0x38c4b681a11e75 0x15b44cf8f7d1f3e)) (q (w 0x5642b183af0b0e 0x14444be853f09da 0x1bec286851712ea 0x16144aa4159859e) (w 0x1b443aa891b05e2 0x15b44cf8f7d1f3e 0x14344ba800d0b0e 0x71c20685e915ca))) (q (q (w 0x144428b897d059e 0x255427483ae8343 0x267c7be86d11236 0x56416781a104fa) (w 0x16420585a90c16 0x540e3850d12ea 0x3420685e915ca 0x686288851712fa)) (q (w 0x1ad42748ad312a9 0x152447383311c7e 0xb3c288897d0342 0x102c2d4860b02b2) (w 0x540e3851700b2 0x3420685e915ca 0x3584153869a82b3 0x37437c83211232)))))))) (q (q (q (q (q (q (q (w 0x35e434d41a1859e 0x572153cd61062e 0x31406f88e70182 0x113c0c889050106) (w 0x3ab44a18d790aca 0x103400686970d36 0x25f44ff85e90a32 0x1acc28689750a22)) (q (w 0x145c4aa89f70d72 0x64406f8eb08183 0x9cc6bc823d018b 0x7ec06240df8d66) (w 0x1d6c391865b149e 0xbbc06080df0d42 0x14ec4aa80f7054e 0x145c4be85191236))) (q (q (w 0x1bec2068ae50a22 0x1ae416780dd038e 0x1acc2d181a10d7e 0x540df805902b2) (w 0x347be800d0bd2 0x16620685e915ca 0x39ca060cb1513fd 0x196c20586b50d76)) (q (w 0xcc44b68e7f1c7e 0x30429f854911ce 0x3420685e915ca 0x16449a8daf133e) (w 0x14444be850d12ea 0x7f2062c51713fe 0x1a4c13f84b70852 0x219c4cb8d930166)))) (q (q (q (w 0x3042d4840b1ce2 0x344b6865b1306 0x17a45728015037e 0x24d46d7899f081a) (w 0x27fc286897500b2 0x37e28b851112fa 0x37c35986f31cfd 0x17a4572800d0662)) (q (w 0x24d46d7899f081a 0x25f4286897500b2 0x37e28b89ff0a22 0x26fc4238f0f1495) (w 0x1e543ce82430722 0x113a0acc12f1376 0x75c0ac80631b82 0x264c4a985931316))) (q (q (w 0x5660868d8108a6 0x27c46108e5d0edd 0x1e744db8e9d172e 0x1c0c44c888d1002) (w 0x15ac0ac85a90c16 0x31406f88e704d6 0x264c4a98daf133e 0x6fc48989ff021a)) (q (w 0x17a402c8935002a 0x25f42868975081a 0xd72062c5170a22 0x1cbc2d48e3f1766) (w 0x1d0c35986b51ebe 0x15b44cf8145194e 0x5406086fb0aca 0x17a45728059126a))))) (q (q (q (q (w 0x25f42868975081a 0x30600685170a22 0x107406fc79d2141 0x5162c38115108e) (w 0x25d408685e90a92 0x20bc21480de82b3 0x102c2818955001e 0x39fc6a584df09d2)) (q (w 0x4340a2853f1c7e 0x71c0ac88e70662 0x17a406289450182 0x5402c8935081a) (w 0x14444be850d12ea 0x2cca060c51713fe 0x22e45a1879d108e 0x6fc48980c109aa))) (q (q (w 0x16449a810d002a 0x145c4be850d12ea 0x239a00ac9ff0a22 0x152471f80598662) (w 0x132456580150a7e 0x145c4be80c1099e 0xbcc38840158a22 0x197439340c19c7e)) (q (w 0xe3c1e240c58e0e 0x307412c8a1716b2 0x20040628b731b4a 0x267c2b68587108e) (w 0x157c26488e709e6 0x244c060853f195a 0x16a431286b90d7e 0x544ce86231e82)))) (q (q (q (w 0x27fc2f4840d001a 0x25d4288897d1326 0x398200ac50d0a2e 0x15b42c3884716aa) (w 0x132447384f3133e 0x3d04656855f034a 0x14444be89ff081a 0x54286851712ea)) (q (w 0x2b8449a40c18a7e 0xe2c2b28682818b 0x200451183c50b0e 0x332c44c8897133e) (w 0x3f6206fc60b0e06 0x1d0c653872b0a66 0x9f44cf4145874a 0x189c06f8945028a))) (q (q (w 0x2ad42d886b90c16 0x10340068ff31fc2 0x25d4288897d0bd2 0x3044ce853f0a1a) (w 0x14fc04e41458a2e 0xe2c0998934813b 0x15443968f4711ce 0x1acc35c8cbf14e2)) (q (w 0x92c2d486a11ba2 0x2743a1840d0c4e 0x54060899d028a 0x14444be850d12ea) (w 0x4ce2f4851713fe 0x15441bf889111cd 0xaf485f873082b3 0x3b456788371226)))))) (q (q (q (q (q (w 0x5763a188e70ac6 0x5742ae874510cd 0x3404e813302b2 0x25d4288897d13fe) (w 0x3044ce80150a1a 0x2760a281a50a2e 0x2b240718c411171 0x2b84473822b126a)) (q (w 0x22645aa8e611dd2 0x163414084b90652 0x20f42b585670796 0x27dc6af832d0ff2) (w 0x26740a281a5013a 0x27fc336853f0182 0x14444be899312a6 0x54286851712ea))) (q (q (w 0x3ba4564822a813b 0x22646208b551172 0xf2c2c6832901c6 0x1fe441e856b0ace) (w 0x264c4a98d5f065a 0xf141cf83ca8183 0x137c0778f968267 0x1e5c55182e71842)) (q (w 0x1fe43fd89b714ca 0x254c2f4840d0fee 0x145c4ff850d12ea 0x28447744145802a) (w 0x345c099861d1df6 0x38c62088b9028a 0x15b43e284570fda 0x264c4a985970ad6)))) (q (q (q (w 0x3042a2854105fe 0x14344ba801513ee 0x144428b897d0cda 0x3bec25e861c8267) (w 0x2d5451188990b16 0x5161138ee90fba 0x162c0acc22b0795 0x1f745328a230ff2)) (q (w 0x140c0328baa82bb 0x1ab40778ef70ee2 0x115c0ae82df05ce 0x3bc732415d9212) (w 0x2d542908d1705ce 0x162c42388010f3a 0x24240a2815d097a 0x39fc2058aca828b))) (q (q (w 0x57604e840d1c7e 0x31020d0c0f51881 0x22e40d08e3f09d2 0x15042a28133028a) (w 0x254c33685970182 0x27428689751326 0x144428b897d13fe 0x3aaa060c9f7002a)) (q (w 0x288c59a858b1592 0x1cc43ee806500d2 0x22e40ae80e505ce 0x254c25c84d50992) (w 0x25f44ff89091326 0x143428b89750a22 0x26dc2514133802a 0x18c3ea8e3f089e))))) (q (q (q (q (w 0x1f947078ae101ca 0x17a42068935021a 0x27fc04e850d12ea 0x51609980150a2e) (w 0x1a9c35f8b190dfd 0x29944df82df1546 0x68600a85e9081a 0xd7c7308b55033d)) (q (w 0xa0406088e70a92 0xbfc0d087f90796 0x544c98133028a 0x145c4be89ff13ee) (w 0xe2c66840c18a22 0x24d45048f9f078a 0x187c388803d0ff2 0x267c35c8e7f14ca))) (q (q (w 0x377c2d48ce31316 0x3044ce86230076 0x17a428c840d13ee 0x25d4288897d13fe) (w 0x27400a850d0a2e 0x1d3c2f54133834a 0x26544cf414586e6 0x56c473894906be)) (q (w 0x3e3419383eb07e2 0x43416290c682b7 0x38fc072815b126a 0x146400688370802) (w 0x25d4288897d13fe 0x5144ce81a50a1a 0x5428b85e9013a 0xae40e0840d1eb6)))) (q (q (q (w 0x356447a415b8266 0x67e193820112aa 0x68615c8fbb1e3d 0x58c758840b0135) (w 0x347c227409b827e 0x8f4057827f0d16 0x68410783df0136 0x22141c5818b1776)) (q (w 0x25546ac819f126a 0x15b471088e71e1a 0x56c3a1899f0dc2 0x8047ad81c10572) (w 0x14444be89ff001a 0x5144ce850d12ea 0x10342f4809d0266 0x5040b1409b8a2e))) (q (q (w 0x50648d8cbf0316 0x5041d583d507a1 0x393457741418682 0xe2c1d48935058a) (w 0x25540a08b2082b7 0x92c504804b1e1a 0x189c2d486c10d66 0x724128898b02b6)) (q (w 0x244c45b8e3f01ca 0x17a404e85190136 0x540d28133081a 0x3e5465c41418a2e) (w 0x50451a894903f6 0x16a435986c102b6 0x94431380e51316 0x22dc0e48e3f045e))))))) (q (q (q (q (q (q (w 0x694286897513fe 0x10342f4809d0266 0x26c48980150a32 0x242424541418a2e) (w 0x151441788170f3a 0x267c6658ae70a82 0x113c20e8d21194e 0x137c24a84c91b22)) (q (w 0x38fc73f815d0d6a 0x7401e81c50066 0x26c48981410012 0x6940998145133a) (w 0x27fc2f4840d001a 0x14444be899312a6 0x54286851712ea 0xd041f5403d813a))) (q (q (w 0x196c343891b06c2 0x26e3a1872b0d0a 0x12e426a90bf19cd 0x4ce36589351236) (w 0x1cac478865b1a65 0x267c49a8743074a 0x239c2a48ccb1f2a 0xf0407280f501b2)) (q (w 0x267c3a18f7e81b3 0x15240188ccb089e 0x25d44738a350202 0x26e1d2809a8283) (w 0x15b409986cb2085 0x3ec4aa809b133e 0x262c4ba80d90282 0x1caa04dc91301ca)))) (q (q (q (w 0x1b46a7899f074a 0x135434886851172 0x27fc006809b0972 0x14344ba851112fa) (w 0x3d044ce8c1b1fe6 0x16c431386c10d72 0xf455a8e7f01ca 0x146404e840d0bd2)) (q (w 0x26e28b8913002a 0x209c4d18b8d08ad 0x2542a085450ce6 0x26c4fb80df00fa) (w 0x254c4ff800d1226 0x25d4288897d1326 0x262c7f980150a1a 0x145c7a0899d1836))) (q (q (w 0x16c4313860b0d72 0xf455a8e7f01ca 0x26e04e840d0bd2 0x115c06cc0231ded) (w 0x209c4d186330256 0x2542a085450ce6 0x27dc06080df00fa 0x264c4a989ff001a)) (q (w 0x14344ba851112fa 0x306c4c58ff3002a 0x1ae428b8f41133a 0x3942d886270c16) (w 0x17a401e8ab51cfe 0x3f7a04ac09d081a 0x1d3418b8b511e1a 0x145c0068f8d064e))))) (q (q (q (q (w 0x39fc3608ff3002a 0x16c4313809d156a 0xae42f4840d007a 0x3e5449a409b8136) (w 0x544ff80950136 0x39428b850d12ea 0x17a401e8ab51cfe 0x28ba00ac09d081a)) (q (w 0x267a01ec9b713ba 0x24d45a78bc31b16 0x262c071813d0156 0x25d44be8ac70b26) (w 0x15742af844d0896 0x50c286855713e6 0x32dc23380f51e1a 0x3405b807b00e6))) (q (q (w 0x233400a8999081a 0x39c433440958a32 0x130c6a7899f0762 0x1434288897512fa) (w 0x3ec4aa80b100a2 0x544cc80e501ea 0x22e40318519119a 0x372204dc459012a)) (q (w 0xec4261899f0ada 0x6144be863d0716 0x2764cc8511096e 0x7dc05bce691315) (w 0x1e7429c89350752 0x267c261858b108e 0x15d473884b112fa 0x356414b809d0aca)))) (q (q (q (w 0x24058842900a2 0x27622c89990022 0x244c60d8297016d 0x2664261807f0066) (w 0x36d449a40b7802a 0x1e7405b895501c6 0x2de261858b108e 0x15d4738897d133e)) (q (w 0x233400a89990aca 0x116445c80630a32 0x2da060c50d12ea 0x544cc899f0ada) (w 0x14344ba88b900c6 0x293205bc519119a 0x17c40c18ac7096a 0x10344aa8083027a))) (q (q (w 0x37e22c80150a32 0x1e3405e80a10eed 0x294a050c8cd0f3a 0x400c33f853f0c16) (w 0xa5c050884710f2 0x37c03f80331226 0x130c05b83b11ac6 0x274060851112fa)) (q (w 0x233400a8999081a 0x25445c80630a32 0x112c04d850d12ea 0x1dc50482d88137) (w 0xcc248895502ce 0x11345658ab50b52 0x3c342068e3f1cfe 0x2ad204ec09b13e6)))))) (q (q (q (q (q (w 0x542068aeb13a6 0x255403b8055089a 0x26c4f98f0d01f6 0x2b1a02ac09d0662) (w 0x103402a844d1322 0x3ec4aa80770662 0x26c4f98f0d013a 0x377452b4055802a)) (q (w 0x353c3b2899f0416 0x25f471284c30f32 0x1b042c985111316 0x144029829700aa) (w 0x39407d89551ab2 0x14347868975013a 0x25445c809b13e6 0x146446680151332))) (q (q (w 0x75c66d405580c6 0xd1418d8935021a 0x1dc0298d5917a2 0x18c008807300a2) (w 0x24d2029c8cd128a 0xd140818095943a 0x2334100842d080a 0x32da04dc9451326)) (q (w 0x332c4cf809b144a 0x14fc2af899d19ea 0x255204dc94500c6 0x3c3473f80fb00a6) (w 0x14444ba897d0136 0x266428c840d0a1a 0x262c36086b3002a 0x157c56340538b26)))) (q (q (q (w 0x8046ac8f0d0aba 0x16a401982550392 0x1034029844d156a 0x371410b4053802a) (w 0x26e00a840d0c4a 0x2762d18dc50fc1 0x8d4081813d0b99 0xa5404e85b1034a)) (q (w 0x157c563809b1226 0x103478682d30aba 0x146446680151332 0x14c198894500c6) (w 0x2b4c49a40a1889a 0xcc11a8955021a 0xa542d881a50386 0x1b0404d8913013a))) (q (q (w 0x15742af8ac711de 0x544cc840d001a 0x25140318519119a 0x14c198850d12ea) (w 0x26e050844b089a 0x69430581691ab1 0x2ad42d4841100e6 0x28404d8e7f06ae)) (q (w 0x34288844d12fa 0x14644668999081a 0x14e00a80530662 0x14e029818b00a9) (w 0x15942b685ad0301 0x1dc40d582e680ab 0x63402a8c631a4e 0x264c4a982010106))))) (q (q (q (q (w 0x211c3c989b714ca 0x267401d898b0f3a 0x18c0988795156e 0x61a02ac8cd01da) (w 0x267c46b90351c32 0x130c5948d4f0aca 0x34c06d8055196e 0xc451a81011292)) (q (w 0xec3ce8847001a 0x4c43ca8ab7133a 0x14c47380ed00c6 0x146446680151332) (w 0x119c29f858480ab 0x32dc03b807f2006 0x26e00a899915da 0x15b44cf90351859))) (q (q (w 0x26442c386b30aca 0x13a471f844d0a7e 0x804206800d0016 0x188433f409d8136) (w 0x2ca414b85430ad6 0x22e2050c4c32006 0x3cdc04e80a1181a 0x254c2cb80550136)) (q (w 0x28543cc887314ca 0x2adc4ce879d108e 0x3b403181310f2a 0x544cc805311ce) (w 0x32da02ac519119a 0x1544a28baf1702 0x3b4098879b0ffe 0x233402988e700c6)))) (q (q (q (w 0x15600a89990a32 0xa6449a810d05d5 0x244c65b8077118a 0x146446680151332) (w 0x52c801409b80c6 0x288c712809d817e 0x1ff43ff87970f16 0x2e0426182950ff6)) (q (w 0x2de50a89808143 0x3ac3e0810b1446 0x69459c820d046a 0x23344c98953028e) (w 0x2f60698945052a 0x2ea4098851d016d 0x1fec3ff87971446 0x1cc4aa80d3175e))) (q (q (w 0x26c05088b900f6 0x18c4c98953128a 0x1464466805311ce 0x26e02a80151332) (w 0x95c15280a9091d 0x112050c18d1766 0x1f9c0d289351da2 0x38fc22580a1028e)) (q (w 0x3400584e90106 0x80404d805500a6 0x1d943c989b70086 0x1464466851d0f32) (w 0x130c14b809c8017 0x2c233807b1172 0x10c28e87990f16 0x264c4a98a151302))))))))) (q (q (q (q (q (q (q (q (w 0x15400a899900c6 0x239c07580e701ca 0x2e28c88cd00a6 0x262c022ce33133d) (w 0x1efc06e8717133a 0x4bc081810d126a 0x211c41d879d13ba 0x544cc80e50016)) (q (w 0x15428c88cd00c6 0x19d4106400b8136 0x15240d2858d0e06 0x1efc190899d11ba) (w 0xb2c14687ce8107 0xc1c66d845704c6 0x4340eb8fd71376 0x2ddc21f8cf8813b))) (q (q (w 0x175c70b899f0d9e 0xd6404e898b0b26 0x264c4a98935021a 0x28543c989b90402) (w 0x2c098879d108e 0x239c28c88cd00c6 0x27600a899900a6 0x23e44aa80f70105)) (q (w 0x1be416783210e36 0x26fc3b28847013a 0x4c43ca87990f3a 0x239c031800d0016) (w 0x266428c88cd00a6 0x2e04d8055002a 0xccc4aa80f708b5 0x17c459b807f037e)))) (q (q (q (w 0x15404d800b15da 0x2e621840d001a 0x4340eb8c85024d 0x1be4190831480a7) (w 0x2e005907280ab 0x2452041c11b0da9 0x1e4c41d8d271752 0x15b457d8fad151a)) (q (w 0x267c839899312a6 0x244c02a88d9039e 0xdac4c58a2b11ce 0x1c6c041897501ba) (w 0x2c4b186f9059e 0x544cc8519119a 0xb3c38d8f9f001a 0x20e073898080ab))) (q (q (w 0x20ec7de8ba9142a 0x1ac029409b8f26 0x1e3c3b38c27051a 0x3c4c1ce87ed0fe6) (w 0xc1c73786ab0596 0x26c4dc8a7b0612 0x3f6c4f9405383ae 0x1b04361896d05da)) (q (w 0x25fc17b81c30d7a 0x27619882d905fa 0x14e2dd8bc300a5 0x262c2c985d70871) (w 0x38fc24689e48143 0x542748a2701ee 0x20546c98cac816f 0x239c70b809a817f))))) (q (q (q (q (w 0x2b1c05f85a7133e 0x2554021842b1036 0x175c20885a9016e 0x23344a9840d0b26) (w 0x146402a89351326 0x2c00689631226 0x267a04dc0151332 0x26c4c58bc3013a)) (q (w 0x2c00689631226 0x14644668055126a 0x239a04ec0151332 0x26c4c5809d00a6) (w 0x254c00a8999021a 0x24d41e08993119a 0x258c489851900aa 0x41cc621800b001a))) (q (q (w 0x20bc6ed891280ab 0x13c451b8d83037e 0x211c638409b89be 0x1e742b3809d8ffe) (w 0x4ac4d888e70f36 0x26c71f80e50662 0x264c4a9810d1fae 0x1544a280151332)) (q (w 0x14444be850d12ea 0x267204dc519119a 0x244c38788e709b2 0x6fc17983310c16) (w 0x3fcc71f85a90ebe 0x29fc35886b30da2 0x26c49a82cf1ffa 0x10ac02f898b087a)))) (q (q (q (w 0x34008800900ba 0x251400a8999081a 0x1074288897d00aa 0x13a421e835680bb) (w 0x17448689031cfe 0x16a202ec40d001a 0x2c206844f0ab2 0x26645d787fd10e6)) (q (w 0x17e02a8945002a 0x73c0eb90451269 0x17c2eb82071316 0xa545d787fb159a) (w 0x6940df89551226 0x13a42788a370e36 0x544cc86c30d7e 0x17e02e8055128a))) (q (q (w 0x2e3404dca15120d 0x41c3cb8a2309b6 0x2ebc21d87fb0ffe 0x254c2f88913052a) (w 0x251400a89991326 0x25f4286897500aa 0x39428c88cd0a22 0x2de71f833111ce)) (q (w 0x40c086876b1269 0xbcc393843b1fe6 0x376c43c40bf81ca 0x2fc53a860b0cfe) (w 0x266414a8ea5133a 0xcc4473897d128a 0x26942418602817f 0x30600a840d0c4a)))))) (q (q (q (q (q (w 0x12e406080bf1225 0x17c71f80b7089e 0x233400a840d001a 0x144402a800b0a32) (w 0x17602e850d12ea 0x15b44cf8f9f1439 0x17e167871b19aa 0x39bc2c684bf201d)) (q (w 0x1ffc2b389b91446 0xa545d78cd50fee 0x75c66d806b03ae 0x2de0868295125e) (w 0x364c2d481130109 0x262c4cf85930bae 0x17c49a80b70c0e 0x17429f8993081a))) (q (q (w 0x266402a8945052a 0x2334288897d002a 0x180a02acc430a32 0x17c431289a5091a) (w 0x103402e80551226 0xbea02ac00b002a 0x17e6e2805d89ee 0x1c2402e4085891a)) (q (w 0x331c360808500bb 0x5420681bf0c4a 0x5402e805e810b 0x94c45c405f891a) (w 0x10a422784b90996 0x14e41908934816f 0x211c036879d017a 0x12e4265858d1172)))) (q (q (q (w 0x214489853f00aa 0x14444be8519119a 0x22ba05fc0151332 0x2f45b4806700d6) (w 0x24d406583210502 0x262c4a6892f1172 0x107421384af1d6e 0xd5c06980bf089e)) (q (w 0x25d4473825b016e 0x18e42868cad0abe 0x71c0e182ef0b46 0x1034006805f034a) (w 0x23344a980151332 0x15400589930a32 0x244c288897d0a7e 0x17e246860b010a))) (q (q (w 0x2de36082e91569 0x24d41908ead0ebd 0x107425584ad125e 0x163470d88b8817b) (w 0x2f422784b90996 0x25f429f8cad0e1a 0x386406340bf9332 0xe941f383e50e66)) (q (w 0x112060c7590ec2 0x29c404f80c119fa 0x365445c84cb13e6 0x211c41d87c313ba) (w 0x14fc25c84810b1a 0x26744cc897d1316 0x1fdc784899e808b 0x246c1e5838b076a))))) (q (q (q (q (w 0x10744c58999086a 0x3a8c21483d6813f 0xc844a28295013e 0x113c20e892f126a) (w 0x14344ba80bf008a 0x71c0e182ef1316 0x1acc35c8593034a 0x2dc02f85a90b62)) (q (w 0x544cc840d001a 0x1540058519119a 0x11604289130a22 0x17e2b6863f1c19) (w 0x13b44ef8ef31269 0x211c41d87eb136e 0x12da04fc53f0b0e 0x1994059872f017a))) (q (q (w 0x27c2b28f6312da 0x1594492409f92fa 0x2b42be84b6816f 0x211c3e18d951172) (w 0x10f433280b70b0e 0x17c4cf809f162e 0x3a8c4cc853f12fa 0xf04029409f933a)) (q (w 0x254c49a8343021a 0x14e46689131326 0x1e5c26d80e71719 0x1fec2b38eab08ae) (w 0xf2c3098cd50976 0x251414a84d91d4a 0x27cc47380530642 0x344ce8449013e)))) (q (q (q (w 0x244c29f899312a6 0x70c0d2898b010a 0x25f428c88cd0b42 0x25d400a89990a22) (w 0x1142eb80550a1a 0x267c2768a28813f 0xa5466a897d0ada 0x239c0298321128a)) (q (w 0x14344ba809f0abe 0x146400a89990b42 0x14444be853f00aa 0x175c4c580851226) (w 0x16417d409f808a 0x1744ce8dc509b2 0x1664cc860b091a 0x3a8c67e856519a9))) (q (q (w 0xf7202ec97d0a7e 0x1f8436d81090cca 0x267c02e833113e6 0x14fc4ce876100be) (w 0x251414a897d1316 0x267a02ec9991226 0x335405b856d0cca 0x1f84393843d0892)) (q (w 0x32b44cc82950a7e 0x2fc42d786b300ba 0x244c167894500b2 0x27c190840d12fa) (w 0x144404280450bae 0x3428c801500aa 0x14e445c405989ee 0x36ec3cd8bb51ba6))))))) (q (q (q (q (q (q (w 0xc1c2d787e90c72 0x157417d82c30d82 0xcc416c8d6313e6 0x4345e188e7133e) (w 0x24d41a1805303ae 0x544cc840d00b2 0x1540058519119a 0x214489851112fa)) (q (w 0x27c02285d71316 0xccc02940459886 0x1ffc4238c71128a 0x3f5c1ac879b0f3a) (w 0x254c49a810d1f7a 0x2eba02cc8cd1326 0x25143cd805d8ffe 0x288c04d40859332))) (q (q (w 0x2e3408384db00ba 0x244c4a280850256 0x262c02c83230642 0xcc417888e71836) (w 0x1544c9895301ca 0x14344ba8519119a 0x241a02cc0151332 0x2ea40838ef709b6)) (q (w 0x20c095405d942a 0x2ea428e8a1500ba 0x25146ed884680bb 0x544cc80550642) (w 0x20c042805c8107 0x23344a980530642 0x25d402a89930a32 0x544cc898b0a1a)))) (q (q (q (w 0x3e7c0c840539226 0x2ebc4a2405d839e 0x20e3cd87ff1226 0x8241658ef91e7d) (w 0x6941838e6f040e 0xbec2dd810d03ae 0x20c19082d9126a 0x1e4c3cc89b90eca)) (q (w 0x262c466899312a6 0x19944b640839226 0x24c2b28acb0e66 0x64c166816715f2) (w 0x267c45c83a501e2 0x14e40e1812b13e2 0xbec0868bc303ae 0x254c19082d9126a))) (q (q (w 0x137c36186bb0d6a 0x2972042c51d11ce 0xe2c02e409b8aca 0x20043e183c9040e) (w 0x22e404d8503105e 0x251414a83431686 0x137c4738083010a 0x25d44c580530d6a)) (q (w 0x146446680550a1a 0x544cc8913001a 0xbec0e381c3034a 0x11402c8e3f0d86) (w 0xc7c5938ad080bb 0x255402e81031efa 0x1aec17d81c70386 0x20c042834309d2))))) (q (q (q (q (w 0x14c35a86c311ce 0x16471f89131316 0x2334022850d12ea 0x15400680151332) (w 0x35544c0405d8a32 0x11ac21885831e62 0x21cc5118f51140a 0x182c6e289b7159a)) (q (w 0x1fdc3fd87fd0ffe 0xdec5d785af133a 0x251414a805d05de 0x239c041851d010a) (w 0x254c006898b00a6 0x146446680551326 0x544cc850d12ea 0x38fc361840d1cfe))) (q (q (w 0x14e489804500b2 0x113c40d84a71595 0x175c1ab842b157e 0x13a435a840d001a) (w 0x14c0df8cc680ab 0x16471f8e7f00aa 0x41cc022800b081a 0x1c043378a94808b)) (q (w 0x8a430040538e06 0x544cc8c4300ab 0x264c28c88cd12a6 0x14fc4ce9073008a) (w 0x180c7f78f9e80b3 0x17c41d58327215e 0x293409e8faa80bb 0x10c0c583b112aa)))) (q (q (q (w 0x205c2b28fa5166a 0x351407280ef01d2 0x24d40868f951b02 0x8a44c9895300ba) (w 0x1762c98999133a 0x114c1c88d811495 0x1cb2041cedf021a 0x3c42042c565077a)) (q (w 0x335458886af0512 0x33d40418935010a 0x1ae402e89450ec2 0x10342f88ac711de) (w 0x1604005899312a6 0x11428c88cd0452 0x41cc00a8999133a 0x3aac3cb848a80bb))) (q (q (w 0x335407780e90ff6 0x8a414a8a5b175e 0x344478b8f148107 0x26dc3b287010d4a) (w 0x1e543c98799137e 0x3a459a8ef70a3a 0x2e32042c80701de 0x22e204dc2130f36)) (q (w 0x214140829718fa 0x3aac22b818b0136 0x251411484950ace 0x20e4a989930106) (w 0x6ac22b8ef71a89 0x244c041832d0d5e 0x14344ba822900ba 0x239c4f9855d092a)))))) (q (q (q (q (q (w 0x1464466895300b2 0x544cc800b1326 0x14fc022899d20e6 0x2e3428e8c7480b3) (w 0x28402f8c4280bb 0x103429f8059133e 0x267483980151332 0x27143528a2080b3)) (q (w 0x74390807480bf 0x34446c18ef7126a 0x1b3c20e859312a6 0x209a03ac6a50dbe) (w 0x1d64ce807511aa 0x6342de805511cd 0x1564c988cd12a6 0x1d842ec866117e9))) (q (q (w 0x288c80188b900aa 0x3d8c03a86fd112e 0x17c2b2856b08ae 0x9ec13e899f0d9e) (w 0x26642c0899312a6 0x15620e88cd133a 0x320473b818b1511 0x1b4707893480bf)) (q (w 0x237c1b088b91c86 0x27f406240758316 0x1d44a28345082e 0x3d8c02f816d02f6) (w 0x26742c0899312a6 0x366a02fc913119a 0x1e7441d807580ba 0x267c573882f136e)))) (q (q (q (w 0x1aec36184df00be 0x3ec6038e3f1226 0x15244738f0d08ce 0x182c20e842b00aa) (w 0x117440d84910906 0x69412a845908d6 0x175c60d8ac70b52 0x254c206800d0b26)) (q (w 0x544cc800b1326 0x14344ba8045133a 0x1464466907300b2 0x1744e78f1680ab) (w 0x115c7c0883a80bf 0x38fc26f805f1b36 0x15142a088e701f6 0x26744c989530a92))) (q (q (w 0x14344ba80151332 0x262c466907300b2 0x11428c891300aa 0x38146cd405f803a) (w 0x1e643b287b88107 0x17c041805d0ee2 0x244c4c98953003a 0x1544c580151332)) (q (w 0x146446690731212 0x1142868975133a 0x1b8c2b38b1080bf 0x41cc4ce80858a82) (w 0x20a04dc50d12ea 0x357c3ca408380ba 0x26744c989530106 0x2334839850d12ea))))) (q (q (q (q (w 0x266448980450a32 0x3bc8604083802a 0x242402e87710f2a 0x29ec2e18500813f) (w 0x15ac320841f136e 0x366c22b883b0143 0x3c342338043013e 0x20c2a4854511ce)) (q (w 0x264c4a9805f0136 0x25d44669073133a 0x11428c80590a1a 0x262c00a89991226) (w 0x184c381405f80aa 0x1c02041c4570a8a 0x20c04dc5410dc6 0x1e744df805d0142))) (q (q (w 0x20e423883d1076 0x12fc0298ca91721 0x3bdc6c0898b0b1a 0x26644a989931b36) (w 0x3945294053937e 0xb1c77d82e10c16 0x1aa42c18502813f 0x1f3a056c1d31552)) (q (w 0x21cc02980ad013e 0x29944df89b714f6 0x3bdc3ca87930f32 0x6ac0418d9b00ba) (w 0x244c02f81a5034e 0x1144c98953081a 0x41cc00a8999133a 0x1544c58519119a)))) (q (q (q (w 0x14e02c850d12ea 0x267453289bf0fe9 0x39402985f1008a 0x17e02c840d1cfe) (w 0x4c409580d91b35 0x254c02f8795107a 0x544cc899d1326 0x2334839850d12ea)) (q (w 0x331c73f80e50a32 0x1642068053034a 0x120c21a8cbc80bf 0x17c400a860308b2) (w 0x3fbc7cf90ae8107 0xea41938083143e 0x154286800b081a 0x3df4668408380a6))) (q (q (w 0x26ac7f781bb1f3e 0x14c206800d143e 0x3c347d28954813f 0x398417388e701ca) (w 0x26640418945082e 0x14644668953002a 0x267483980451326 0x14c02c850d12ea)) (q (w 0x20e04f860b00be 0x1dbc4b781e512e5 0x377407786a7133e 0x105c57482e705be) (w 0x19440f6811d128a 0x27c30580830086 0x544cc899312a6 0x2334839890900a6)))))))) (q (q (q (w 0x25d44ce805f0a32 0x14e02280590a1a 0x3e543ee80ef07fd 0x10ba041c90915c2) (w 0x27e3cd8a2313e2 0x38fc3f180e51459 0x4440ef84df060e 0x24d4162810d0106)) (q (w 0x544cc805f00a6 0x1144ce899312a6 0x262c28c88cd20e6 0x164286897500aa) (w 0x20b4693809e80a7 0x16607789b080ab 0x107465e84b921c5 0x41cc077800b00b2))) (q (w 0x16628c88cd008a 0x194450c875f1f85 0x43449a81ed1626 0x5400680590206) (w 0x41cc2c08519119a 0x14c2af8f0d12aa 0x59803a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1805979735667294212),(5,136354811420809),(6,163),(7,981900731069595794),(9,224305472905220),(10,16175112393),(12,119860593524883),(13,2040039),(23,136901614182452),(26,9408979025201760682172),(27,8117414157133615939717),(29,9335092916379678318617),(30,15237582622516214161430),(34,136354811420724),(35,4686036006804967432286),(37,92370050850869),(38,1022627332297918447693611843624),(41,138555109974217),(42,4783680005045774764016035050911729259479482386),(43,2576145825245948874594892160344089),(44,5030604618998918567953718259146757),(45,1148524020133584948),(46,123622995624126565484666905),(58,479164098140114835557433659434000871399449),(62,1878069771338424340),(66,68725987041367),(67,8376949633909195151582347344945156),(71,8707854109071897665669),(74,9408956471466475569206),(75,1148555358832615535),(76,72845898136035275568423069),(77,208915598680155),(78,588079046029330915684650824749222864543773),(79,583945313115939300434293363237452867846150),(80,15237519568273341603919),(81,1216014784571498502),(82,42374172997506639345862977524197367940),(90,4989982851225372839189438702731408),(97,1148553160883421371),(106,38388006967746290789048373),(107,126033542186047456325828627),(112,59243416400315122732539956),(113,12282208403),(121,631416521395998294261552521268),(123,10000425012),(124,86321663090740),(126,4612194981816908349508),(127,10000310324),(128,5756068780064155664437),(130,589389997383580038088829071939102738423828),(132,103915459944500),(135,3456759802611396243640586916833859183545827332),(137,16980353230),(138,3579091739247999762454),(139,8449626711985977663541),(143,100615448477828),(146,1843400),(163,103365100068916),(172,53171391723742736051405574436156874810),(182,8228238752157111845004),(183,572025878461554750),(184,4169401061504629350417),(188,114859316620756203868667949),(189,8228238735114278961292),(190,67405289009711401925705864),(191,932349587209011350),(199,9408979020804250681396),(202,14906410433264178700329),(204,16711975012),(205,3763487110844574400551),(206,8855337954478413062225),(209,1148557009375502524),(216,4612194981816908029997),(218,10773348923201055662084),(219,95119098552372),(222,92919806599220),(223,125905424130100),(225,125905692565556),(228,774711505958502453),(229,1026915284316102788),(230,1026915284114505781),(237,136902620348480),(238,11437445232199360462895),(240,10846928735012546469894),(241,1468229558850871302),(252,139104932306996),(253,1035923583082487942),(255,1035927981531652233),(265,1927609366165757972),(266,140754468184116),(268,4169459615996366561297),(277,18611342099260499994968268333807779889),(278,38085074311363111413989420),(280,571992890495377430),(281,77077913376038257987870882),(282,1771072098453726347272),(284,33249260523574189116170278),(285,76473450290564718335901748),(286,102266259734690),(290,1603336999258169389),(291,34156213151735781605679149),(292,1207024624592855044),(294,105016045478050),(300,8052730660229118212312928069328921),(304,1657386790648406055),(306,1000349550337257283003001471029),(308,14093884491595489370191),(310,1720444885033271343),(312,7564070381717485133959),(317,4612172460519632625751),(333,61150653938432733937399144193888419856),(344,549703714644382321117173522574),(345,77380144830927622167339181),(351,1139537709519003701),(352,1878069771674361892),(356,15385134050510213914643),(359,12282388532),(360,12550823988),(361,12013690932),(364,106115556941876),(365,5111761502976050173704969630416949),(373,292760365736050696),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(384,16711688304),(385,423386197285609491),(386,15237402456538739040278),(389,1540284404982276118),(390,136902151184436),(391,8523265057949247488175),(392,8523265057949247488166),(394,855785096552431766),(398,2892073),(400,106115288719412),(401,101717107875892),(402,136901614297140),(406,4612122919274463797284),(408,10537312308),(409,106115288604724),(410,563017030140821533),(411,1153060608935755995),(413,1153058409375260724),(414,7084382990302365024309),(415,9150449853405433364533),(416,9150418326557834805301),(418,9150449853404493840437),(421,7748667836847487804650263450927150),(422,155039394127890),(423,5030515474016651504607258814980177),(424,16107044928),(425,1010196854899879905402200621122),(426,1130507421997170850),(428,436899197472710678),(429,32644797613767974040444964),(432,869298643609600157),(433,77380587377133459648823441),(434,842263300809064500),(435,1720444882952609847),(436,1139514621251829917),(438,1126006022265348148),(439,631425893449098647704700092468),(443,7084401006900166230069),(444,139100905906228),(445,139100905775156),(448,5111711971772292256281481385705525),(449,846777897297674292),(450,9408974489714014150812),(451,1135011021691519029),(452,38387896287284599256899625),(464,9224241334949502181530),(465,35561068079107432087209217391078809742),(466,1148524020670759074),(470,106115691282594),(474,1148522920622260386),(475,5132036482521614609736888149540917),(483,4686036004053637881904),(487,626455997522892336470261244054),(492,77078245480485829779923105),(496,5213094309532466412485631802409012),(505,21103766337811040899765554716277588012),(508,1540300898059345987),(509,1878056574447427625),(510,15385147569556373078084),(513,277330607474187983474303238160),(515,178125984538628),(525,314474552969070140199497277476),(528,1121502421094473780),(530,7424248318089935559899494610419758),(534,4169256917175804018696),(535,58488567395543243858346433611403673604),(536,479164098140114835557433659434000065962004),(537,235299179765780),(538,1035945575865442438),(541,292760365736050708),(544,1265573624208392209),(545,30528992813381748808384517),(553,35738087776278),(554,563003286044237904),(555,15053020595190753755202),(557,70126147029240944149037108),(559,77077913371520365246292130),(560,4706034073672857895523257934823556),(561,869295895434543239),(562,16913473660),(563,9798992004),(564,34155733486817281222803473),(568,114860939934234693262360653),(571,4612235516959246426132),(575,1040437629144195207),(578,1144037465621446861),(579,1540300897656692758),(580,2039915),(587,479170746917141249701928611658759242227737),(592,13209454080476299665487),(594,8681151116851648422435048407965751),(596,7637744768020833730696),(608,4612140935322240917521),(611,106397868842561390946910224),(620,37783101313559910500605981),(621,983009019209995691254937231378),(622,1071984270166769830),(626,31133566345106709893292054),(629,2039832),(634,517249969381994382514134057650763080417326),(644,15385071001762416197637),(645,38387453493360439627014169),(650,5192928283218686667149282085453984),(654,1261055727171215367),(655,9445818464106941358256),(656,175926222856209),(663,631405037375556232685008658455),(664,124826092304153396034289690),(668,10330568524684251570193),(669,63475837256996001871011892),(670,139103120875677),(681,1139540462795194525),(682,76472675441733133644497041),(688,9335083938325132976273),(692,1585336894333083677),(695,14093884496543895789647),(699,1148544912465666193),(701,7379400259753355255902),(703,62870636581019528467644549),(711,3800452665380647936007),(714,15436906723),(722,77078356174431381487894580),(723,139100570230836),(731,945889557857517472536567668761),(733,463918594066161671),(735,846777896961876020),(736,4685936913318104653886),(738,2555846072995808093765112258986025),(741,1148554810352246968),(742,84672462872628),(743,77078245480468785201938582),(744,8377207150223629689048501349703702),(745,77078356174465468966076578),(746,614085967448978313798688637076),(748,5172628539734992374234409397125310),(749,9408771827179080302737),(752,7708107968795214563182758626607169),(753,3732404118460760474107254697328692),(766,2576145827663911225812140891185174),(770,14631420108),(771,38386973832963681350451225),(772,1148557007093506231),(778,36876222449883555029352498),(783,38387195238940657437827097),(790,72846562326909970040619181),(793,1393940871747516479141375800033539079272562696),(795,1080994217999302828),(797,138554371768461),(803,5192923322692747408753945948192913),(805,314470321470415540720478142508),(806,1121500773102043188),(807,13503584176538181550119),(817,3468379734763266039833),(819,633902378470275652120437309614),(820,8191210138977971642510),(821,628946386297930151885490462885),(825,46691668915620048241965111134101348372),(830,4169459609949992255536),(832,53175367076025051668119190958271537172),(836,16107708528),(844,42540468506038256817591281268511187106),(855,68725987065947),(859,1112493574183149725),(868,1148554810352066750),(875,1153061708849963191),(876,9076626847211917049908),(877,851275997957562420),(885,32039854985043497856811012),(887,1040435979809603719),(891,1121496923536261172),(892,8449478085502699847732),(898,53175367506875337320618076055888175129),(901,68457817928749320208497366255691898909),(907,1148524020133707828),(908,4686022494354267422768),(909,1031425481684066356),(910,63477573991950504935607605853692813374),(911,15237506057473787895815),(912,1126035161940942995),(914,828760199582089268),(915,1139514621251829812),(919,1153061708313116862),(920,238710573137821704),(924,1955571067137730707464),(927,9445602261633315512372),(930,140203907473601),(932,74960337620641670507839540),(936,15385039462821129428998),(939,27649384510),(945,1751936540138848260),(948,1855551772463710237),(950,1022418281489924148),(951,1823994134176776196),(952,1842008532686258180),(953,1044961019980455988),(954,986391683225854100),(956,633901773785977887723682725940),(957,1445717610041311280),(958,14020088513050473963612),(961,3252489),(963,3350797),(964,3318031),(965,3481873),(967,1769972931565568044),(968,6936898554770341732061924385153049),(971,3449113),(973,3514649),(974,3547417),(976,3318043),(977,3350811),(978,1139543209829220509),(979,3416349),(980,3514653),(981,3547421),(982,277330608654923736974124138512),(983,14647165178680061501444),(984,762601289780520574314646487046),(986,3252519),(988,10920936384940078211079),(989,9076667383459068690484),(990,7674638264415596716168),(991,1139516820878950452),(993,3547433),(994,14499618272979467206722),(995,14794766178158820032578),(996,14093884496544566927454),(997,14942340130748496445506),(998,1819512527466643500),(999,1842030525603495980),(1000,1148557009375043636),(1003,38388006967750141026107440),(1004,136905304703072),(1007,9445602263833748308020),(1010,247727118241415188),(1013,3547447),(1024,3547457),(1025,3252549),(1026,77380587539282838315892845),(1027,3252551),(1028,1441187619047596049),(1030,3318087),(1031,3318109),(1032,238718269719232532),(1033,1878068121400131634),(1034,1148557007965921332),(1035,14610298737421724516418),(1036,1544801748974714930),(1038,1008906931979452512),(1039,238718269987692566),(1042,13245334269153927553118),(1044,3449175),(1045,849282484289657082271209676894),(1046,3514711),(1048,391843407708004377),(1049,3468379728163712974868),(1050,12876304794493026664514),(1052,1878056574514536489),(1055,6789203555527171481652),(1057,631425893670518123384370642996),(1058,6247244621162274576897000062631940),(1061,1121500773101920308),(1062,3449189),(1063,3481957),(1066,1711436586065731685),(1068,3449191),(1069,144295842390971137499199812168315419279364),(1072,626470506219228780348556198033),(1073,9445633791779985063952),(1075,136354073264332),(1077,2150158270771006118245676664365097),(1080,34156213174254881468710950),(1081,3481969),(1082,238710573406298120),(1083,1661881595122647120),(1085,15237452008780970213426),(1086,14906410425567597305911),(1087,563012082606710825),(1088,8449347462419258081413),(1089,77077913200372031916605492),(1090,38388006895679900456771609),(1091,626473528865958842727098843298),(1092,1153061709319733421),(1093,77380587633869427754893516),(1095,1715930838569099332),(1096,9150404763524431847449),(1101,9445872513898734166068),(1102,77078282130749906077515828),(1108,88514981232656),(1109,67102135271651103778979985),(1110,3468379728163981434902),(1113,900799093062967305),(1117,1153060609606557853),(1118,76473745681695617339662520),(1119,1835104),(1120,950363987329343654),(1123,37783433377478384785596454),(1125,136905304703000),(1127,616566985904869154411413684248),(1128,3468379729264097042452),(1129,247727118509875222),(1130,229256563884124),(1131,1148557009174118593),(1132,77075810226508334890238102),(1135,4462608014786254092587878518456456),(1136,2398261396959851085841),(1138,1121496923536334900),(1140,77077913128302342915104820),(1141,5172640921854877449831331848855574),(1142,1139516820946182196),(1147,67798660490775583349783266487892983825),(1148,855785096552194183),(1149,9335174030110970650808),(1150,8818052633370055680048),(1151,196266382622740),(1152,8523224525002509697087),(1153,66498668616648500001685556),(1155,67798660490777699302040510613112242205),(1156,391842307055493139),(1157,9445881516149313994914),(1159,9445602263833815302289),(1160,1148554809747972148),(1162,58488323989294119294436829104760209412),(1163,1022608598670481767612419940439),(1165,4990047229548098434626918186107015),(1166,864795044049289269),(1167,225),(1168,9445602261634255175837),(1169,307041169708493862060008423452),(1172,119697677108564913964982318),(1173,1121524412534521910),(1175,3800421130838347161625),(1176,226505905651804),(1181,1022608598670229526448183894038),(1182,136902083346496),(1184,15385147574504980783196),(1187,1157562001888608320),(1191,77078356138423477672886324),(1194,136349240836228),(1195,609124836751513567388557918260),(1206,9408623198495906701364),(1207,563017030878896190),(1208,5192905983371837441557511305314479),(1211,1031427681043161140),(1213,8296391996328619533850687310020612),(1216,3925084980185476490402000250748499459504652292),(1217,17114554525),(1218,9335174025162362724404),(1232,2271904730338006202848682145497134),(1233,12618036870511105556559),(1235,1148555359906676919),(1238,3416421),(1239,34156213174253781957345348),(1240,3468379737509561810964),(1241,3468379737509561810952),(1242,9408979013652660330548),(1243,3383639),(1244,3383607),(1246,2287643992258225815572),(1247,3416445),(1248,563009333559525456),(1249,37783433354953239219109968),(1250,4612235516962065334364),(1251,4612235513113774637133),(1252,2039894),(1253,1071984270166614182),(1254,945894393560868001294238335014),(1256,423386195406520339),(1258,77077913330981370321977396),(1259,38386973832963681820270614),(1260,1396149973036736534),(1261,1153061709319864540),(1262,3383679),(1264,3121521),(1265,38388006967746293205270608),(1267,1387154318519672857),(1268,981885336094474395),(1269,1148557009912430812),(1270,77380661164111953510400169),(1271,1612349146651205702),(1272,153933305790469),(1273,14832746653),(1274,16711680064),(1275,1572928),(1276,153),(1277,16711352344),(1279,24),(1280,2892061),(1281,15238595941778422685775),(1282,4612194984565083217961),(1283,1148557009375428796),(1285,3579091739247999860758),(1286,4686022494356415168604),(1287,38387896287281850679541840),(1288,3121461),(1289,141295700901952),(1290,1585329197751574557),(1291,1441221704109383721),(1292,1148519072331514006),(1294,1148519072331612310),(1296,3579091739247999860806),(1297,3514721),(1299,103366442246196),(1300,9408979012556504358964),(1301,106115154288692),(1303,115465033918161135642271766),(1304,8892375604550803234868),(1305,13209454080476500992079),(1307,950360687451996212),(1308,77378373754327766762922036),(1309,8560320677882342178868),(1310,990907380232396852),(1311,9445881522748330090548),(1312,1860020734655873062),(1313,572019282264440880),(1314,5132046379694072084993725678362760),(1315,1153060608666992819),(1316,226505905651792),(1317,262470492037476332793191841836),(1318,1148548762098712766),(1320,9335174032859749425204),(1322,633883637574137173534135525521),(1324,1445703312832929799),(1327,1153060608666992797),(1328,1085469776657268881),(1329,77380587498732848208527522),(1330,3416373),(1331,7674714826158011170956),(1332,168797668150216573936684183444274720972806),(1333,68727060832333),(1334,20771337609743961784390301034488209425),(1335,1135012671898640540),(1337,120959433859220),(1338,626472622134718654160500687036),(1339,21103644608692004916113431087076843545),(1340,115465624213973144219402310),(1341,3383655),(1342,1720444883154198590),(1344,1955517017344461406220),(1345,72845898068465885713244308),(1346,563003286044172317),(1347,292763116193054756),(1349,38388006967746290789105712),(1350,423386195674996755),(1351,15237582613719651172374),(1352,10478313637148706897932),(1353,72845197092194933510815880),(1355,20871389246),(1356,1860016886029533206),(1357,3925075450783760369066426662858031348259635206),(1358,9445818439364708155549),(1359,169882936098908),(1360,29319919527919614859599897),(1362,572025879401316414),(1363,1261037034399662085),(1365,4612235510912603635741),(1366,900819986870902807),(1367,479170744320658579344101478790298560110621),(1368,2629929),(1369,628941247698974383220416757902),(1371,15385147560757058314260),(1373,69219120686196387805929629),(1374,13577312605488041173069),(1376,77380661434359819607441570),(1377,58488547095799759462933123253595029532),(1378,2150190453584585897409895756611588),(1380,1585335794821341201),(1381,14161658060),(1382,3449129),(1386,1062275868309898563590751469634),(1387,7261734054629727131314445433454662),(1391,2576175538225075449395465035399212),(1392,169328482099236),(1394,8892375604548789968948),(1397,9335097462319832735945),(1398,1376296),(1400,13134545706772720951337),(1401,4686022487209388245054),(1402,1022576859423557065249462099972),(1403,63145470000283397004500115044417675293),(1405,1022594089789506730268404990039),(1406,77078356174462170967818414),(1407,1148548762098589886),(1408,1265581320789745743),(1409,208915733127260),(1411,436900847075991614),(1412,1878069771338784797),(1413,8377244302933689243461209767206937),(1414,292768064196722708),(1415,15385147566807594008612),(1419,1148555905367113890),(1421,348491019297543399918651723892460975571101),(1422,28412966809694825110355993),(1423,16711598134),(1425,17047691390),(1426,14020097521898996146268),(1428,1585329197751713809),(1429,990895282853224595),(1431,21476286529),(1432,963880279943684191),(1434,1787965337157812228),(1438,633901471333153050184327233708),(1439,9408839379524223475862),(1440,1080989268317282413),(1441,1261030437330010129),(1442,7748194942241286616875219410231340),(1443,3579091736498750930966),(1444,14906410433264648798273),(1450,3547445),(1452,1783483730447679532),(1455,9408708773487305965734),(1457,563009333223759920),(1459,4169459615997507649616),(1460,4169450602750603296816),(1462,307041169708493860410606764060),(1464,89464680070542517336350758),(1466,1337624621243465764),(1471,900799097895395409),(1472,175929444278289),(1476,292768064330965014),(1477,626473226597592412882832957588),(1478,123622995624126564679229460),(1479,107604728577300715888910341),(1480,1878069770264682516),(1482,1148553160883396798),(1483,1261038134985170951),(1484,2629913),(1489,9445881522749001547966),(1490,1720444884026638387),(1491,1589839394112970772),(1492,1261030437598470149),(1495,175929444278313),(1496,77380661420849018577494191),(1497,869298643609600052),(1499,463926290647785513),(1501,8892235973166716035207),(1502,8560320695475333529748),(1504,9076874545743393079471),(1505,314470925933356879279032705049),(1507,4685968442362645954608),(1508,1612349146651205670),(1510,7748766889280406320438368174661726),(1511,13577375657532561612848),(1514,66497856797758229383905413),(1515,1116971876787560489),(1519,1261037035473543173),(1521,38387564200851427920691238),(1522,9445881522749001416894),(1523,1139516821281816738),(1525,633902378211998707192077582498),(1527,16712073328),(1529,13208377720165559361615),(1530,77380661402821424854696098),(1531,139101174472756),(1532,869296994543485073),(1533,3456759802610970293228846808983953707041439748),(1534,123314603042287727034376258),(1535,13577312604388260651025),(1536,1012738318503066872746860396548),(1540,3023129),(1541,8117414157133615865989),(1546,1441214007528112175),(1548,1080994217999442092),(1551,2031831),(1553,9445881522749135503548),(1554,2031702),(1555,14942159953224739758086),(1556,13208440776058035019846),(1557,62871559003799854209179781),(1559,9408924951217557602464),(1562,1585329197751697485),(1563,13134644792563942072388),(1564,1711437685778686053),(1566,9335178530957926088861),(1567,208915598639163),(1568,74961075566961964667256977),(1569,16644644950),(1570,14094753694022032171055),(1571,1720444882952527919),(1575,342311506240749574),(1577,1153061709319749815),(1579,1148550409084174481),(1580,14021128846212858519629),(1582,178126320082948),(1583,1603340847884836932),(1585,1010265461698437987236542169117),(1586,14093884491596093415511),(1589,6490650879657268016648745269076023),(1591,9408924972110560370878),(1593,10330568524685056909337),(1594,15089733919008555704326),(1595,1878069771338817604),(1596,19949194611138482535448580),(1598,7637857366808617689224),(1600,5172638446277990141194655717916862),(1601,10920927381589449711621),(1602,1265537886321950728),(1603,1764733055693061634021262897496068),(1604,14094897809208564785231),(1606,1720444884026400827),(1611,572024229194113086),(1613,16175145191),(1614,13577366650332836921392),(1616,1771072099553237975057),(1617,77078356138423477672886429),(1618,238045945315336),(1622,139104865722574),(1624,4612235513113841639501),(1625,9445818439365111021713),(1626,11363649242107862130708),(1627,1117003217700716560),(1629,7674638251220450508936),(1630,8449545644995675234440),(1631,1117025213370474697),(1633,1638486),(1635,1031448572972048548),(1637,572025878663102551),(1641,479170744280076426255796122605867265089580),(1642,436900847075991600),(1644,114859316620751259287593005),(1645,1771072099553237975048),(1646,77078245480477032680317118),(1647,1585335794821480477),(1648,1085473625552068770),(1650,34155733495824480477560849),(1651,3579091732646768836616),(1652,49872359509706200636923921),(1655,292768064330940438),(1656,37782510824075525693349910),(1658,563012082002829357),(1659,4612235513111626752041),(1661,31132238211059700178690070),(1664,1720444885033402462),(1665,66498484090639526938181777),(1666,140204713058509),(1667,7674638264415596716172),(1668,9445881521099734130863),(1670,86),(1671,13209309965288424874031),(1674,77077913394053208803508400),(1675,175926222888977),(1676,77078097884011393944461510),(1677,4612235516962065334301),(1680,1035950524204638342),(1681,1085487370991116421),(1682,9445872513900143747292),(1683,12618036868861837647879),(1686,1540298698834763798),(1687,1603411766250586180),(1688,14499438108649850052614),(1691,13577312604388260847633),(1692,4169450602750603173905),(1693,14093884491596093440062),(1694,202866405638224),(1697,4538335942979625869334),(1698,4612122919274464075798),(1700,62870636653085369849487496),(1701,120960977502356),(1706,1540282755445891091),(1707,9445854497302611009720),(1708,9150490364358582894632),(1711,1878069770264682532),(1713,140204712665245),(1716,1720444884026613847),(1717,33249260510085932839911446),(1718,10810269458237556883522),(1719,38387896287284599861264464),(1720,77380661294719091550208157),(1721,1148557009912316094),(1722,58337681405932864185581713),(1723,1148555360644874433),(1725,1603340847884836900),(1727,436899747497435158),(1728,563003285842878486),(1731,626470506219255790949660500104),(1732,31243166039176475030297330561909417869935424774166),(1735,9445881516150320775343),(1736,9076883578784056991945),(1737,9408884439714182586569),(1739,32644797613767974040477737),(1741,1010265462141191375150966825026),(1743,1139548160517439645),(1744,1153061708849963198),(1745,633901772789642016570379354272),(1746,141304224686144),(1747,2924853),(1750,1950094376940412945),(1751,38388006895679900658098201),(1752,9335137996365948010660),(1753,4612140932571649646633),(1755,169328482099220),(1756,169334790578229),(1758,14093884498192760496175),(1761,93696436884977388666396697),(1762,1135039063399170237),(1763,1860038328989663302),(1764,4685968444013859700798),(1765,72845344589573134576918664),(1766,67),(1768,77380661380308926490812592),(1771,169328750534676),(1772,29058670640),(1773,238051851247657),(1774,1148518522240155798),(1775,1148557009375502556),(1776,9335174032860353724600),(1777,32039854985043497856811029),(1781,178125984538633),(1786,1144046262788145329),(1788,9445881522749135790263),(1789,8523251547150365376678),(1791,9408924972660920205478),(1793,16711745632),(1795,15237433991081509568534),(1799,3209981195944441618440),(1801,15237433991081979469849),(1802,572025878663118877),(1803,1022608598670229528097451335705),(1804,131957436235919),(1806,9187564042126802657476),(1807,3579082725447514112020),(1808,563017030140936221),(1810,1261030437329993745),(1814,9408961009155191931064),(1816,32644723813277031559536645),(1818,14093884498193632993367),(1820,1585335794821365789),(1822,93394131737687874263891990),(1823,1031445275041407124),(1825,1040432131183337622),(1826,2029367048981818032136),(1827,131957302001805),(1828,2039904),(1829,138003474841748),(1831,4612194981816908029988),(1832,547227834528895546174341185669),(1833,121509860581509),(1835,626473226191728011716364353693),(1836,193528073035870),(1837,1148557009173881015),(1838,1540278906014343187),(1840,1387137824704405529),(1842,29233155003409967067571156671857217047057819385860),(1843,1724948480633724969),(1847,1396163716931960851),(1848,140204377366732),(1851,1148555359436914863),(1853,1148557009912447198),(1854,9445881522749001294017),(1855,124809335308436),(1856,193520556818509),(1857,1010265461440143036158426333250),(1860,2150098842092411620113823582699524),(1861,1445725305884565583),(1863,1400689311288639550),(1864,77078171576397250046582941),(1865,8892402627796626940069),(1866,19948751844240868136501252),(1867,262460819745340580137078677510),(1868,14093884489946423287870),(1871,14056914436754229215254),(1877,119687567288493311217205314),(1880,1022421581635739802),(1881,11437373172956055117849),(1882,11807303351597028188180),(1883,436899747497435206),(1884,32040297760945562395926534),(1886,309519165997544756919495245870),(1889,4169459615995359789097),(1890,15237433991081509568537),(1891,103367843486942513972305945),(1892,10920981420936486133777),(1893,269899643983874462136911577092),(1900,279807395833728110513388732462),(1901,1031448572972048517),(1902,279808000370424893023302664236),(1903,3210026236889792946201),(1905,38387453493357689371549721),(1906,1387164214124494889),(1907,28317776302989068642130713966038496449290116964356),(1908,169328750534692),(1909,2150098845719447346883892655210500),(1911,100615448576132),(1914,10537312390),(1915,15089828501747556081668),(1917,208915598770235),(1920,14093884498193834369118),(1922,7674638256168252801037),(1923,14905541226988472623148),(1926,1031445274437066899),(1929,1612345298024652847),(1931,8296352310013454361379438493581316),(1933,38552277361872608571644550915801882760),(1934,1711436586065633325),(1936,1148557008100139191),(1937,14462814842529937571886),(1938,945862663279975253389777682526),(1939,119687567144357779625852969),(1940,8560329705973458854023),(1941,1387164214124453908),(1943,103371275027230123304206358),(1945,9408924972109151125670),(1946,1657386792527716423),(1947,1387137825308483604),(1948,1040442027123286151),(1950,7674638256168252833927),(1954,596756318056275521535634677900),(1955,9445881521098123124919),(1956,77380587552798586611278025),(1959,98530332310453589293457414),(1961,14905446628856175190060),(1970,5172611206156221633643797888123037),(1974,1603338098971279396),(1976,2080894),(1977,1153061707239112815),(1979,1261021641035620359),(1982,105015642783906),(1985,7305698876042572267655),(1990,869299743725289634),(1994,391843407707971604),(1999,136351724003460),(2003,5111761501465224958596606862622853),(2006,12655038453846748413990),(2008,428359293447726618612752400430),(2009,16711942240),(2012,74357830281905344559308966),(2014,1261055728110739476),(2017,77380587539282836839481501),(2019,2150175607069896720337864199553028),(2020,3023169),(2021,77078356174462170833584300),(2026,31133418946813199999688726),(2027,4169428084752130891798),(2029,1148555360443424943),(2035,1139547610493157502),(2037,2150158273491163044391430960373764),(2038,5172633493308612027649046307143830),(2041,1112516666678870180),(2049,1585329197751697425),(2055,262474421489161483201370275844),(2057,9445872513895646904477),(2059,837766848812695697),(2061,1932095923027591238),(2064,596757225156310956348273868950),(2066,4169459609949992132625),(2067,125908712800453),(2068,6493961058811382956168),(2072,56825601668094157741260933),(2074,9408979014204631015586),(2075,9445881522749001294014),(2077,1085494517682479270),(2078,15237582624166085640230),(2092,8892267488468502978696),(2093,614084758006532751171349880980),(2094,762603104460553606615871422470),(2095,77078356138405333248000157),(2096,4685896368825488023572),(2100,7342227527531808079880),(2101,1153061709319430239),(2103,1585320401457242129),(2105,16644644960),(2106,9445872513899338244253),(2107,140202699489480),(2113,77380587633869427754893521),(2114,71334740861516989099909265),(2117,418872699906048006),(2121,9150409305613543809165),(2122,1130507972356915350),(2124,38387564236863727164506116),(2133,15089945617330784911409),(2135,1022421581367271574),(2142,15034032224),(2144,229251731456020),(2145,1878056573507805204),(2150,1000293939048493144323872096276),(2152,14906410433264178700332),(2154,2031841),(2155,2031712),(2158,77380587408663604910022672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42545658abb0e1d 0x2bc1dc84291566 0x1d7c7a48fc31f06 0x16040058015001a) (w 0x17c4029855f20e6 0x2bac748405f83da 0x1bb46ee8e570d82 0x24d40f6832700be)) (q (w 0x23340068103021a 0x14c2af84fd0a32 0x396465e405f8be2 0x26c43ce841d108e) (w 0x2c02c805f13e2 0x1464466804501de 0x157c786895520e6 0x1cc202cc01d00a6))) (q (q (w 0x17e489806b0356 0x233402280ef00b2 0x3bc02f40598a32 0x1ab4170405f919a) (w 0x12e465e841d0a02 0x29944db88470b16 0x2c3ca87930f3a 0x27b2041c04520e6)) (q (w 0x284c78d8945079e 0x1f2480b83c5133e 0x4ec1a683470692 0x162c29687a30972) (w 0x1fe40a6815518c6 0x29944ee87a91446 0x22e417387d50fba 0x24d4011801f00d2)))) (q (q (q (w 0x4ac63981310206 0x254c206800d0106 0xc37d800b1326 0x17c2f884fd01de) (w 0xec4c5805911ce 0x11483988cd00a6 0xe28c80151332 0x161c02cca0102a1)) (q (w 0x1e540d290c080bf 0x24d43968fbd1fe6 0x1bb4790873b0762 0x1e7404e4083933e) (w 0xb9a04ecfbd0f36 0x1e9c532814d004e 0x8c00f8a80815b 0x4d405687950262))) (q (q (w 0x269c1de8e19030e 0x251404e89351f3e 0x3bc00e899312a6 0x75c54c401f9332) (w 0x4347de89130f26 0x20c49a85f1058a 0x54206801f1e42 0x11401d898b01de)) (q (w 0x15ac2b28519119a 0x15b44cf86ed0ace 0x7e02990730006 0xa0426580bb1171) (w 0x17c4111846108f6 0x244c05186050b1a 0x75c3c4846b097e 0xc1c7a98c6b039e))))) (q (q (q (q (w 0xcfc162810d137a 0x254c206800d126a 0x400e800b1326 0x159c2b5803b1316) (w 0x159429e855f1e1a 0x1e643c587931372 0x299475a879d108e 0x25143cd87ff0f2a)) (q (w 0x267c00f88e71ac6 0x41cc02980030ada 0x233407780151332 0x38fa000c0450a32) (w 0x19a4051cddd0d86 0xef472b8e1903e6 0x540068f9f134e 0x157c78689550dda))) (q (q (w 0x47de40ad80a6 0x7c47380ad126a 0xc2b2856d133e 0x7402990730076) (w 0x11428c88cd01de 0x27449a40019886 0x1bb446b89a7128a 0x12b408a856d133e)) (q (w 0x3b44c98953083a 0x1e1c04481548007 0x211c79b8a1508ae 0x1e543ce87a714ca) (w 0x32f448984690256 0x4005899312a6 0x239c1ac800301da 0x3f5c29f8cad0abe)))) (q (q (q (w 0x14344ba803b1316 0x2334022907300a6 0xe00a89990a32 0x7e2b6863f145d) (w 0x3b400184b91c3d 0x41cc29f855f11ce 0x14644668053008a 0x26dc2b68a2e8007)) (q (w 0x17c448940b793ba 0xb1418381d70106 0x262c2068f21126a 0x26e402980450076) (w 0x14344ba812b0f26 0x267c0818519119a 0x35c3d081388107 0xe340878f5309c6))) (q (q (w 0x3f5c16289bd013a 0x1e4c4db830b1372 0x29943cd87ff1d6a 0xd1204ec12b0f2a) (w 0x38fc73f88c11db6 0xef44d380fb04f2 0x10340068f9f1cae 0x40c00180450a32)) (q (w 0x239c05dc0530dda 0x251404e8935133e 0xec4c581030106 0x4286897500a6) (w 0x23344c9804520e6 0x544cc89530a32 0xb9c5d787ae817b 0x3ad405e8a15102e)))))) (q (q (q (q (q (w 0x254c2cb8083128a 0x26647eb80011326 0x1e54532898b002a 0x1e74423879b0ffe) (w 0x4ac3c989b70616 0x11401d810320e6 0x25d428c88cd00a6 0x26dc4ee801f0a1a)) (q (w 0x2664839812b0f26 0x25d401d898b002a 0x233402980450a1a 0x2db200fc1030a32) (w 0x20b474088a51ad2 0xf42818a0b1076 0x20e7eb856d0c7e 0x342f88edb08c1))) (q (q (w 0x2ebc48940bd881a 0x12e42b08605017a 0x41cc594858b1172 0x1fdc02980151332) (w 0x1dbc43e40bd9076 0x2ec49a81210086 0x13a407480010fee 0x20c4cf8d63128a)) (q (w 0xc0728e3f09be 0x25d401d898b0206 0x264c83986fb0a1a 0x239c00a899912a6) (w 0x1464466801f01da 0x22e205fc053008a 0x30f42aa860b0432 0x2ff423586051fb6)))) (q (q (q (w 0xc2c2828f17201e 0x400680bf136e 0x139c35d86b501d2 0x20c4cf8d63128a) (w 0xc0728e3f09be 0x25d401d898b0206 0x264c83986fb0a1a 0x239c00a899912a6)) (q (w 0x1464466801f01da 0x24d205fc053008a 0x358c4dc8eb30176 0x18f4399838b11ce) (w 0x137c041899f017e 0x11401d898b01da 0x14344ba8519119a 0x264c83980530df6))) (q (q (w 0x1ad400a899912a6 0x7c0728e3f0d76 0xe2c3ab81030006 0x251405f863d0e66) (w 0x137c041899f1ac6 0x38fc47386b50d76 0xc00f80e501da 0x1bec4c989530206)) (q (w 0x262c00a899920e6 0x233402980450076 0x7e28689750a32 0x251205dc4cb0c09) (w 0x3b2c33d40bf878a 0x130c14c80652006 0x18f40c480bd1172 0x39fc35a87331fda))))) (q (q (q (q (w 0x4bc07280e91c7e 0x254c2068fd70256 0x544cc90730002 0x14344ba803b1316) (w 0x21b441d8793003e 0x14644668045128a 0x2fc1c5855f1e1a 0x1fdc029853d0dda)) (q (w 0x6245c088b8817b 0x43449a86d11fda 0x1bb405f838b017a 0x25d401d80151332) (w 0x25143fb801f0a1a 0x14c28c88cd008a 0x8bc45588b8817b 0x187c7e18b29126a))) (q (q (w 0x2f44cf875f0ada 0x26648398581001a 0x25d401d898b002a 0x146446680450a1a) (w 0x157c4a2883b003e 0x42c64340bd80a6 0x4ac0988baf1702 0x251405e88e701da)) (q (w 0x2334000804512a6 0x266428689750a32 0x2f63c987f7002a 0x2fe6318ef70255) (w 0x24d4790899f0ada 0x264c4a980ed18e6 0x23340008053008a 0x41cc28689750a32)))) (q (q (q (w 0x20ec3c980151332 0x29c1a740c1817a 0x14943028c0b08ce 0x12ec49185610326) (w 0x161c594858b1172 0x358c1ba899f0ada 0x304473855f1e1a 0x264c4a9883b017a)) (q (w 0x266483986fb0016 0x14344ba8053002a 0x2cc72b40bd803e 0x62c0c289350c0a) (w 0xe2c086862f0a7a 0x3a6401e8f250dbe 0x267c2b6863f0f92 0x26642af8d6306ea))) (q (q (w 0x11f40a740b393ba 0x21cc40b867b0a8e 0x210462389a30f56 0x2ff4352834d108e) (w 0x35a43e48c630696 0x3c844cf856d0c7e 0x2cd449a87f30f3e 0x43477b876f000e)) (q (w 0x264c4a9810b020e 0x18fc01e40c18782 0x3c8444840c58ada 0x3b406080c5133e) (w 0x400680b311ce 0x262c00a899920e6 0x233402980450076 0x7c28689750a32))))))) (q (q (q (q (q (q (w 0x2ce05e89dd136e 0xb9c50a8d6d0369 0xa541488a65108e 0x4ac21d87950f3a) (w 0x9e405140c181da 0x269c0568e5701f6 0x1bb4001801f001a 0x30447380c5133e)) (q (w 0x3f5c05e89b70616 0x2514029803b1316 0x428689750166 0x23344c9804520e6) (w 0x544cc89530a32 0x23f439940a38b2e 0x115c5fe82910c2e 0x38fc3b88bfb0d6a))) (q (q (w 0x394074838b03be 0x276418381dd071a 0x2767eb82c5013a 0x1bb404e80a31269) (w 0xc18580c5133e 0x41cc000899312a6 0xec4c580151332 0x26e4286897500a6)) (q (w 0x2cc4a280bd136e 0xe28c88cd008a 0x1662a380591429 0x17c2a180a108ad) (w 0x55c47380591d56 0x4d44c9895301ca 0xd141078cc680b3 0x39fc3618ddd0632)))) (q (q (q (w 0x1b4428c840d1c7e 0xd1418c409d877a 0x129c25689e9197a 0x274656854f0abe) (w 0x38647f6818700b2 0x1bb436889a7077a 0x41cc00580151332 0x14c022803b1316)) (q (w 0x3bdc05980bd003e 0x41c0868935166a 0xc08589530002 0x1464466850d12ea) (w 0x35a456a87fe803f 0x15b402cc63f1692 0x3bdc3b7801f133e 0x2514001810b020e))) (q (q (w 0x254c05e89dd0166 0x266483980011326 0x25d401d898b002a 0x233402980450a1a) (w 0x36e44d140038a32 0x11ac2ad8457013a 0x40c08689351ce2 0x2ff42c5884716aa)) (q (w 0x349c0008d550ee2 0x14c022803b1316 0x1464466899312a6 0x544cc850d12ea) (w 0x7e001856520e6 0x394473855f1c7d 0x140c09580c109be 0x211c3ce801f1fae))))) (q (q (q (q (w 0x264c2cb8bfd0b16 0x35543b880151332 0x262c69389530002 0xc2b280530076) (w 0x2514839850d12ea 0x7e28c88cd008a 0x339c4238ddb00dd 0x45a051c58b02e2)) (q (w 0x124c65e8345215e 0x27407280a30972 0x39c41de855b0c5e 0x40c086841d126a) (w 0x7c270830b0a02 0x10344a28059133e 0x544cc800b1326 0x1dfc3b7877113ba))) (q (q (w 0x254c0008d550ec6 0xec4c589b71a4e 0xc2b28053008a 0x2334839850d12ea) (w 0xedc4ed401f8a32 0x1cec30485790226 0x3c4c1cd40599ac6 0xf435186e9021a)) (q (w 0x267c31f87c91d32 0x29ec2b2899912ea 0x24d201ec3c113ba 0x211c3ce8c7300b2) (w 0xf46b188e718c6 0x1dc459a87ef003e 0x254c4db8d271aaa 0x266483980011326)))) (q (q (q (w 0x11401d898b002a 0x25d428c88cd00a6 0x7e00185650a1a 0xf647380ed017d) (w 0x1144c989531ac6 0x20ec3c9800100a6 0x25d400a8999003e 0x159428c88cd0a1a)) (q (w 0x39c202cd0730006 0x22e424b88e70ac2 0x2764a285651652 0x15845b685250c09) (w 0xf4051c6fb0292 0x2744898cbd0956 0x2c4c9895300b2 0x1fdc02980450002))) (q (q (w 0x22e474085870f26 0x162c25d84b91652 0x1464466801f1076 0xc2b2850d12ea) (w 0x683980151332 0x28c56581011c7d 0x348425580110012 0x2012004c53f0a32)) (q (w 0xd3c0258bcf0ebe 0x2ac06482810206 0x28c0c48c410106 0x2ff447384e11e1a) (w 0x32f4489805d18c6 0x44cf84850012 0x14fc45c84b90976 0x161c7408b290b16)))))) (q (q (q (q (q (w 0x7c3c9883b10da 0xec4c580030aca 0x14c37d850d12ea 0x2c02290730b02) (w 0x26644a988cd1326 0x600a8519081a 0xbea001c3250b49 0x157468140098386)) (q (w 0x4636385d28017 0x18200fc04f1d2d 0x12642f0403b8162 0x116378836c807b) (w 0x1b7c3518d2f0e21 0x16605c83ca8097 0x3ada04ec7850491 0x247438740a38a86))) (q (q (w 0x4a056c6ed0cce 0x166c012860f0ee2 0x209461440138b3a 0x1c3460c870e804b) (w 0x2f7c3b781948163 0x29ec4ee89cc8167 0x25dc57640b98c7e 0x3bc0358730817b)) (q (w 0x1f0c3dc80b2817f 0xdda060c8010f3a 0x8dc01a860520ea 0x40dc6b98da1045e) (w 0x1b1c376801b15fa 0x182c5b340358e6a 0x44c31e856513d6 0x212c08f864c818f)))) (q (q (q (w 0x35e421836e81a7 0xbf206cc22515d9 0x6fc57640db85b2 0x37e5bf819c81bb) (w 0x41644748d4912d9 0x3d635e82f681e3 0xe9411e8bb107d5 0x43e00089868203)) (q (w 0x1452088c00112cd 0x152438141178e82 0x4761108aec8237 0x276208fca9315d9) (w 0x394c0bd41219d1e 0x17dc57641278afa 0x3e00c800e8267 0x1b5a00cc73b147d))) (q (q (w 0x6345dd41398da2 0x5060c48270827b 0x29520a1c8ed0475 0xb3c4ab41458326) (w 0x53600d8c808297 0x1baa0a7c5ff1341 0xe4c4eb415187ea 0x56e1fa8de282af)) (q (w 0xac20aec08b1ca1 0x5c07941638316 0x3ce00d85d8802f 0x49a06bc8ed01ad) (w 0xecc05a412781f6 0x5a62a0827a816b 0xf820bdc6e11889 0x63446f418187c6))))) (q (q (q (q (w 0x5c626181708307 0x2c6a0c2c7370d31 0xd5407a418787be 0x2bb207ac6bd0e4a) (w 0xaac57641918bea 0x67e1568aec833b 0x2bb20d0c2af15d9 0x6dc57641a78372)) (q (w 0x6de14f8aec836b 0x2bb20dcc2b715d9 0x17bc57641bf8572 0x7162ef8aec8387) (w 0x2bb20e3c5e515d9 0xce457641d3865e 0x7ce1938aec83cb 0x2bb20fbc33315d9))) (q (q (w 0xa8c57641fd8576 0x8661508aec842f 0x2bb2040c08115d9 0x1c4576407980f2) (w 0x1de03b8aec80e3 0x2bb20dec1bd15d9 0x79c57642218646 0x7a60f48aec83cf)) (q (w 0x2bb20f5c1eb15d9 0x7bc57641f183e2 0x6ee0dd8aec83df 0x2bb20e0c1c115d9) (w 0x83c576407f80fe 0x8461088aec841f 0x2bb20f6c1ed15d9 0x874576402f805e)))) (q (q (q (w 0x86e10d8aec843b 0x2bb2111c22315d9 0x8040fd421f843e 0x72e10081ca83f7) (w 0xd0a0e4c2010391 0x8042fd42258402 0x8a610085f8844f 0xd0211bc2010689)) (q (w 0x80419e423b8402 0x90e37c87ba8403 0x3462124c1bf0445 0x7cc18a424b8d9e) (w 0xfc2129c1ef04a3 0x434212bc1bf03e6 0x1b1c716425b9a2e 0x1e5428e80b284d7))) (q (q (w 0x151447b42718ff2 0x1dc43e98929053a 0x3bc0748d31166a 0xf14131809b20ba) (w 0x9e6740900e8137 0x3bc096802305c5 0x9260f9824884f7 0x4746fd81a71f19)) (q (w 0x1e4068427d83e6 0x119a144c08d033e 0xc54390829d83da 0xa7e0e986cd215e) (w 0xa8646688d311cd 0xa8e1df866101e5 0x2322153c1f707d5 0x8f2155c01b0a36)))))))) (q (q (q (q (q (q (q (w 0x29e2156c1a1042e 0x2d7a157c8a510ba 0x2ef2158c1ef03e6 0x341a018c0330062) (w 0xcc406d42b78432 0xae651b84fa81b7 0xc6c1c586c10e39 0x7bc2e88103062a)) (q (w 0xaee4ee89b70da6 0x1372166c7f9175d 0x139216fc42b03e2 0xb5413e42e3821a) (w 0x6740db81cd047a 0x71c0f78223023a 0x9f614a8cfa839b 0xc54174c1e70479))) (q (q (w 0xbb646c83b505aa 0xa72177c1a101b1 0xa7650e8a1905ae 0xbc60f781c50445) (w 0x3bec179c78f1e45 0x140a18fc60d19b2 0x3782191c505093a 0x64413543278322)) (q (w 0xc5c126821c8653 0x140748844865f 0x1ac0d58738800b 0x2e46468ac48667) (w 0x3c1c1e187f713ba 0x2ca05cc63f052a 0x1f74532879b0ff2 0xccc3b780b91e6e)))) (q (q (q (w 0x15b469340b9852a 0xce60d3821e8667 0x1dc09981ed0491 0x4cc32982de867b) (w 0x7140f58fb8867f 0x72601f81c88683 0x6ec048819f04b9 0x18c40dd85aa84bb)) (q (w 0xde40da83828377 0x42ac22b43438442 0xd1e294887a868b 0x33c04980a70c09) (w 0x2ac30240a79e7a 0x6740db896c8693 0xd2e1d8818b07d2 0x9721a6c1cf0435))) (q (q (w 0x6d4177425d8c62 0xd360d2834c85df 0xc4e189824d0435 0xd2a10fc1b9043d) (w 0x18121a5c2d903ee 0x196c6c7851f0af2 0x1d0c6e88bb3070a 0x119a1a7c2d917ee)) (q (w 0x3421aac07700fe 0x2460c48091033e 0x1b3c1a086b91ced 0x85c0f5822286af) (w 0x86413f435d838a 0x19840f583bf0152 0xd7e2b28fec84ff 0x3e607c8bd505f5))))) (q (q (q (q (w 0x30d2004c1090011 0x1bd41d041098a8a 0xa945fc817706c2 0x3260c58cbb0192) (w 0x12fc5fe8eb91801 0xb2c17941778976 0x41ba152c309060e 0x1e423342cb8ad6)) (q (w 0x153c302407180e2 0x25740e0888085e7 0xdb642a87b086d7 0x5345268341162d) (w 0x34520a6c00d0ca6 0xd240674341838a 0x7f4067c1891b96 0xdbe26686048693))) (q (q (w 0xba21b9c1e717cd 0xc6418a823f05aa 0x20045aa8eb485d3 0x29943ff868086ef) (w 0x12821bcc7950f36 0x211c42f88a71912 0x32dc1a488b886ff 0x20045a44349997e)) (q (w 0x2db42a6837f101e 0xe162878c1e86ff 0x20043ce8b550e09 0xa440148ee6873f) (w 0x7745708db7071a 0x1fac5aa83c50796 0x1b72014c2c51002 0xba478341dd8386)))) (q (q (q (w 0xc62174c00d0716 0x347be823d05aa 0x6b447f8af08743 0x7242d443a592ba) (w 0x188c69286b91b62 0x9720e4c7470bce 0x227c5e6425d86fa 0x2e6429043af90ae)) (q (w 0xe821dbce250767 0x42bc18a81bb03ce 0xcac1d389708377 0x1af43788631047a) (w 0x343a5870f0e26 0x40f400f82ae874f 0xf0e00687a4803f 0x1ba43088263003d))) (q (q (w 0x19f46e4883b1446 0x18fc2c58a0f16ce 0x22c03c8182803f 0x1e6006818b1816) (w 0x46c4b3860d021d 0x3b46db8b551132 0x60e25f8a4a821f 0x7cc18a837307d5)) (q (w 0x2a7c6db4373801a 0xce603f83388793 0x211c2c3803d0b19 0x1e6c3ce89bf0ffe) (w 0x12f42c4403d8f2a 0x32cc1d4823a879b 0x29121e7c00d121e 0xf3e00683cf031a)))))) (q (q (q (q (q (w 0xeb211ec00d0479 0x3449043ad801a 0xda6006836887a3 0x2eca1eac00d0db5) (w 0x341b043d7801a 0xed600683b486c3 0x1c9a1eec00d17cd 0x345fa43e1801a)) (q (w 0xf960068bea87c7 0x2fe21f3c00d14c5 0x3443043f1801a 0xffe006845e87eb) (w 0x20fa200c00d13a9 0x346704405801a 0x103600688828817 0x35c2208c00d1ae9))) (q (q (w 0x344744417801a 0x10ae0068902884f 0x3df221cc00d129d 0x344b6443d801a) (w 0xd8e0068362887f 0x3d92224c00d2041 0x34443444b801a 0x1176006905e889b)) (q (w 0x404a22fc00d2069 0x342aa4461801a 0x11ee0068da288d3 0xa23ec00d0c8d) (w 0x341194003801a 0x51600681448467 0x2b02240c00d0df1 0x341264483801a)))) (q (q (q (w 0x52e006814a849b 0x2a72242c00d14c1 0x340c0448b801a 0x12360068a828303) (w 0x61a0b1c00d02c5 0x3439f4187801a 0x63e006818e891f 0x420c2c00d0309)) (q (w 0x341214011801a 0x124e0068ca28487 0x45a07ac00d01e9 0x340804117801a) (w 0x3c600680f08203 0xd2a24bc00d1215 0x341a7434b801a 0xc4e0068312869f))) (q (q (w 0xab20e6c00d0399 0x3419742ad801a 0xbb600682ec865f 0xfb2006c00d0191) (w 0xf440c5819d075a 0x6ee21e81ba8193 0xfb60f2874103b9 0x74c49c80d5124d)) (q (w 0x126600d895f03ca 0x36610e81ff01b1 0x148a0d0c1a10671 0x21a0ffc3850b02) (w 0x30e423b888d01de 0x3bda043c60d0dc2 0x1e4c424812b171e 0x20c449a81f315f6))))) (q (q (q (q (w 0x3b42a3854308ae 0x25d42b6899312a6 0x26ba19cc591070a 0x2db4491847908ea) (w 0x73c1d4825088ef 0x121c5e489350206 0x204c4148859058a 0x14a4632889f1142)) (q (w 0x25d44cf863f0dce 0x11da128c591070a 0x25f44c989530672 0xce62c8863f123e) (w 0xabc352882d1345 0x121e2b6841f004a 0x25f424382510671 0xe144ba899f123e))) (q (q (w 0x32d2128c001130e 0x1e4c53289dd174a 0x274440b84db0f2a 0x15b423b80ed0a8e) (w 0x227c21187508673 0x11443738c65004a 0x164424382510672 0x25f431f89870ada)) (q (w 0xafc48f898b0002 0x23344c98953133a 0x25141c28975133e 0xb245c7877084a3) (w 0x108c5fe879d135a 0x16446b788a7113e 0x254c4c587c9004a 0x15042b686e11326)))) (q (q (q (w 0x18341c28975133e 0x20ec5948cb68673 0x15b40f982bb039a 0xe144ba899f0002) (w 0xaec04389348577 0x44c383390b66 0x267c1c289750ada 0x7842dc40879332)) (q (w 0x13d44468a7b0e3e 0x14a15dc8170f6a 0x11bc4d743398df6 0xb5c188446f88ea) (w 0x7bc0e6807f1ab2 0x21c839431183e6 0x26644b38251128a 0x21fc4c34087919a))) (q (q (w 0x259c12880870672 0x20d42a540879332 0xce623c846e84a3 0x946293856d04a1) (w 0x11dc3e580ed2199 0x343c74b446f8672 0x204c42c82c71792 0x227c45084231002)) (q (w 0x14a46328025114e 0x94402b846f0dce 0x18fc2c88339048e 0xabc352901a893b) (w 0x107c2b984a1804a 0xb24009820c8947 0x227c0ec87c3135a 0x1b9c6328239114e))))))) (q (q (q (q (q (q (w 0x12742378295035a 0x91c19c84a304a2 0x259c00089870b22 0x267415f898b0c7e) (w 0xe144ba899312a6 0xaea0ecc99f119a 0x18fc2c88c650672 0x25d44c989531316)) (q (w 0x277430686e1070a 0x8364cf8c39111a 0x71c0f7891720e5 0x5ec49a820d0473) (w 0x20043f589dd1b86 0x21fc61c8899111a 0x267c37d8053130e 0x23344b3838512ea))) (q (q (w 0x5ee4cc808703b2 0x21544c3805312cd 0x15cc680889f137e 0x1bec370817b0c8a) (w 0x267c4cc808703b2 0xb82043c38512ea 0x16ec0628c750faa 0x31d4170417b821a)) (q (w 0x2bec7d687d50666 0x24d41cd81f304ce 0x34ec35386e902f6 0x25f42b689530f92) (w 0xe144ba8945123e 0x2cd40d982e682f7 0x20a41998d5518ea 0x15b445388a116aa)))) (q (q (q (w 0x1f5453d8f1283b3 0x1ba45db8ee50736 0x1f2469d817b0d4e 0x25f42b6895303b2) (w 0x16441c28975123e 0x205c3e384570fe2 0x261c243899312a6 0x247c4be89670002)) (q (w 0x2af20bdc38512ea 0x2832106c4bf10ee 0x15b44cc863f0dce 0x8340bd891f12fa) (w 0x259c2b68001130e 0x21c466891f12fa 0x267415f898b0c7e 0x267c4cc838512ea))) (q (q (w 0x1c7c63a8b0c82f7 0x2e0438c87f70d4e 0x41ca128c63f0532 0x31d482e42bb8ada) (w 0x21cc2628d2704c2 0x228c0ec8b551052 0x34ec5f188a71142 0x208478382510576)) (q (w 0x205c3e287cb08ae 0x261c123899312a6 0x25d44cf863f0002 0x44c384a3070a) (w 0x7661c28975133e 0x261c15d820d20e5 0x18fc46681d90002 0x25d415f898b133e))))) (q (q (q (q (w 0x26740438967070a 0x30520ecc17b1332 0xb1c3a88e97072a 0x945e488130846) (w 0x44c38591048e 0x22844b3880110b2 0x319402b88a7113e 0x1144373857109c2)) (q (w 0x262c31f817b03b2 0x23344c9899d057e 0xe144ba899f1332 0x25d470b9072804b) (w 0xc4449a4057870a 0x1df444688cd00ae 0x1b8437d8053130e 0x261c43f81c7133e))) (q (q (w 0x266404386fb00a6 0x25144b3898b004a 0xb6016815080af 0x278c61b8d7b1962) (w 0x14c4c3860d0b22 0x15cc37086fb1326 0x224c4ee884d1e02 0x5ee1c28975111a)) (q (w 0x7665928053130d 0x15c4b386fb02f6 0x26644cf8087004a 0x227c4df81d8841b) (w 0x15c4b3820d18ca 0x1bec043838512ea 0x15e4cc899f004a 0x14c4c3887f0471)))) (q (q (q (w 0x76637d838512ea 0x7644c58c6502f5 0x27746e1893512ce 0x2c0c44c888d0fd6) (w 0x267c043802500ae 0x2664466838512ea 0xf244138d2c804b 0xc1a02bc10d1722)) (q (w 0x1f2c75c8265009e 0x21e16285450b06 0x1fac183819b1d65 0xb14381887f1132) (w 0x434043860d021a 0x3bea043c56b0ace 0x193c1ce867713c2 0x9941838eb304ce))) (q (q (w 0x1f143e587f110ca 0xb142a285830f8e 0x15ac2b3860d021a 0x22e465b821e82f7) (w 0x288c1839003039e 0x225c0e381a50fd6 0x1c0c43f8ae11132 0x25d449a810d058a)) (q (w 0x38f40cdc60d070a 0x264c4a9808702f6 0x24d4086898b0e2a 0x25141c289750c1a) (w 0x1240278e44810f 0x21c4cc40499d72 0x15041628048810f 0x99c18f40498a8a)))))) (q (q (q (q (q (w 0x26fc7628e1302f7 0x21e4437886d16aa 0x183479a804883b3 0x1c5449a81d9021a) (w 0x1264c9838512ea 0x2d544df817b1d65 0x141c41788270fd6 0x1c544c98049163a)) (q (w 0xe144ba8935021a 0x1c0c508819a8093 0x261c04380490c1a 0x262c4a2899900a6) (w 0x9446690d7133a 0x25d44c582bf12ce 0x2047824049870a 0x174548818d0372))) (q (q (w 0x2ff43ce87ab1172 0x270444c84b90986 0x264c4a980ed0236 0x732043c38512ea) (w 0xac416b81f306aa 0x94029898710fe 0xafc4ce8967128a 0xe144ba80491316)) (q (w 0x207c47340499332 0xb144a2899d1ac6 0x46e1c28975021a 0x15ac22b8c750fc9) (w 0x16ec2a28541021a 0x115c32089ae82f7 0x3a463a908b17fa 0x15042a285bb1f2a)))) (q (q (q (w 0x261c83985910c1a 0x26644c9895300a6 0x25d4024811b0df6 0x23340128967070a) (w 0x1bc6f584428337 0x73675587831006 0x7342358c7d10cd 0x400c03188b90372)) (q (w 0x10cc3cd8a23025a 0xb144a2899312a6 0x4b61c28975021a 0x4b463a8bfd1381) (w 0x18344c989530ace 0x16ec08684e50b22 0x14c4c3838512ea 0x239c4a2818b0df6))) (q (q (w 0x350c4e1412d821e 0x350c4e241cd8986 0x1b8c2708614841b 0x73414d8bfd18ba) (w 0x31d4698880b0fa6 0x4b40ec805701de 0x1c544c989531306 0x13942c8860d058a)) (q (w 0x261c0d885bb021a 0x43c47386fb00a6 0x41cc1c289750236 0x944b380491332) (w 0x22e202bc19b119a 0x12445b384c314ce 0x18f470c82730c16 0x222c841897d0aca))))) (q (q (q (q (w 0x396c33389db0002 0x284c376891f1e42 0xeac38a8999133a 0x30da087c6d1128a) (w 0x1e544d6850902a2 0x13d208dc60d0256 0x190c76e88950dca 0x183462f89af109e)) (q (w 0x1e54553412d8b22 0x56c0a88deb0a12 0x66e30681b1025a 0x66a0e6cef50ba9) (w 0x15ac2c18eab1006 0x14c4c3899312a6 0x15044cc89750df6 0x24d429f810f0a8a))) (q (q (w 0x259c02485b300ae 0x7661c288cd004a 0x264c10fcfd70235 0xe144ba85450a82) (w 0x3b744df8efa8473 0x403c2838d6b104e 0x254c11c80ef01d2 0x15042c8860d1326)) (q (w 0xe144ba81b10a8a 0x103c07d8a728473 0x40c0f9829d0a5e 0x251411c824790fe) (w 0x1bec02989870a7e 0x1524473838512ea 0x14fc087899903b2 0x1242d98057126a)))) (q (q (q (w 0x14e466802512ce 0x56c02a885118bd 0x3f5c306821f01d2 0x259c029907280ab) (w 0x43c3048cac80a7 0x46a087c945133a 0x25d42b585671326 0x387a08dc999070a)) (q (w 0x46e4cc811b097e 0x119c28e80791171 0x4b402187950986 0x3aac0ad8b3507fa) (w 0x15ac2b3899312a6 0x26641c289750362 0x27020ecc0e901de 0x3210fc4bf0c1a))) (q (q (w 0x132c2ed807b0116 0x87c0ec400d814a 0x21c47380e30236 0x159c00089870c1a) (w 0x2961c289751332 0x360c583ab0019 0x387c10f815b0259 0x27cc00688b90986)) (q (w 0x16cc4c98953014a 0x21c473856b0aca 0x25d40d885670c1a 0x26640008987070a) (w 0x215c36f8940801b 0x40c27f8ad71fda 0x15942c886d10b66 0x21c473818b001a))))))))) (q (q (q (q (q (q (q (q (w 0x14c4a283ab0ace 0x15c49a810f0c1a 0x261c01280490b66 0x25d446689670002) (w 0x832006c999070a 0x25d400089870c1a 0x21a052c999070a 0x91c4c340878d5e)) (q (w 0xe144ba89450002 0x1b7c26189c28237 0x27cc2ed85cf1172 0x21c473818b0236) (w 0x25141d580a50206 0x16cc087860d0da2 0x344cc8001130e 0x12402b893500a6))) (q (q (w 0x41cc4b388cd004a 0x8fc1f1400d92ce 0x15942b582a31496 0x4212024c6cf0b02) (w 0x219c16d84d10812 0x5c445c85770312 0x254c29f85450092 0xe144cc89751326)) (q (w 0x26742c083c10ec2 0x12fc02440539306 0x18340298d451382 0x3944b38001130e) (w 0x114c6c087e50722 0x26743b08b890542 0x26644c98953057e 0x342c083c1004a)))) (q (q (q (w 0x25d44668935021a 0x3a474a4053870a 0x4ac13d812f1a6e 0x26b43ce8b5510de) (w 0x11e423a8c5f10a6 0xc2a02bc4e5058a 0x2db429585291032 0x16442dd82c500ae)) (q (w 0x329202bc10d11a6 0x163469c88471d2a 0x31d422b8bfd0c1e 0x35fc3f280ef01d2) (w 0x44c384e500ae 0x264c4a985bb03fe 0x434029898b1fae 0x23344cc800d126a))) (q (q (w 0x366a02bc38512ea 0x217c07780e912f6 0xa43f2882f108e 0x434029898b00ae) (w 0x26644c98953126a 0x2334006838512ea 0x219c79481cc80a7 0x1cb432f86b90d76)) (q (w 0x15941de898301e6 0x23a02bc6d10b02 0x219c23382db09a2 0x38c2bb8f390312) (w 0x22e479c8ef51306 0x1524473805702e2 0x1d8402980250a7e 0x21fc0e385810782))))) (q (q (q (q (w 0xafc4ce8001130e 0x2664006838512ea 0x310202bc98b03fe 0xf2c473828101c6) (w 0x226445c8801073e 0x270438184b90986 0x21fc30681ef00ae 0x26740ff8001130e)) (q (w 0x25d44cc898b057e 0x1b44466800d070a 0x4aa02bc02500a6 0xb1c1a240878ce6) (w 0x11dc07688110876 0x343c82e408f8672 0x299453d871f0ffe 0x4ac3ca87930f36))) (q (q (w 0x103c4168f2e814b 0x157c4f7846710ba 0x31d4473900f0086 0x39407780ed01d2) (w 0x264c4a98457014a 0x44c3838512ea 0x12fc69e8abc8087 0x269c31e808f0086)) (q (w 0x264c4a985650ace 0x1bb439089870b22 0x259c0008595133a 0x26647eb86d10b66) (w 0xf2a021c38512ea 0xb742c58d7b0cea 0x26b4409883b0256 0x209c4db88010f3a)))) (q (q (q (w 0x14ac294830b105e 0x22b47eb859116da 0x1e745aa827a811f 0x13842718847201e) (w 0x45450585870d5a 0x34dc74a408f811e 0x2dc409789f11aaa 0x1e743e189b710e6)) (q (w 0x20ec42085b50846 0x3a045b38b47108e 0x10c047860f097e 0xe144ba899312a6) (w 0x259c00089871332 0x2e3c55e8fc68087 0x29ec3ce89ad10da 0x2b5c31e885f10ae))) (q (q (w 0x16442b284ff134e 0xef4083810b0206 0xb9c6d38012811f 0x115c77b81b310ea) (w 0x4e083810b16da 0x29605084bb1491 0x4e5b680ed0025 0x29ec6878b8f1d11)) (q (w 0x1e741bb89ad1026 0x211c41e883b1002 0x1ec0be40f38b22 0x24c77a846702be) (w 0x176c7f688670282 0x2ca425c88b90312 0x3db2087c9990b16 0x204c627811585ba)))))) (q (q (q (q (q (w 0x43c41e80f3135a 0x14ac294854311ce 0x254c29f80130a4a 0x44c385911326) (w 0x42c081899d0dda 0x26642d980a5020e 0x2f22009c38512ea 0x33542cc81e10ce2)) (q (w 0x202c3db84071072 0x343c5c78ef70ede 0x20043ce89ad14f6 0x161c423883d1076) (w 0x16444cc89530026 0x41c0858001130e 0x2d9a009c38512ea 0x183c25f8e71012e))) (q (q (w 0xef4047801308d6 0x267437687210086 0xe144ba899312a6 0x261c4cc86d105fe) (w 0x16cc4b380010b2a 0x1c7c002809e8027 0x223444b826716aa 0x1bfc463896f1132)) (q (w 0x1cb439786df0c7a 0x264c4a98565077a 0x18341c289750da2 0x1672781b30362) (w 0x146a2854500a9 0x18340b4899312a6 0x56a002c38512ea 0x31dc03e80a10a8a)))) (q (q (q (w 0x2ff441e883b1382 0x6cc0028ef71b36 0x1834727876102d2 0x44c380130df6) (w 0x26644c9895312ce 0xe144ba85810782 0x94466805300ae 0xf2a000d0d7001a)) (q (w 0x36941b940058ef6 0xd841f4400d837e 0x5fc05a40138316 0xea415e840b027e) (w 0x22444ba40258316 0x5e45fd4043870a 0x1f543f582c904f6 0x229c44f888d0f26))) (q (q (w 0x22141cb8e35016e 0x2cf44cf863d0dc2 0xd841b8844b04be 0x44c9895307de) (w 0x233449a810d058a 0x261c2c8838512ea 0x20b46934053933a 0x1f345fd876f0fd2)) (q (w 0x2bd444687d502f2 0x1b8416280ef01d2 0x22141cb83990ada 0x254c3a1899f1f2a) (w 0x24d41c289751326 0xf0c4ce898b119a 0x22144cf40558002 0x154029838b0762))))) (q (q (q (q (w 0x239c1e1818b133a 0xe144ba80150086 0x4cc4c588cd126a 0x44a281bf12ce) (w 0x10c27289868087 0x4344b38001002a 0xe144ba88cd126a 0x10e4b390731316)) (q (w 0xfbc4cf838b1109 0x26742458187185e 0x135462040538316 0xe147ca897480ab) (w 0xd8202bc935119a 0x32dc26a877520b2 0x1dbc7bb88b90692 0x1f3402b80e501d2))) (q (q (w 0x1e4c3ea827b02f2 0xe641cb8e17111a 0x1d0c4cf86e1110a 0x264c4a981bf00a6) (w 0x5464d810d058a 0x20c4473818b0002 0x233415f899d126a 0x3b92029c38512ea)) (q (w 0x1d0c4cf8e170faa 0x261c029823b0916 0xb1441888e7002a 0x464d88cd126a) (w 0x10c839838512ea 0x922021c967128a 0x3e7c029c1e700fe 0x25141d4800d07ba)))) (q (q (q (w 0x5cc1f1400d8266 0x368443382b305da 0x332c4cf87450da2 0x344ce83870a92) (w 0xe144ba825707d6 0x7cc0df81330752 0x3852006c8e7128a 0x267c4ce80578ada)) (q (w 0x239c00687430e9e 0x10c4b389450002 0x119a006c38512ea 0x34071801300a6) (w 0x7cc0df81330752 0x259c4a28001067a 0x1b4398400d8086 0x3b4029c1ad0027))) (q (q (w 0xf3c031873080fb 0x1f445c408f89aa 0x6b4000899d011e 0x2a4203ec8cd01da) (w 0x1b46bd84db013a 0x2fc427879b0f52 0x39843ed87dd0e62 0x23e0d6890901da)) (q (w 0x23c4ce8da500f9 0x23341c2897512a6 0x262c4b389450002 0x135434e407d801a) (w 0x389431e860b1172 0x213c3cd8e351af6 0x1f543ed87dd13ba 0x25d4466800105ce))))))) (q (q (q (q (q (q (w 0x115a047c1ad070a 0x26cc20d8ef70c92 0x1b44e386af201e 0x25e2b686e1035a) (w 0x25c02ac0551171 0x254c04780ef01d2 0x25d400088cd1326 0x40c11a408f870a)) (q (w 0x22e435b806d004a 0xa0415e840b07b6 0x394009409d8752 0x10246208e4b1172) (w 0x39c439589f3197e 0x196c3a286d11b42 0x23c1b0899f1b1e 0xea4245809d07de))) (q (q (w 0x544c381ad119a 0xf0c4ce80e30316 0x3bc04b408f8002 0x4e0d689090026) (w 0x22e426a82bd1881 0x23c3a1899f0026 0x239c1e180e3133a 0x254c00a898700fa)) (q (w 0x251400088cd1326 0x25d44c5804312ce 0x3e7a006c00d070a 0x7cc12982f100fe) (w 0xda009c3a9037e 0x3ac47cf8d911ca6 0xfbc2058025027e 0x326c1d4848b030e)))) (q (q (q (w 0xde00a818b0da6 0x195432b905b0479 0x32fc09f863b0d36 0x326c3ba816102ce) (w 0x272c187407d802a 0xf7c1b0865703ea 0x23e29f8cca80ff 0x62c02980e500fa)) (q (w 0x1fc00a89870026 0x15b471088e7006e 0x2674119899f0dc2 0xe144ba88cd057e) (w 0x10c00689671936 0x38c02a8001128a 0x1b842b68e2111ce 0x259c64d8233133e))) (q (q (w 0x267400089450086 0xe144ba800d057e 0x40c036906880a7 0x22e409f8eb10b8e) (w 0xaf4205868d004a 0xea401b807f00a6 0x15b471088e70da6 0x326c119899f0dc2)) (q (w 0x25d446682bf133a 0x10c0068013070a 0x41cc000894512ce 0x36f40a7400d92ce) (w 0x1e4c58089dd016e 0x9639b8df88027 0x39c42494037933e 0x151401e40439a0a))))) (q (q (q (q (w 0x2e247a9812f0f96 0x264c4a98935021a 0x34466838512ea 0xef452685c880a7) (w 0x8f411f805303de 0x159c2b583570186 0xafc4ce81c50aca 0x4329838512ea)) (q (w 0xf4098407f8d9e 0xbaa04bc0ed0a92 0x24d4029810d0516 0x15ac2b3800d119a) (w 0x3baa029c38512ea 0xaec4b3409d871e 0x112204fc38512ea 0x314c44840a183de))) (q (q (w 0x23341c289750e6e 0x267c47385650002 0x11cc3d640b5813e 0x1fe45488e3900b2) (w 0x84c5c887a91446 0x159c2b58549012e 0x267486b809781da 0x264c4a988e7016a)) (q (w 0x4336838512ea 0x267a05ac8cd001a 0x26742af82bb0926 0xde2079c56512ea) (w 0x2b22087c03d0a8a 0x2cd47558545174e 0x2cfc242411b80d2 0x46c45c81891882)))) (q (q (q (w 0x4ac081810b020e 0x24d4071810f0262 0x15944c989531f2a 0x260c65f856b0ace) (w 0x267c46680f3001a 0xe144ba80b5013e 0x109208dc00112ce 0x1f2c807828710d2)) (q (w 0x29ec3ff85450796 0x16443c9879b007a 0x5062a284c0825b 0x4bc77b814f88ae) (w 0xd2403f898b025a 0x159c336899312a6 0x27c4cf89830ad6 0x3400a898712ea))) (q (q (w 0x259c1c280b501e6 0x46c07480ef0002 0x21ac1e5407f919a 0x29943ff85451dd2) (w 0xf63ca879b007a 0x1af44338659134d 0x40c22b8a1d08d6 0x14c01e812f00ba)) (q (w 0x254c03f8237035a 0x159c2b283c11326 0x27c4cf89830ad6 0x3400a898712ea) (w 0x23341c280b501e6 0x53a01ec00112ce 0x357a029c06518ea 0xf2c22b87f90a8a)))))) (q (q (q (q (q (w 0x19c0d6828118ea 0x14c45c8349019e 0x32fc08d803d00c6 0x15ac00a8983130e) (w 0x25d44c989530ace 0x259c05a80f3119a 0x267c00683850002 0xf64b39073013e)) (q (w 0x3a04501856902b1 0x299451187f90b16 0xe3c82e87d50fba 0x261c01b9061072a) (w 0x19b44c98953002a 0x42c07689670002 0xf44568831126a 0xe144ba800d11ce))) (q (q (w 0x2e9c66f4037919a 0xdc4ce80658a92 0x233447380ed007a 0x14941a44037a1ae) (w 0x280c059805916da 0x4c42c58e810b0e 0x29943cd8a230ff2 0xe5482e87d50fba)) (q (w 0x254c41990610216 0x261c01b81491326 0x27440008967002a 0xe144ba88cd001a) (w 0x7f4620407f807a 0x43449a409f89aa 0x267c503845d1066 0xf4466800100fe)))) (q (q (q (w 0xe144ce855f12ea 0x1fe4b39073006e 0x34045018f1d07e5 0x2d544ee8a231132) (w 0x271c82e87d50fba 0x5bc3708395071e 0x19b44c98953133e 0xf4419810b0d5e)) (q (w 0x544c3838512ea 0x259c466807f001a 0x12f408740b38002 0x2d63578ce70262) (w 0x211c795809b0795 0x1e7453289bf0ffe 0x371a04dc7950f36 0x39944e387f7201e))) (q (q (w 0xb846eb86a70d5a 0x42c04d81070d5e 0x1642c5409b9066 0x1f745328a230ff2) (w 0x19b404d898a81e7 0x2d40798f2b00d2 0x260c1a489531326 0xe144ba80370166)) (q (w 0x1fc00a8987007a 0x340008967119a 0xb0c0f78ddc80d3 0x2d407982e100d2) (w 0x44c989530692 0x40c7ca893512ce 0x20cc01b80b31306 0x25d4006807f007a))))) (q (q (q (q (w 0x3102034c8cd070a 0x287445c82d5090a 0x32fc0348237076e 0x40c07180b31306) (w 0x25d47ca8833126a 0x23341e08001070a 0x3401b803d12ce 0x3a0a034c96720e6)) (q (w 0x26dc4238c750616 0x1e4c3ce8b010846 0x16203fc12f1366 0x2d1c41780599002) (w 0x113c26f841d0a06 0xea04dc06309f6 0xda43ba403b8852 0x10dc0308175015e))) (q (q (w 0x7b401d88670a7a 0x102420784671f3e 0x26c1a4403b81c6 0xec27d84e7197e) (w 0x264c4a9807f00c6 0x1a42af80e5007a 0x262c30f8935006e 0x267c1c28975057e)) (q (w 0x409988cd001a 0x4541a3403b92ce 0x162c2c38a9b18ba 0x1ffc74589ad1446) (w 0x164407487f70ff2 0x3bc77b880b0216 0x96c140805480c3 0x42c3b780610796)))) (q (q (q (w 0xf44c989530076 0x544c380e901de 0xdc071800112ce 0xafc4c5861f126a) (w 0x344cf838512ea 0x2bc201dc8cd00d2 0x214c1998e81189e 0x6b4060882f108e)) (q (w 0x262c01d805581d2 0xf44c98953057e 0x259c0348015130e 0xe144ba899f0002) (w 0x96a01dc00d119a 0x3ddc48b876f0fee 0x254c4c5801303de 0x4e6d789351326))) (q (q (w 0x1fc5a384bd00a5 0x264c4a98013201e 0x1abc07480ef0cda 0x25d44cf86e1138e) (w 0x261c01e800d070a 0x26744668069002a 0x259c00081330076 0x115c745825a8027)) (q (w 0x4c0858ef70ede 0x264c4a9809f1172 0x271c35780e901de 0x544c3803d0dc2) (w 0xdc071800112ce 0xec4ce8daf126a 0xe144ba800d133e 0x1472009c8cd00d2)))))))) (q (q (q (q (w 0x3c1c525876f1602 0xe541c7801319ee 0x1b840b786af138e 0x264c4a9803b133a) (w 0x3a4077803d001a 0x23340348015130e 0x25d44cf800112ce 0x4e4b39073070a)) (q (w 0xdc000855f0085 0x92c4c5403b8026 0x102420e841f1cfe 0x125425e8867168e) (w 0x3b140f789348087 0x1074027898b1bfe 0x26cc63a8793025a 0x10c0298457025e))) (q (q (w 0x254c6a2853f0a8a 0x3bc072866d1326 0xf4357871501d2 0x544c3838512ea) (w 0x4cc006803b133a 0x1a44c189670692 0x401b8013119a 0x7bc0d089548087)) (q (w 0x13e099833f0142 0x115c4d386df138d 0x39c443384950cb2 0x20ea029c99312a6) (w 0x403c25e858b009a 0x262c029846b08ae 0x34c407187b3009e 0x4340858ef7126a)))) (q (q (q (w 0x254c1a480430206 0x1abc07480ef1326 0x261c1c28975007a 0x26740008967002a) (w 0x233403489830076 0x2d0a021c013006e 0x33a026c5211732 0x383c54380630502)) (q (w 0x424c1c0404f858a 0x310415482b50742 0x13c49a86d101c6 0x260c65f80e50312) (w 0xf0411b8013006e 0x10c0d6832d0a7e 0x259c0348015130e 0xe144ba803d0002))) (w 0x2334006803b133a 0x6f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136355549216821),(1,1148557009911996468),(2,508966136890007600),(3,1805979735667294212),(4,8449410521610939695156),(5,7564011834922329342097),(6,136349642915893),(7,119860929085644),(8,1148557009912316124),(9,139654620971061),(10,16175112393),(11,77077212075463598836686900),(12,1148557009039663156),(13,2040039),(15,21103786607845174016140741836808831016),(18,1148557009845362871),(20,8782563164870386335851457532043289),(22,3911115110478942609445),(23,136901613223976),(24,8560320695475333308549),(26,631425893781194104018746982453),(27,1116976280203173941),(33,1116976276981588008),(34,1139516821147459636),(35,4686036006804967432286),(36,191585237966984945194384048190387371709755341108887598),(37,107603732989098573951705156),(38,292756517445353489),(42,11601851326022682678768171840729217871297533648917),(43,572025878663061533),(44,1950103173234565129),(45,1148524020133584948),(46,123622995624126565484666905),(47,3579091739244107087892),(50,4612122919271846354964),(56,80274080735272),(58,479164098140114835557433659434000871399449),(59,110510113611816),(60,8117436673481679872040),(62,343045836812808012839680556864115559342228),(64,110510650499112),(65,172884047721946165269810483394343495499798),(66,68725987041367),(67,170158797820741757707318536198358858645524),(71,995365345026646103),(72,7674624743720103247912),(74,9408956471466475569206),(75,170159794802585827623804632316048549584921),(76,72845898136035275568423069),(78,21103644531931259114162261711701196804),(81,436899197473046557),(82,4169428084752600719439),(83,539804727765020336780639010951),(86,348491518001465399547181101263222794846261),(88,77380587633869427754631340),(91,15237582622516415488022),(92,1416251145350903029440047179443307384404066310),(93,981899631423725713),(94,1031427681042202664),(95,238713322655129605),(97,1148553160883421371),(98,124826276857168573766492182),(99,5172640921855505179619521511301200),(100,9445602263833815261224),(105,1121500773101895732),(106,38388006967746290789048373),(107,631425893670459576589214711860),(108,574473698252265859756737200168),(109,869295894159401012),(110,125905154768936),(111,1080973871396167761),(112,59243416400315122732539956),(113,12282208403),(120,631422265490741918531276832820),(122,1130504673217904692),(123,10000425012),(124,66497856856305024539598900),(126,4612194981816908349508),(127,10000310324),(128,5192928283521803565767378060378284),(130,589389997383580038088829071939102738423828),(132,1585335795895246925),(136,2031845),(137,16980353230),(139,77078208478886550144745632),(142,8560118003803140194344),(143,72845197092194933309243432),(144,38387896201690914952224790),(146,1843400),(147,9408843866630572310661),(153,132506789158952),(156,140754602909879),(158,1085478024068079751),(160,563005485268705297),(161,9335137974922450968628),(162,9445602261634724896913),(163,103365100068916),(165,9076667379610039926836),(166,347129889931293977003616271080867463790632),(168,3911115110478942609412),(171,4685909891719199383574),(173,3911115110478942609429),(174,66800272769640569601327237),(177,8191223660772439761038),(180,563009333559517271),(182,8228238752157111845004),(183,572025878461554750),(184,508960090515578897),(187,3813581254192924811505372718707514312801435652),(189,170158797820741760126166398693938165096473),(192,77681158625073229311574068),(193,18777495616067495222860172621615841324),(194,631425893670518148126872502461),(199,1148557009375518772),(200,136905372803112),(202,14906410433264178700329),(204,16711975012),(205,29596802106350936466117579733498541858937974988825),(206,106114751766568),(207,97318390079528),(209,1148557009375502524),(211,95118829854760),(218,95118829191208),(219,106114751782952),(220,106114751537192),(221,5132058766349347999551104346144808),(222,90718635196456),(223,132504104607784),(224,125905155432488),(225,136904835899432),(226,132506789404712),(227,128108608430120),(228,626472924403035518565576253481),(229,1026915284114505769),(233,136901614297128),(237,136902620348480),(238,9445854497301805334568),(241,1468229558850871302),(242,136902151184424),(243,100617059360808),(244,96218475716648),(245,127005338427432),(246,100616522227752),(247,127005875298344),(248,127004801294376),(251,106115287646248),(252,139104932306996),(253,1035923583015108649),(255,136352864862305),(256,7084382990301290471465),(263,101716034101288),(264,91820295004200),(266,140754468184116),(267,132503030849576),(268,97318524297256),(269,6789194543930004275240),(270,8560118009300832780328),(272,101717106917416),(273,8560118009300832550952),(274,9150449853405433364521),(275,8855486620552901754921),(276,9150666052579048063017),(277,18611342099260499994968268333807779889),(278,38085074311363111413989420),(280,571992890495377430),(283,9150449853403419287593),(286,12483674284),(289,9076829514694921470004),(290,1603336999258169389),(294,12819341489),(300,8052730660229118212312928069328921),(302,9335083920729994043432),(308,14093884491595489370191),(309,1148554810352271544),(310,1720444885033271343),(312,69122431909304874053482025743905136658),(316,58488182004999253497139698105057427460),(317,93097618525725993520513029),(318,34155954726160522683949078),(319,1148544910317723688),(324,7674624745369370665000),(334,9408668240538688847912),(335,75567051060247575357587496),(337,77077876478042664596930735),(338,6287858970060813398005301656207382),(339,77378373754336014173110312),(341,16710942744),(342,132503634845736),(343,15790984946377372188742),(347,7674633752568625463336),(348,8117450199125244149812),(352,1878069771674361892),(357,1585320400987480081),(358,228706002411561),(359,12282388532),(360,12550823988),(361,12013690932),(364,106115556941876),(367,8781695141206379520040),(369,31133566489222998286213145),(372,67131003715517998240429095559614685224),(373,292760365736050696),(374,9408668240540165390376),(375,72846340749789057327202344),(377,139103053660364),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(384,16711688304),(385,423386197285609491),(386,15237402456538739040278),(389,1540284404982276118),(390,136902151184436),(391,8523265057949247488175),(393,472950223541218124266982146088),(394,855785096552431766),(398,2892073),(400,106115288719412),(401,1540278906820091926),(402,136901614297140),(403,9335174032860353331240),(404,1148554810351878184),(407,4990047223805073543605530114949160),(408,10537312308),(410,563017030140821533),(411,1153060608935755995),(413,1153058409375260724),(415,9408924972109150609448),(416,77077913394052657503928360),(417,1139511322648936488),(418,2292174755704676234238833057022001),(421,1148524018388074536),(422,6789194527429007564837),(423,631422266376370301448219918388),(424,16107044928),(425,1010196854899879905402200621122),(426,110510717607976),(428,436899197472710678),(429,32644797613767974040444964),(430,8892371076208741384232),(431,5172633493308612027631452107751519),(432,106115557081245),(433,9445872482560236773521),(434,842263300809064500),(435,1720444882952609847),(436,139100905914525),(437,60452083911467325220225064),(438,517280375533267475706070275721111875502086),(439,1085487370991141009),(445,139100905775156),(447,1416266118938182985890287701363425096776556572),(448,5111711971772292256281481385705525),(449,846777897297674292),(450,215),(452,38387896287284599256899625),(465,35561068079107432087209217391078809742),(466,68916150879571495350509588),(467,626472924587502959304082161847),(470,12953575596),(471,1030021730025322602406481813598),(473,154485746114577),(474,140200551833772),(481,139104395731101),(483,4686036004053637881904),(486,12986944728738600443921),(488,1153027619828400285),(490,103915527053364),(491,106115557081140),(492,77078245480485829779923105),(496,139100905914420),(498,77380661402831873436532908),(499,9445872497403912134830),(502,9408961009154386305064),(504,106115355779217),(506,76473450466214450726142097),(508,1540300898059345987),(509,1878056574447427625),(511,9408924972109419585729),(512,9408924967160811806772),(513,277330607474187983474303238160),(514,828760199649271860),(515,178125984538628),(518,9408924951217289035828),(520,7121298999747664085137),(523,9445881505703014105245),(528,1121502421094473780),(531,9408924942419383951412),(533,8117513258868224868404),(534,4169256917175804018696),(535,58488567395543243858346433611403673604),(536,479164098140114835557433659434000065962004),(538,1035945575865442438),(540,9408979020803647176756),(541,292760365736050708),(542,12819292332),(543,1148513574035103796),(544,1265573624208392209),(550,76473819441645366543835308),(553,35738087776278),(554,563003286044237904),(555,15053020595190753755202),(557,70126147029240944149037108),(559,1148557008569901247),(560,1153060609606402205),(561,869295895434543239),(562,16913473660),(563,9798992004),(564,9335043388883103547537),(568,114860939934234693262360653),(573,77380587498735597725876384),(574,633901772789642017670159401105),(575,1040437629144195207),(576,1031430430359216180),(577,9445881522749001416924),(579,38387564200851428122222671),(580,2039915),(582,8892321541560777023636),(583,1153027619828146228),(587,1153061708514320556),(588,616554592680967441510769795112),(590,95044010363630346407306365909178695497725887019024409),(592,38387564200851427920896070),(594,8681151116851648422435048407965751),(596,7637744768020833730696),(608,4612140935322240917521),(611,106397868842561390946910224),(620,37783101313559910500605981),(621,983009019209995691254937231378),(629,2039832),(645,38387453493360439627014169),(654,1261055727171215367),(656,175926222856209),(664,124826092304153396034289690),(668,10330568524684251570193),(669,63475837256996001871011892),(681,1139540462795194525),(695,14093884496543895789647),(699,1148544912465666193),(701,7379400259753355255902),(703,62870636581019528467644549),(711,3800452665380647936007),(714,15436906723),(723,139100570230836),(731,945889557857517472536567668761),(733,463918594066161671),(735,846777896961876020),(736,4685936913318104653886),(738,2555846072995808093765112258986025),(741,1148554810352246968),(742,84672462872628),(746,614085967448978313798688637076),(749,9408771827179080302737),(753,3732404118460760474107254697328692),(766,2576145827663911225812140891185174),(770,14631420108),(771,38386973832963681350451225),(772,1148557007093506231),(783,38387195238940657437827097),(790,72846562326909970040619181),(793,1393940871747516479141375800033539079272562696),(795,1080994217999302828),(797,138554371768461),(805,314470321470415540720478142508),(806,1121500773102043188),(817,3468379734763266039833),(821,628946386297930151885490462885),(825,46691668915620048241965111134101348372),(830,4169459609949992255536),(836,16107708528),(855,68725987065947),(868,1148554810352066750),(876,9076626847211917049908),(887,1040435979809603719),(891,1121496923536261172),(901,68457817928749320208497366255691898909),(907,1148524020133707828),(909,1031425481684066356),(912,1126035161940942995),(914,828760199582089268),(919,1153061708313116862),(932,74960337620641670507839540),(936,15385039462821129428998),(948,1855551772463710237),(950,1022418281489924148),(951,1823994134176776196),(952,1842008532686258180),(953,1044961019980455988),(954,986391683225854100),(956,633901773785977887723682725940),(968,6936898554770341732061924385153049),(971,3449113),(973,3514649),(974,3547417),(976,3318043),(981,3547421),(982,277330608654923736974124138512),(990,7674638264415596716168),(991,1139516820878950452),(994,14499618272979467206722),(996,14093884496544566927454),(997,14942340130748496445506),(998,1819512527466643500),(999,1842030525603495980),(1000,1148557009375043636),(1003,38388006967750141026107440),(1004,136905304703072),(1007,9445602263833748308020),(1013,3547447),(1024,3547457),(1025,3252549),(1027,3252551),(1028,1441187619047596049),(1030,3318087),(1034,1148557007965921332),(1035,14610298737421724516418),(1038,1008906931979452512),(1044,3449175),(1045,849282484289657082271209676894),(1046,3514711),(1048,391843407708004377),(1052,1878056574514536489),(1061,1121500773101920308),(1062,3449189),(1068,3449191),(1069,144295842390971137499199812168315419279364),(1073,9445633791779985063952),(1080,34156213174254881468710950),(1081,3481969),(1086,14906410425567597305911),(1090,38388006895679900456771609),(1092,1153061709319733421),(1095,1715930838569099332),(1101,9445872513898734166068),(1102,77078282130749906077515828),(1108,88514981232656),(1110,3468379728163981434902),(1113,900799093062967305),(1117,1153060609606557853),(1118,76473745681695617339662520),(1119,1835104),(1125,136905304703000),(1127,616566985904869154411413684248),(1128,3468379729264097042452),(1130,229256563884124),(1136,2398261396959851085841),(1138,1121496923536334900),(1141,5172640921854877449831331848855574),(1148,855785096552194183),(1149,9335174030110970650808),(1152,8523224525002509697087),(1155,67798660490777699302040510613112242205),(1156,391842307055493139),(1160,1148554809747972148),(1162,58488323989294119294436829104760209412),(1165,4990047229548098434626918186107015),(1167,225),(1169,307041169708493862060008423452),(1173,1121524412534521910),(1175,3800421130838347161625),(1176,226505905651804),(1181,1022608598670229526448183894038),(1182,136902083346496),(1187,1157562001888608320),(1216,3925084980185476490402000250748499459504652292),(1217,17114554525),(1218,9335174025162362724404),(1238,3416421),(1241,3468379737509561810952),(1242,9408979013652660330548),(1243,3383639),(1244,3383607),(1247,3416445),(1248,563009333559525456),(1251,4612235513113774637133),(1252,2039894),(1256,423386195406520339),(1262,3383679),(1267,1387154318519672857),(1269,1148557009912430812),(1272,153933305790469),(1273,14832746653),(1274,16711680064),(1275,1572928),(1276,153),(1277,16711352344),(1279,24),(1280,2892061),(1282,4612194984565083217961),(1285,3579091739247999860758),(1287,38387896287281850679541840),(1289,141295700901952),(1290,1585329197751574557),(1291,1441221704109383721),(1294,1148519072331612310),(1296,3579091739247999860806),(1297,3514721),(1299,103366442246196),(1300,9408979012556504358964),(1301,106115154288692),(1304,8892375604550803234868),(1305,13209454080476500992079),(1308,77378373754327766762922036),(1309,8560320677882342178868),(1310,990907380232396852),(1312,1860020734655873062),(1313,572019282264440880),(1315,1153060608666992819),(1317,262470492037476332793191841836),(1320,9335174032859749425204),(1324,1445703312832929799),(1327,1153060608666992797),(1330,3416373),(1332,168797668150216573936684183444274720972806),(1333,68727060832333),(1334,20771337609743961784390301034488209425),(1335,1135012671898640540),(1338,626472622134718654160500687036),(1339,21103644608692004916113431087076843545),(1341,3383655),(1342,1720444883154198590),(1346,563003286044172317),(1347,292763116193054756),(1349,38388006967746290789105712),(1350,423386195674996755),(1351,15237582613719651172374),(1355,20871389246),(1360,29319919527919614859599897),(1362,572025879401316414),(1365,4612235510912603635741),(1366,900819986870902807),(1367,479170744320658579344101478790298560110621),(1368,2629929),(1371,15385147560757058314260),(1377,58488547095799759462933123253595029532),(1380,1585335794821341201),(1382,3449129),(1391,2576175538225075449395465035399212),(1394,8892375604548789968948),(1401,4686022487209388245054),(1403,63145470000283397004500115044417675293),(1405,1022594089789506730268404990039),(1407,1148548762098589886),(1408,1265581320789745743),(1411,436900847075991614),(1412,1878069771338784797),(1413,8377244302933689243461209767206937),(1415,15385147566807594008612),(1422,28412966809694825110355993),(1423,16711598134),(1425,17047691390),(1428,1585329197751713809),(1429,990895282853224595),(1431,21476286529),(1432,963880279943684191),(1434,1787965337157812228),(1438,633901471333153050184327233708),(1440,1080989268317282413),(1441,1261030437330010129),(1442,7748194942241286616875219410231340),(1443,3579091736498750930966),(1450,3547445),(1452,1783483730447679532),(1457,563009333223759920),(1460,4169450602750603296816),(1466,1337624621243465764),(1476,292768064330965014),(1477,626473226597592412882832957588),(1478,123622995624126564679229460),(1482,1148553160883396798),(1483,1261038134985170951),(1489,9445881522749001547966),(1492,1261030437598470149),(1495,175929444278313),(1504,9076874545743393079471),(1505,314470925933356879279032705049),(1507,4685968442362645954608),(1508,1612349146651205670),(1515,1116971876787560489),(1522,9445881522749001416894),(1527,16712073328),(1529,13208377720165559361615),(1531,139101174472756),(1534,123314603042287727034376258),(1535,13577312604388260651025),(1540,3023129),(1553,9445881522749135503548),(1554,2031702),(1555,14942159953224739758086),(1557,62871559003799854209179781),(1563,13134644792563942072388),(1567,208915598639163),(1568,74961075566961964667256977),(1579,1148550409084174481),(1580,14021128846212858519629),(1585,1010265461698437987236542169117),(1586,14093884491596093415511),(1589,6490650879657268016648745269076023),(1591,9408924972110560370878),(1593,10330568524685056909337),(1594,15089733919008555704326),(1595,1878069771338817604),(1596,19949194611138482535448580),(1601,10920927381589449711621),(1602,1265537886321950728),(1611,572024229194113086),(1614,13577366650332836921392),(1616,1771072099553237975057),(1627,1117003217700716560),(1631,1117025213370474697),(1633,1638486),(1637,572025878663102551),(1641,479170744280076426255796122605867265089580),(1642,436900847075991600),(1645,1771072099553237975048),(1646,77078245480477032680317118),(1647,1585335794821480477),(1650,34155733495824480477560849),(1652,49872359509706200636923921),(1655,292768064330940438),(1656,37782510824075525693349910),(1658,563012082002829357),(1659,4612235513111626752041),(1661,31132238211059700178690070),(1666,140204713058509),(1668,9445881521099734130863),(1670,86),(1675,175926222888977),(1677,4612235516962065334301),(1680,1035950524204638342),(1681,1085487370991116421),(1683,12618036868861837647879),(1698,4612122919274464075798),(1701,120960977502356),(1706,1540282755445891091),(1707,9445854497302611009720),(1713,140204712665245),(1721,1148557009912316094),(1723,1148555360644874433),(1725,1603340847884836900),(1728,563003285842878486),(1731,626470506219255790949660500104),(1732,31243166039176475030297330561909417869935424774166),(1735,9445881516150320775343),(1736,9076883578784056991945),(1737,9408884439714182586569),(1739,32644797613767974040477737),(1743,1139548160517439645),(1744,1153061708849963198),(1750,1950094376940412945),(1751,38388006895679900658098201),(1753,4612140932571649646633),(1761,93696436884977388666396697),(1762,1135039063399170237),(1765,72845344589573134576918664),(1766,67),(1772,29058670640),(1774,1148518522240155798),(1775,1148557009375502556),(1781,178125984538633),(1786,1144046262788145329),(1789,8523251547150365376678),(1793,16711745632),(1795,15237433991081509568534),(1799,3209981195944441618440),(1802,572025878663118877),(1806,9187564042126802657476),(1807,3579082725447514112020),(1808,563017030140936221),(1810,1261030437329993745),(1816,32644723813277031559536645),(1818,14093884498193632993367),(1820,1585335794821365789),(1825,1040432131183337622),(1827,131957302001805),(1828,2039904),(1829,138003474841748),(1837,1148557009173881015),(1838,1540278906014343187),(1843,1724948480633724969),(1847,1396163716931960851),(1848,140204377366732),(1853,1148557009912447198),(1854,9445881522749001294017),(1855,124809335308436),(1856,193520556818509),(1861,1445725305884565583),(1865,8892402627796626940069),(1866,19948751844240868136501252),(1871,14056914436754229215254),(1877,119687567288493311217205314),(1884,32040297760945562395926534),(1886,309519165997544756919495245870),(1889,4169459615995359789097),(1890,15237433991081509568537),(1891,103367843486942513972305945),(1892,10920981420936486133777),(1900,279807395833728110513388732462),(1903,3210026236889792946201),(1905,38387453493357689371549721),(1911,100615448576132),(1915,15089828501747556081668),(1920,14093884498193834369118),(1923,14905541226988472623148),(1929,1612345298024652847),(1931,8296352310013454361379438493581316),(1939,119687567144357779625852969),(1945,9408924972109151125670),(1948,1040442027123286151),(1954,596756318056275521535634677900),(1955,9445881521098123124919),(1959,98530332310453589293457414),(1961,14905446628856175190060),(1974,1603338098971279396),(1976,2080894),(1977,1153061707239112815),(1994,391843407707971604),(1999,136351724003460),(2003,5111761501465224958596606862622853),(2008,428359293447726618612752400430),(2009,16711942240),(2014,1261055728110739476),(2020,3023169),(2021,77078356174462170833584300),(2026,31133418946813199999688726),(2027,4169428084752130891798),(2035,1139547610493157502),(2037,2150158273491163044391430960373764),(2049,1585329197751697425),(2055,262474421489161483201370275844),(2066,4169459609949992132625),(2067,125908712800453),(2068,6493961058811382956168),(2072,56825601668094157741260933),(2075,9445881522749001294014),(2077,1085494517682479270),(2092,8892267488468502978696),(2101,1153061709319430239),(2105,16644644960),(2107,140202699489480),(2113,77380587633869427754893521),(2122,1130507972356915350),(2124,38387564236863727164506116),(2142,15034032224),(2145,1878056573507805204),(2154,2031841),(2155,2031712),(2158,77380587408663604910022672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x383c08182c30129 0xa4c036804d150e 0x8dc0d680371172 0x544c383c10086) (w 0x25d4009800112ce 0x41cc00688cd070a 0x64b3851912ce 0xf4406481b706c1)) (q (w 0x4e0ce823c801b 0xec41ff8e7118dd 0xee2af8468806f 0x12a4020841509ad) (w 0x67c144808d034e 0x10630589c0807b 0x2e52021ca0102a5 0x2f92027c1390d16))) (q (q (w 0x2a1451040538e6e 0x1b9455540618a92 0x1a63e58a4b1ea6 0x6c155810d1259) (w 0x31455688c280ff 0x2bec24e8930811b 0x8c78b4095814a 0xb9c4f3813118c6)) (q (w 0x2bec53287931076 0x40c07683af1056 0x74c2b688ad020e 0x25844af89650172) (w 0x22b4083810b1296 0x230c2b6801b01da 0x38544b540239272 0x2cc44b5409b91b6)))) (q (q (q (w 0x41c284650136 0x249c3c98c728137 0x4372046c8c3011a 0xcac57d883b1652) (w 0x2594046856d0e96 0x234011801b12be 0x272446d895f12ca 0x256c4b580010036)) (q (w 0x2011c95b0136 0x8e011808d8a36 0x3d1c30480c71cb5 0x44a04dc6ed0e6a) (w 0xef4056809fa06e 0xcac1b180de8143 0x249c05087350136 0x259446188db1062))) (q (q (w 0x8c39a86c70036 0x256c04680011392 0x256441888c2811b 0x26e46d838513f2) (w 0x1b7c0c680df0669 0xef41958d77022e 0x20f444c8af68143 0x24e455b81050ff2)) (q (w 0x15942b3856b0142 0x15244b0894b0e2a 0x1a050c0ed12ca 0x1e7c1728155004e) (w 0x42c09d8b550f56 0x211c35386e5020e 0x1abc7108d4500be 0x230c07680a119be))))) (q (q (q (q (w 0xe144ac894b0002 0x26c49389f90a92 0x234011896911b6 0x145c000400792b6) (w 0x9e0d580be8047 0x17e09580c50f25 0x241a003c023000d 0x42c0838ef7166a)) (q (w 0x42c04e4023942a 0x2e2046cb0719aa 0x15b402f89d10216 0x26e289800080bf) (w 0x7940064007800e 0x6c4c6893f0e96 0x1b7c06f8a0e813b 0x1d2c23d870f0326))) (q (q (w 0x25a42b683750abe 0x32050c9c912b6 0x2740f280a1128e 0x145c00080071272) (w 0x11f4458409d8002 0x1fc0908ce50716 0x62c23d832b125a 0x358c36f898f0ada)) (q (w 0xdd42af874b1176 0x6c4bc898d0556 0x404e89c9000e 0x25ac5e1892680ff) (w 0x89c36e40a192b6 0x1ac4050832b074e 0x157c3a588bb1ac6 0x1c4b4801b06ea)))) (q (q (q (w 0x1fc000809d1392 0x24e4000851b1186 0x1fe1a880010a2e 0x6c04ec51712bd) (w 0x20c08181ba8143 0x161c740837f09c2 0x2bec458883b04ba 0x15b431f8149204a)) (q (w 0x25844a5861f124e 0x2562b680948107 0x2544ae81c30105 0x252c4b086cd03a6) (w 0x2844ad861f124e 0x8641b483e68107 0x391c84180cc812b 0xd40c480950152))) (q (q (w 0x5c467788b10716 0xb1408684610aca 0x1bb439a801113d6 0x157c1e0896b124e) (w 0x44e480070106 0xadc458403580fe 0xbb4841817102e6 0x11840ee906b1c8e)) (q (w 0x1cd400889eb1112 0x1b340e9896b0dda 0x1fc041855f006a 0x256c00080071392) (w 0x22c01e8380806b 0xd44b4403d81f6 0xd64ff80010a2e 0x314041c7f7175d)))))) (q (q (q (q (q (w 0x248c4db830a8117 0x2ebc66a80050fee 0x444f585650c16 0xa544b0894b12d6) (w 0x5247eb808b0a2e 0x3192008c0a10abe 0x31d46ec8bfd114e 0x18fc33e810b00be)) (q (w 0xaba02fc2950ada 0x17c1fb83f9105a 0x17e14a856d1486 0x2e8c305863d1d85) (w 0x1b1c39a89eb077a 0x145c14a896b124e 0x284008810d00be 0x44e480070abe))) (q (q (w 0x4232807f006a 0x447d980008023 0x2b0c2c3401193fe 0x40088bee806b) (w 0x32008c0010a26 0xc47d3400d8e82 0xc607d81c10832 0x118a02fc9c90001)) (q (w 0x1fe071846703da 0x6e403c807102b9 0x400d895e80f3 0x9ec185900e8117) (w 0x3554162810d1d8e 0x1e403f40958ada 0x22c404a892701c6 0x20a451184711652)))) (q (q (q (w 0x22943ce8b55137e 0x2584453889f1142 0x15b449c8e3503ca 0x22c4ad863f0dc2) (w 0x4402f80070002 0x25aa03cc0010a2e 0x1e449c81e5001a 0x428b8001000e)) (q (w 0x21f452c8c74801b 0x3bbc14e40799f2a 0x14fc02085b080ff 0x70c01881c10832) (w 0x258437d819b12ba 0x1c41b540319296 0xc42c180df01fa 0x38c03f801d02a2))) (q (q (w 0x200c03c892703a6 0x475587cb08ae 0x15ac2b38011000e 0x252c4b0856d12d6) (w 0x345358cc30116 0x1b340ee40318022 0x12643ae892712ba 0x1bec38a80d5008e)) (q (w 0x349c21740418782 0x20bc42380ef01d2 0xdb2014c0291f2a 0x98c148822d0dca) (w 0xf141e58d271aaa 0x20045aa89bf136e 0xa4423883d1076 0x1fc038803c80f3))))) (q (q (q (q (w 0x1bec003818901c6 0x14fc00081d30022 0xa449380790b0e 0x2584458804112d6) (w 0xc40b8808b1296 0x441e080011986 0x256c0008517001a 0x145c4b280010a2e)) (q (w 0x5ec380400d8002 0x249c08681d71d3e 0x105c397832b0c7a 0x35dc3a083b10dbe) (w 0x25ac2b2894b12c2 0x1e5c02e40298ada 0x29ac018c7fb08ae 0x15ac0148939175e))) (q (q (w 0xa64a589610ace 0x22943ce8a2300e9 0x403a01ecf01114e 0x9c53586af0606) (w 0x29ac7f5404192c2 0x339422a80a5004e 0xcac0a288b101be 0x1d04020892f124e)) (q (w 0x252c4b0803d12d6 0x1abc018403d8052 0x24e45d780a514d6 0x25844a58029007a) (w 0x4400380010116 0x428b800d00be 0x115a003c0011f66 0x20f442b805d1466)))) (q (q (q (w 0x1c5f7400d8f2a 0x8c2003c9ff0002 0x144c0034011821a 0x1b1c1f640078002) (w 0x409c73f8e1c8053 0x4e41de86c90c0a 0x74c36e40318e7a 0x1e44703403d8d9a)) (q (w 0x1062b689b7016e 0x1c336830113ed 0x16dc7d9405d8002 0x1fa43f5882d114e) (w 0x17c02e80011b86 0x1d6591800080e3 0x3b7c1c5907700a5 0x1b1c28b84651a0a))) (q (q (w 0x402e800700ea 0xf92029c07100be 0x1e62b2856b1f62 0x77c41780591d29) (w 0x2c7428389b3168e 0x1814235900f00f2 0xe2c1c886c91306 0x236c5c484531b02)) (q (w 0x3a44ad895f12c2 0x3e5428b80ef01da 0x373400380750d8e 0x17c08680010036) (w 0x14e038805300ba 0xbca02ccb1f0001 0x1b1c73d84830cb2 0x14c02c40719a0a))))))) (q (q (q (q (q (q (w 0x1c0c8803d0136 0x4458f403d8002 0x4602e800100be 0x401e873d1646) (w 0x1d1c2324053800e 0x1660008007007a 0x1dbc35e801d053d 0x8aa03ac2e90632)) (q (w 0x200445283cb0ade 0x2d1c283882f105a 0x21c07780e9201e 0x332c2a286af0dc2) (w 0x1fe2b6816f071e 0x1d2043c94b12c2 0x21c08181070216 0x19b428b89611296))) (q (q (w 0x14c05081d30d9a 0x5bc1c58001000e 0x17c02e80590ada 0x401e87531f66) (w 0xf439e8b23000e 0x201ec0070002 0x409c70e40538142 0x544c440598c0a)) (q (w 0x172c0cc407592d6 0x17cc135407580ea 0x1d41718937124e 0xc04100801100be) (w 0xf400080070cda 0x652008c0530246 0x21e22b876f1d16 0x157c52f837d0391)))) (q (q (q (w 0x1c31180010e8e 0x29dc013808c8117 0x2362b688ad151a 0x145c4ae808b11b5) (w 0x21a045c001007a 0x41c08585451dee 0x1fc66586af004e 0x430c138407f8ada)) (q (w 0x22c0d680551212 0x174046856d00a6 0x1fc232805f007a 0xf4003866d0002) (w 0x14e02e805f00a6 0x5441383fb12a1 0x14a02ac94b07f2 0x17c01e80550912))) (q (q (w 0x2029c001000e 0x14e02980559c92 0x181203fc0151c05 0x14c59140879e8a) (w 0x25c03240538002 0x1964a5896101da 0x20e42c7856b02b5 0xc44ae800d0ea2)) (q (w 0x252c4b080a101ca 0x19446d89f308d6 0x25a4042866d007a 0xef436486051a0a) (w 0x14c39e85170272 0x17400380010022 0x21c1d2400d80be 0x202c2698093080e))))) (q (q (q (q (w 0x18cc3398b8d1166 0x19446d89f3001a 0x11ac6828969004e 0xef409c86c90c0a) (w 0x28401e805f0cda 0x145c4a5896100ba 0x400880530e7a 0x355a000c055000e)) (q (w 0x44ff4007917a 0x360f383168003 0x2bfa008c1b70025 0x2ea009cd930cbe) (w 0x8643de402789a2 0x62401d80270063 0x119a01dc0811306 0x63415e813d1856))) (q (q (w 0x119c03980a6807b 0x14e01383f11856 0x15600989830c09 0xd4a01ec4d50079) (w 0x355409b405d8a8a 0x159c27086e30a62 0x41c59a405f936e 0x1dd4005860480cb)) (q (w 0x41bd8d9e8017 0x1e6c2a384a4810f 0x22e0868fbd1c3e 0x264c12c80a3102d) (w 0x442046c56d12a6 0x13e4572409388ca 0x70c01788fa812b 0x12c408940978002)))) (q (q (q (w 0x68c6ef8071030a 0x1cd436386230bce 0xf8413a832e80e3 0x1b3416780bd01a6) (w 0x40e1802f01ba 0x24e429f89848137 0x18fc493861f0a16 0x6c4b2895f12b6)) (q (w 0x1dcc28b809b0002 0x27fc01781c3012e 0x24c08885131392 0x187c49340978002) (w 0x27dc04dc95f12b6 0x179c003833b061a 0x144c00d80150e8e 0x2f0c1a840078002))) (q (q (w 0x2bec38540a38c3e 0x25944a58961014a 0x169c28b89f711b6 0x2c7c366832514a2) (w 0x29600080a30ada 0x2a345d4851d1229 0x2bec46d87931076 0x25944a589610b4e)) (q (w 0x29449585ed064a 0x42b685970146 0x3282052c01b013a 0x2947d940a7852e) (w 0x27fc04b80070a26 0x1e04981111392 0x1c600a807112d5 0x401781c31fcd)))))) (q (q (q (q (q (w 0x44c31789ea812f 0xe2c6b9903720ee 0x29639a86c704fa 0x24e440a845f013d) (w 0x25943638735014a 0x1c4086851712d6 0x249a038c001012e 0x428b896b0006)) (q (w 0x25c038809c812f 0x24c4ff80070036 0x2332003c1111392 0xb64005407193f2) (w 0x5c1d1400b8002 0x15f405585db02c6 0x64c4c1800b004e 0x2e00083b10662))) (q (q (w 0x5e16980f705f1 0x24e00081f701b5 0x5a04bc6c11461 0xc8c7a740178002) (w 0x2cd42718e6f1cba 0x27e0868dcd100e 0x2ea428e885b0861 0x23e2052ccdf142a)) (q (w 0x88410e811d049a 0x22054c00103da 0x16aa004c0010662 0x116c3b684131b8a) (w 0x2ae00080070df6 0x4442f380970011 0x1ae402c40098002 0x2421f84971a12)))) (q (q (q (w 0x4088873d1306 0x1664e481108013 0x1d204bc4eb0221 0x4088802f0b2e) (w 0x3643ff8b2e815b 0xcc40958a6f0f36 0x26c05680ab01ca 0x6c00386fb021a)) (q (w 0x144c04b851700b2 0x70c1e080dd1476 0x249c0008111005e 0xc22055c1110a2e) (w 0x2b608681d7152e 0x144c057c5170135 0x164088801b13fe 0x1e45428aa08167))) (q (q (w 0x1b246d0860508d6 0x236c1c583910a92 0x36042298009015a 0x3734003807f12c2) (w 0x25ac39e86c7021a 0x2ac05989ff002a 0x444050811100b2 0x75c76280828013)) (q (w 0x1fe2c1800480f3 0xe4475e8079140a 0x107c229827d1b02 0x25944ad892f052a) (w 0x373400385130a2e 0x27fc08680ab0222 0x6c04e800900b2 0x2c7c08840098222))))) (q (q (q (q (w 0x76a004c0090107 0x24088866d002a 0x1042b687688157 0xa4210896b11b6) (w 0x43400480071272 0x145c06e8059012e 0x145c4af80010222 0x442014c1110036)) (q (w 0x29c43140ad8a2e 0x24e44b5830d0e82 0x75c1a880a3015a 0x25c08680090222) (w 0x401480ab00b2 0x24056895e8013 0x380a004c1110036 0x20c0048111015a))) (q (q (w 0x38c77786d88013 0x2a423340298662 0x1c6c06e80bd002e 0x40888325059e) (w 0xa600080288107 0xe2c50581030c99 0x236c64b8549150a 0x1d4370856d0052)) (q (w 0x5428789590b2e 0x1b3419282cf0e36 0x400381110012 0x444336801503b6) (w 0x4440e18082802b 0x20e425846680eb 0x1ffc3cb8a230149 0x258446d8baf0ff6)))) (q (q (q (w 0x25e461894b12ca 0x2874041c1190105 0x419282cf077a 0x1b3401480968147) (w 0x16403a82cf0e36 0x146c1928015015a 0x400380090222 0x12040418242802b)) (q (w 0x1b3405680151272 0x44419282cf0e36 0x10f200ac0010012 0x207432686d9012a) (w 0x1c6c36685e70a26 0x240888325059e 0x34a014c001002a 0x257c4b58a8b0716))) (q (q (w 0x1f6414a80010036 0xc9405682cf0e36 0x1c08880150052 0x28c000800900ea) (w 0x2419282cf0e36 0x5449e80010222 0x207412140078222 0x1c6c36680070a26)) (q (w 0x2400a8325059e 0x2902003c0010222 0x2aac1e287f70d4e 0x5600080448013) (w 0xa6000818901e1 0x3b22022c4410a71 0x119a02cd003063a 0xbd203ac07300f6)))))))) (q (q (q (q (q (q (q (w 0x417c407b8002 0x25600082f68107 0xc8204bc0010619 0x417d40a38002) (w 0x2a600082fc814f 0x3da055c0010661 0x407f40ad8002 0x2d600082d28167)) (q (w 0xb4205cc001059d 0x45fb40bb8002 0x2fe000837a817b 0x1b62060c0010705) (w 0x41ea40c78002 0x33e00086f6819b 0x1c5a06ac00107ad 0x439240d98002))) (q (q (w 0x37600083e081b7 0x1de206fc0010e91 0x444e40e58002 0x3b600087be81d3) (w 0x1f7a077c0010fa1 0x420040f18002 0x3de000881481e7 0x101207dc00118f1)) (q (w 0x442540fd8002 0x416000886281ff 0x16fa087c0010819 0x444d41118002) (w 0x45e00085cc822b 0x109a08cc00111c9 0x4215411b8002 0x4860008214823b)))) (q (q (q (w 0x10e2096c0011221 0x421f41318002 0x4e600089b4826f 0x7e2001c0010005) (w 0x429d413b8002 0x5160008a26827b 0x28a202dc00100b5 0x4070414f8002)) (q (w 0x52e000814a81c3 0x26020a8c0010bc5 0x421041538002 0x566000818082ab) (w 0x51a0aec0011471 0x451e41478002 0x50e000814282bf 0x28aa00cc0010031))) (q (q (w 0x42d341618002 0x59e000832482c7 0x123a0b7c00114a1 0x416c41758002) (w 0x5ee000818e82f3 0xba0bec00106c9 0x406b402f8002 0x5fe00081f681af)) (q (w 0x3d2069c00101a5 0x40de40f58002 0x61600082208303 0xa9a0c3c0010369) (w 0x41a5418f8002 0x656000834e8327 0xbba0cdc0010685 0x415c419f8002))))) (q (q (q (q (w 0x600080f88343 0x8f207cc1790129 0xa143e641a38176 0x321471241a7851a) (w 0x13c65f41ab80da 0x7ea027c3bd0da2 0x44423341ad94de 0x2cc2334111828a)) (q (w 0x60404140ad815a 0x37408841b18166 0x10f418a81e703da 0x6ce0c280b90336) (w 0x5e40c583ad07d1 0x2ec11e81b7036b 0x1c443a78636836f 0x45600380bd022a))) (q (q (w 0x86a08fc17f023d 0x6760bf819d030e 0x2f40df874f031d 0x6f60c080a88377) (w 0x7a408f41c188ce 0x6fc0da411f80ee 0x32606481870eb2 0x6d623380b30379)) (q (w 0x5fc04981790191 0x6f60a281c08193 0x6d207cc0ab01f1 0x291c03d4145828a) (w 0x6ec1d681870c56 0x1ee05e817f0e9e 0x61c05d811f0479 0x24c0bc80f9037a)))) (q (q (q (w 0x261a08fc17f0156 0x68c07e41b5800e 0x67e0e2835d033e 0x55e08681571289) (w 0x5120d1cd0d00e2 0x6140f381ed01ba 0x6c47cf81b28377 0x6ce49a81850172)) (q (w 0x6f64c5843d1bf5 0x6ce0d181b31339 0x1dc35a84470279 0x4cc59e82231782) (w 0x61405c80db0df6 0x148c003821703ce 0x13f405580fd1996 0x239c0c280b91a1a))) (q (q (w 0x1d6c4cc89351c42 0x48c0d986fb0dc2 0x15b438a81a313fe 0x2bc4fb413d9a1a) (w 0x27fc68682ff0036 0x146c46741a3827a 0x646465802f0322 0xc9c4fb86cd015d)) (q (w 0x343400d802f08ca 0x66c21e8316815f 0x6ce05c86cd0376 0xbc057899b1266) (w 0x2be09e81a30322 0xc5a0c8c6cd124d 0x3f449381e70772 0x70405c89268383)))))) (q (q (q (q (q (w 0x15ec28b802f0322 0x3434370856d0a2e 0x2be0d180af027a 0x3a0401a84db102d) (w 0x361c5eb8bc6806b 0x392c74984470c7a 0x154c0438605197e 0x2fc38a862b0cd6)) (q (w 0x36b445c413d8abe 0x12bc280857f105e 0x1a4c2278605083a 0x137c0438cbf0c52) (w 0xcc0af8e4b1a96 0x15b409e81cb007e 0x4f6003855f0242 0x14840e78ab10411))) (q (q (w 0x21c45c909500da 0x3e7c117862b08d2 0x29c0d2855f0396 0x64600380b9017e) (w 0x238420e80fb1365 0x32fc45c844f00da 0x40198d4b0312 0xe2c0c8801d007e)) (q (w 0x163c2d98953027a 0x6942af81490ada 0x605c80bf014e 0x1a3c2228e4b010d) (w 0x6090855f0002 0x2c1c66a838f1e4d 0x15b406e8a7704be 0x1b7c53b8af2827b)))) (q (q (q (w 0x96409e862b0e22 0x6464a989930ada 0x107404685471441 0x137c65f85c1089e) (w 0xfc019815f1a96 0x1c2b681910396 0x6462228e4a811b 0x644388868f0e1d)) (q (w 0xa2c53b8cd48323 0x64404641a38ada 0x264c2b68259027a 0x14fc583408d92a6) (w 0x2d62046c56d011a 0x2340c8c395071e 0x96409e80a70346 0x254c2b6800111ce))) (q (q (w 0x2c1a000c0b91326 0x68c0c8856d14ee 0x405588e704b2 0x64c989530ada) (w 0x352c3148d91001d 0xfc0af80871cfe 0x177436981cb089a 0x2e405f80a70abe)) (q (w 0x1754302400f800e 0x21c35c86bb1b22 0x157c007862b0aa6 0x325a007c6d3017e) (w 0x29f401a403f8dd2 0x3a2c4ee87971446 0x285c3fb87fb0ffe 0x15b4546803f16b2))))) (q (q (q (q (w 0x9640d181910346 0xd64c989530ada 0x13f4000800f1315 0xd447380ab0246) (w 0x267449a85231a1a 0x2664686812309fa 0x34340388157128a 0x15b464b4001815e)) (q (w 0x17c41d400f8dc2 0x15b43258adf0b0e 0x2d1c00e8064807f 0x127c24d84670a3a) (w 0x262c5a286ef1602 0x271c4a98e35007e 0x36bc49a80b919ee 0x1b842b689871c42))) (q (q (w 0x3ce44c5403f800e 0x7451988b908ce 0x162c3b7805d097a 0x288c28e8d550b0e) (w 0x22943ce882910b2 0x38c01f88a71142 0x3c1c5ac87cf0f42 0x254c007838b071e)) (q (w 0x36bc49a8cf71326 0x15b44c38e2111ce 0x9b2007c0070dc2 0x3c4b3403f9cce) (w 0x2514686856d007e 0x600080af13fe 0x2007c0db0395 0xbfc04d403f89d6)))) (q (q (q (w 0x2cd409e405d9a1a 0x258446d858f151a 0x742b6894b12be 0x33c06d80950396) (w 0x1c0b380b90036 0xe2c36f8c9680bf 0x2b427880ff0d8a 0x249c05c86cd00be)) (q (w 0x16542b687470242 0x25a44b280070036 0x343401f851700ba 0x27dc000801b015e) (w 0x1966d7892680bb 0x236370856d0af5 0x9bc13b90291161 0xcc026838b062e))) (q (q (w 0x72c0818c970072 0x46407e80db018e 0x1b340b3808d0156 0xfc28b80650172) (w 0x40578d0d0ada 0x27d4003805d0dc2 0x1ec4ce40018002 0x234407582788067)) (q (w 0x20ec0868a8d06b2 0x262c0eb8041125e 0x26741e1899311ce 0x27e4466810d0ada) (w 0x2f41fa88b8807f 0x24ec3c98539133a 0x15b4086803f0bba 0x3c201fc9f9119a))))))) (q (q (q (q (q (q (w 0x267405e874f0286 0xcc01f89350146 0x259c68680010d12 0x15b42a48d448067) (w 0x15e02b88e6807f 0x13f42918689023e 0xcc686800113f2 0x14e4020879280bb)) (q (w 0xf403e88b91316 0x62c0868b2b091a 0x1bec04780ab02f2 0x148c086803f11ce) (w 0x27e427e80711332 0x1740198d0d0002 0x24d40b08056807b 0x34340008033007a))) (q (q (w 0xf60c380a88067 0x600083010065 0x43430385fd1dc5 0xe4c0008d0d0ada) (w 0x1064a289ff0067 0x12fc3fb883b155d 0x15b400f8afb090e 0x264c47381bd030a)) (q (w 0x4840dd819b12a6 0x19b43af8185133a 0x6d405c87150002 0x34340208935128a) (w 0x48401a88e6803f 0x251400f8071133a 0x1c54000866d0ebe 0x24044c5401f9a1a)))) (q (q (q (w 0x3f40f38047154a 0x388405c818511ce 0x1040da860d126a 0x1b840008d0d0ada) (w 0x12ec3eb4035803e 0x33dc1e38a4b0c8a 0x251414a89c702d2 0x18341c489531326)) (q (w 0x34342b68035036a 0x7e00f86e10002 0x7c4ff803313e9 0xd600381988067) (w 0xbc28b81b3124d 0x10600f803308ca 0x18fc069838b178d 0x249c02f895f0166))) (q (q (w 0x10428b8939052a 0xcc4ff84650276 0x6c0008d0d0ada 0x15b40234033803e) (w 0x6c01a851712be 0x3434000801f0066 0xce28b8226803f 0x21645e4834d1ed9)) (q (w 0x15b402587c91142 0x10606288490c7e 0x1040ad8deb0251 0x205c45c88030372) (w 0x1dc29f85471652 0x259c28587931076 0x15b431f8487018a 0x264c4a980bd028a))))) (q (q (q (q (w 0x58c473810d06b2 0x14fc08a404182fe 0x4428584590de2 0x88c0ce863d1bea) (w 0x1c540e3807705be 0x262c4b381f102fe 0x2f40a2866d0082 0x6ec231401182fe)) (q (w 0x2f40a28011126a 0x343446681b5133a 0x7c0bf89f90002 0x1d2c28b81048023) (w 0x31441d8b2908ca 0x27fc086817f0ada 0x52a020c01b013a 0x145c49381bb0336))) (q (q (w 0x119405e874b01ca 0x44020800702fe 0x7c000866d1a1a 0x20340d38e308023) (w 0x78c84c86a91db2 0xd9c134839903aa 0x2dc7628ec70a06 0x15b44db89dd151e)) (q (w 0x1066e6810d1786 0x20ec5cb89f11229 0x2a341ac80410f26 0x1066e6810d0ada) (w 0x54595877500a5 0x10447380ab0abe 0x22e40c68993017a 0x148c2b6810d19ca)))) (q (q (q (w 0x6d40088001133a 0x7c4fc88cd09fa 0x13e422740159a1a 0x162c45c84b900e6) (w 0x8a420e883b1652 0x15b42d984a115f6 0x11fa020c0070cda 0x1044b3404b8146)) (q (w 0x3b4088804b1316 0x2e4051899d017a 0x34340da8015126a 0x56008801f0002) (w 0x1d2c072803302dd 0x6c04b8465017a 0x43368011002a 0x239a008c007003e))) (q (q (w 0x1bec38a803f0192 0x34340088071021a 0x40c40e54015803e 0xfbc1f8817d027e) (w 0x57447381790156 0xe2c45c803f1152 0x43400a888519ca 0x1c543ac83c10ada)) (q (w 0x44038866d0df6 0x1c6868001003e 0x58468d88e6802b 0x540da860d126a) (w 0x7c0008d0d0ada 0x238a00ac0110dc2 0x6da020c56d008e 0x1040aa80f9030e)))))) (q (q (q (q (q (w 0x15b401a860d1a36 0x10604b801b0dc2 0x5e407c80bb0821 0xfc1c588b511c6) (w 0x1045e1888519ca 0x27fc00d856d021a 0x58458f403f812e 0x10428b88da8083)) (q (w 0x15b401a860d1a36 0x4400a803f0dc2 0x22fc00f80011a1a 0x2e5c4f8809e8003) (w 0x43540004011821a 0x1c0078082802b 0x42898014801f 0xc5c0d681108003))) (q (q (w 0x59c05c801b01fe 0x3ae418240158d9a 0x1c05f8b8a803f 0x18142bc8130806b) (w 0x1cdc07784970226 0x44cf803f9a0a 0xa6426180048083 0xec04388b90c16)) (q (w 0x267c37688e70156 0x44ce80411332 0x309c25f808a800b 0x54a01dc87d18d6) (w 0x4ac4f88a1501ce 0x1fec3ff87971446 0x16ec00283590076 0x4344c98dcd1fae)))) (q (q (q (w 0x24d44ce80411332 0x168398c2500e2 0x10600381890271 0x2022002c00512cd) (w 0x107c03040478722 0x12f47ea404b8ad6 0x37ac63b40538ad6 0xa3c40187f905d6)) (q (w 0x292c40b861b1a2e 0x29b402983910282 0xc409b4053821a 0x32dc0c480270122) (w 0x114c4c180531172 0x3734288897d1b02 0x267c4c98005036a 0x309449a8071021a))) (q (q (w 0x11b444740318002 0x15e30c89c10e06 0x1a43d6861b1381 0x904201405d8a92) (w 0x200442683cb0b3e 0x1c0c23688991126 0x152402e86191382 0x29ac67a806880bf)) (q (w 0x14c678839100be 0x15240258d8108a6 0x239c839810d0b22 0x140da8dcd0062) (w 0x309449a80711326 0x3a4390400592ce 0xeec006403188ce 0x3636881850172))))) (q (q (q (q (w 0xc636880ad0061 0xed40c383130181 0x7b418d831700a2 0x2e40d880fd0062) (w 0x3600686d1030a 0x16cc2ca8005133e 0x1600380010782 0x3ccc81d89f30239)) (q (w 0x7ac06680a68063 0x2d42748031041e 0xd02028c33f0156 0x5f407082ad0c76) (w 0x119c0c0840f1a46 0x2ac19f805106aa 0x24409b4051800e 0x17e040802704fe))) (q (q (w 0x13a400b82110061 0x1440cf833f06aa 0x18b200bc98302f6 0x53465f8605055a) (w 0x15945ca80130186 0x15246788d450716 0x1b3c1e0801711ce 0xfc4ce810d0b02)) (q (w 0x309403881c50ca6 0x267c49a80051316 0x48c0ff40178002 0x20ea00bc01700e2) (w 0x12473f8b291616 0x1544f9846b0812 0x29b41c583910026 0x26743b084531b02)))) (q (q (q (w 0x267c36789930782 0x2ac4cc810d0b02 0x18d402a40318002 0x4fc0b582a3047a) (w 0x157c723816502da 0x1bb405f8035010e 0x2ac02f88b90062 0x16044cf83c11306)) (q (w 0x24d46128071002e 0x144c581c71b9a 0x122018c001000e 0x33c45358d450722) (w 0x26743b084530a92 0x16044cf89930782 0xd600083591332 0x1fac3ce89b71b11))) (q (q (w 0x434423883b1002 0x14652c8a688093 0x12ec1a28c6b0876 0x198c1c680490b16) (w 0x17e2a3810d06b2 0x15ac63580510115 0xd642a3805f0b06 0x1242c34051821a)) (q (w 0x196024858c80bf 0x31ac3fb8a59003d 0x4341ac8065097e 0x5da00fc05f0ad6) (w 0x296421d89b701d6 0x163463583450fee 0x7c1c68049142a 0x1bec028805f0ad6))))))))) (q (q (q (q (q (q (q (w 0xc44738359006a 0x144c5899312ce 0x1c400b8999021a 0x41cc6e68935184a) (w 0xef46fd401792ce 0x6144cf898b03de 0x400280170172 0x3f2a00bc51b000b)) (q (w 0x1c0178329007a 0x5c4fd80048063 0x45918004802f 0x13dc06e8030806b) (w 0x15946b98483077e 0x236c4e4805100be 0x144c0b1873512b6 0x249c4b0896512d2))) (q (q (w 0x145c19480171b9a 0x1401a86c7005e 0x10ec010806e8063 0x1f141a2878105d6) (w 0x3f5c229805314d6 0x25642dd810d02d2 0x2d044b08dcd0a1e 0x249c00d895f12ba)) (q (w 0xca428b8965002e 0xc4002802f006a 0x1428b8e03000e 0x860008f70802f) (w 0x6c2ca83c1001a 0x160038017000a 0x35ea006c001133d 0x183461b8bf3005a)))) (q (q (q (w 0x6541d8818e802f 0x259c0df87430266 0x340028351128a 0x308c0728e7c805b) (w 0x34509899d017a 0x1c002894502fe 0x64c00640318002 0x2c2201ac005128a)) (q (w 0x5641f4403d8c1a 0x6e40c681750762 0x400c25c88b9196e 0x25140bf800d1c72) (w 0x20f2006c549000a 0xd4473800d007a 0x19b44c389670062 0x402006c007005a))) (q (q (w 0x5e404986bd030e 0x435a016c17f01f2 0xc628b800d801a 0x25aa002c0051272) (w 0x35a01ac0010062 0x1b1c01780f709ee 0x14e0038005001a 0xbc07c80bb0059)) (q (w 0x3400287410d8e 0x14180800c805b 0x1c018895c80cb 0x20f4801810480d3) (w 0x25a446d8549007a 0x143a0803112b6 0xb4029800d005e 0x144c0328069006a))))) (q (q (q (q (w 0x3c4c1524005801a 0x1400081d70612 0xb605a800e801b 0x141c881d10011) (w 0x292c2b583cc8013 0x186461f87010dc6 0x1ffc5b189bf1446 0x36cc29082930ff2)) (q (w 0xa2017c0050a92 0x3282018c4d500ea 0x35201ac0050526 0xf662b818d20b2) (w 0x4bc45c80630051 0x14e002810d0a72 0x11c68b82cb1495 0x4346c084531592))) (q (q (w 0x1e74423879b0ffe 0x3104615802c808f 0x11c45c811b0312 0x2ac4c18cbf00a6) (w 0x145c01f899d1326 0x26dc008402d800a 0x226444687eb0f3a 0x15ac02e86190e06)) (q (w 0x36cc6a2802f16b2 0xb447385490012 0xfc4ce84531b02 0x373409183c1044a) (w 0x43428b89871326 0x144ff80211a1a 0x135401e4011800e 0x14e409788b900c6)))) (q (q (q (w 0x8428b8945021a 0x365a016c00513fe 0x164400682450c36 0xfc4ce80371316) (w 0x1e4c4d689b914f6 0x444a2802d0f2a 0x264c4ff8d0d021a 0x140108517130e)) (q (w 0x3628b8935000e 0x34008c5171331 0x133c04c400da17a 0x15409b89f30812) (w 0x2e42ee8e430026 0x944ce4013877a 0xc4cd40258a2e 0x2dd2012c0251332))) (q (q (w 0x73c4c582050b22 0x377400981af0056 0x2d0c712810301f6 0x254c4c380b90a3a) (w 0xc445c806d0292 0x1c002851701c6 0xc445c82930766 0x145c4ff8d0d01c6)) (q (w 0x3352009c0050042 0x1414984c11d56 0x12c02b88168057 0x182016c0850a92) (w 0x1024755844f083a 0x15dc5ca860508d6 0x10a017c6530bba 0x45c2638089026a)))))) (q (q (q (q (q (w 0x2e54302807508d6 0x262c3298577005e 0x1e1401588b9005a 0x41c77b84db1046) (w 0x36cc4a989930206 0x145c68689870a92 0xae00380051752 0x136c017802d1315)) (q (w 0x4bc45c80e700c6 0x264c015804d0256 0x145c686898712a6 0xf12015c007000a) (w 0x1ffc61f83cb0b8a 0xac3ca879b137e 0x15246d983bd009e 0x264c4c3801311ce))) (q (q (w 0x27fc36882ff0a2e 0x40028021004a 0xef400a4013800e 0x340098010802b) (w 0x3cc0b9810e8023 0x145c4a280a301b2 0x4485e401386a2 0x36010800d0026)) (q (w 0x46c0148dcb06dd 0x316466940118312 0x26fc3ff88471496 0x1e741458283135a) (w 0x4bc66d87950f36 0x4e0028d0d021a 0x172008c9830021 0x236c2a4800900ae)))) (q (q (q (w 0x360400980630022 0x22c401f896908a6 0x75c4978035083e 0x252c4b08927021a) (w 0x27fc0ed8d0d12ba 0x844b380a112b6 0x1c002800d12ca 0x363c01c81268013)) (q (w 0x3f400780c70776 0x1cf436381190156 0x5400281670172 0x259c18080090006) (w 0x14010800d12ca 0x22006c5110013 0x31aa004c00d024a 0x18f450a86791f92))) (q (q (w 0xe3439980491db2 0x7c367838b0722 0xd644c382951316 0x17c2b58565021a) (w 0x140038d0d1326 0x285404f8816801b 0x1fdc02489b9136e 0x16ec66d803b00d6)) (q (w 0x17c2b5800d03ae 0x58c473805106b2 0x264c112899d0dda 0x48c6e682950782) (w 0x145c0028d0d021a 0x15947b98870801b 0x33ec03c85910716 0x3434086829503ae))))) (q (q (q (q (w 0x1ca2007c0050c1a 0x1814151865f01ea 0xb32008c6cf1ce2 0x15740d081a50582) (w 0x3c4c580110812 0x136447380ab1306 0x261c11287610c1a 0x1bec09183c10cda)) (q (w 0x3e00380050012 0x3a008c18316d1 0x24010800d0a2e 0x14402f400d93fe) (w 0x4ec47588db0aca 0x2574686810d12d2 0x1400d895f12c2 0x6a4008400f800e))) (q (q (w 0x360403c835b00fe 0xe441c6800f1682 0x6c4af8fd719f6 0x344ae896112ce) (w 0x846e682950cda 0x27fc686810d0012 0x2672006c007000a 0x145c49a40118a2e)) (q (w 0xd7a006d0bd001a 0x4e02681710206 0x29c45c860b19d1 0x2ac05f8041010e) (w 0x4a00ac0050dda 0xf0433688b9032e 0x142d9897d0246 0x348466e84348027)))) (q (q (q (w 0x1d4013891b089e 0x1c8427384ef0026 0x16cc2ca8229029e 0x1b4437684fd0cda) (w 0xc4be8015077a 0x4e00380050172 0x1f040758a2302a5 0x16410581ab0a8e)) (q (w 0x41c0858ddd039e 0x2e400482950206 0x14026800500da 0x745118022803f) (w 0x95410381cb0f82 0x3740538a75034a 0x40c6ee8e43039e 0x2e414a83c10cda))) (q (q (w 0x7600380050006 0x54a011c42d0009 0x1ffc0738a23142a 0x19c0358baf0876) (w 0x15dc089801d0046 0x1bbc056801f1172 0x5447380131316 0x25f44c98953077a)) (q (w 0x4400680b90006 0x240108d0d052a 0x249a006c00513fe 0x259c4b4800f0006) (w 0x24006894b12b6 0x5da001c02113fe 0x147464e8109002e 0x1e5c4398a231906))))))) (q (q (q (q (w 0x26dc53d89ad159a 0x1fe43fd87fd0ffe 0x183468681690fee 0x365d780050012) (w 0xa544c9898712a6 0x144ff80090006 0x3e85e8517000e 0x25844a5800d12b5)) (q (w 0xa54001800f12ba 0x1c00289ff0012 0xf4c0724003923e 0x12cc25a83d90e5e) (w 0x9c03a80cb01a2 0x14fc0a380451172 0x2c47238255049e 0x6407b86ed1846))) (q (q (w 0x284c4ce8337017a 0x24d44cf897d12ce 0x243368d0d128a 0x1400380710006) (w 0x16c088400d8002 0x28c4ce80bd1ee2 0xc00680b9128a 0x30245ff400d8002)) (q (w 0x239a007c0050a72 0xc4a284fd0016 0x22e40918967133e 0x24d44c3860d001e) (w 0x4003800900e2 0x2ff41018c9c8017 0x21043b88b0f10e6 0x4ac05280e7107a)))) (q (q (q (w 0x1524097851d13e2 0x3e002860d02d2 0x152400788d50f29 0x24d4306810d0016) (w 0x34344be8993130e 0x3403880091b9a 0xc3c4c5400b800e 0x2b42a480d502a2)) (q (w 0x36402d88e701be 0x25f44c380a302c2 0x2c05c8945133e 0x1c0018009001a) (w 0x64b385110002 0x4b2001c00313ed 0x6c004866d0066 0x1400380010006))) (w 0x42 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h36 h44 h52 h58 h59 h64 h79 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z186,Z3840,Z186,Z186⟩,Z1182,(R u101 Z1933 101),Z2886⟩,⟨⟨Z506,Z4010,Z506,Z506⟩,Z1358,(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z773 79),Z4140,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1548,Z2435,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,Z1783,Z2778⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,Z1214,(R u37 Z1972 37),Z2911⟩,⟨⟨Z562,Z4046,Z562,Z562⟩,Z1421,(R u108 Z2269 108),Z3241⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4167,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1580,Z2571,Z3447⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,(R u21 Z1077 21),Z1854,Z2812⟩,⟨⟨Z391,Z3925,Z391,Z391⟩,Z1230,Z2026,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z648 79),Z4074,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1444,Z2332,Z3297⟩,⟨Z925,Z1606,Z2630,Z3514⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z1894 101),Z2850⟩,⟨⟨(R u65 Z447 65),Z3953,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨⟨Z720,(R Z4108 u36 36),Z720,Z720⟩,Z1529,Z2375,Z3316⟩,⟨Z957,Z1647,Z2681,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R u106 Z1749 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1191,(R u101 Z1937 101),Z2892⟩,⟨⟨Z520,Z4018,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2201 108),Z3204⟩,⟨⟨(R u79 Z805 79),Z4147,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1552,(R (R Z2459 u16 16) u64 64),Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1048 21),Z1798,Z2793⟩,⟨⟨(R u79 Z334 79),Z3896,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1218,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4056,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1426,(R u37 Z2281 37),Z3258⟩,⟨Z896,(R u79 Z1585 79),(R Z2588 u122 122),Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u108 Z1861 108),Z2823⟩,⟨⟨Z401,Z3933,Z401,Z401⟩,(R u57 Z1245 57),Z2043,(R u121 Z3027 121)⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,(R u21 Z1461 21),Z2345,Z3302⟩,⟨Z930,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2642,Z3521⟩⟩,⟨⟨⟨Z152,Z3824,Z152,Z152⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨Z462,Z3960,Z462,Z462⟩,Z1316,(R u121 (R u106 Z2100 106) 121),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z751 79),(R Z4112 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1536,Z2385,Z3321⟩,⟨Z968,Z1653,Z2685,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z1754,Z2766⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,Z1197,(R u101 Z1941 101),Z2899⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,Z1375,(R u108 (R u106 Z2260 106) 108),(R Z3209 u122 122)⟩,⟨⟨Z814,Z4154,Z814,Z814⟩,Z1558,(R u57 Z2490 57),Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z1811,Z2797⟩,⟨⟨(R u79 Z344 79),(R Z3906 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4060,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1430,Z2299,Z3262⟩,⟨Z901,(R u79 Z1589 79),(R Z2593 u122 122),Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3782,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u37 Z1875 37),Z2832⟩,⟨⟨Z405,Z3942,Z405,Z405⟩,(R u121 Z1268 121),Z2050,(R u121 Z3038 121)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4087,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u85 Z1478 85),(R u106 Z2362 106),Z3306⟩,⟨Z941,Z1637,Z2646,Z3545⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,(R u85 Z1157 85),(R u37 Z1908 37),Z2863⟩,⟨⟨(R Z484 u42 42),Z3988,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1328,(R u108 (R u106 Z2147 106) 108),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z756 79),Z4128,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1540,Z2394,Z3327⟩,⟨Z972,Z1657,Z2689,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,(R u106 Z1758 106),Z2770⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,Z1202,(R u37 Z1960 37),Z2907⟩,⟨⟨(R u79 Z550 79),Z4037,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1390,(R u108 (R u106 Z2264 106) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4162 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1571,(R (R Z2562 u52 52) u58 58),Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z1848,Z2803⟩,⟨⟨Z372,(R Z3915 u60 60),Z372,Z372⟩,Z1226,Z2011,(R u121 Z2939 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4067 u36 36),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1438,(R u101 Z2317 101),Z3293⟩,⟨Z921,(R u79 Z1596 79),(R (R Z2616 u52 52) u59 59),Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z2840⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,Z2059,(R u108 Z3097 108)⟩,⟨⟨Z707,(R Z4104 u36 36),Z707,Z707⟩,(R u85 Z1490 85),Z2371,Z3311⟩,⟨Z946,Z1642,Z2677,Z3566⟩⟩,⟨⟨⟨Z179,Z3832,Z179,Z179⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z502,Z4000,Z502,Z502⟩,(R Z1338 u122 122),(R u108 (R u106 Z2158 106) 108),Z3155⟩,⟨⟨(R u79 Z762 79),Z4134,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1544,(R u79 Z2424 79),Z3337⟩,⟨Z983,(R u37 (R u1 Z1677 1) 37),Z2695,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z188,Z3841,Z188,Z188⟩,Z1187,(R u101 Z1934 101),Z2887⟩,⟨⟨Z512,(R Z4011 u60 60),Z512,Z512⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z774 79),Z4141,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1549,Z2437,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,Z1785,Z2790⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3884,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1215,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z565,(R Z4047 u60 60),Z565,Z565⟩,Z1422,(R u108 Z2274 108),Z3245⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1582 79),Z2574,Z3449⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,(R u21 Z1079 21),(R u108 Z1855 108),Z2813⟩,⟨⟨Z393,(R Z3928 u36 36),Z393,Z393⟩,Z1235,Z2031,(R u121 Z2944 121)⟩,⟨⟨Z650,Z4075,Z650,Z650⟩,Z1445,Z2333,Z3299⟩,⟨Z927,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2636,Z3515⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R u21 Z1131 21),(R u101 Z1895 101),Z2851⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z721,(R Z4109 u36 36),Z721,Z721⟩,Z1530,Z2379,Z3317⟩,⟨Z959,Z1648,Z2682,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),Z1750,Z2753⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,Z1193,(R u101 Z1938 101),Z2893⟩,⟨⟨Z521,Z4019,Z521,Z521⟩,Z1369,(R u108 Z2205 108),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z806 79),(R Z4151 u60 60),(R u79 Z806 79),(R u79 Z806 79)⟩,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1052 21),Z1801,Z2794⟩,⟨⟨(R u79 Z335 79),Z3900,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1219,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4057,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1427,(R u37 Z2284 37),Z3259⟩,⟨Z897,Z1586,(R Z2589 u122 122),Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3776,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u108 Z1862 108),Z2824⟩,⟨⟨Z402,Z3936,Z402,Z402⟩,(R u57 Z1248 57),Z2044,(R u121 Z3028 121)⟩,⟨⟨Z689,(R Z4079 u36 36),Z689,Z689⟩,(R u21 Z1462 21),(R Z2350 u42 42),Z3303⟩,⟨Z932,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2643,Z3522⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,(R u21 Z1143 21),Z1905,Z2858⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,Z1319,(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z753 79),(R Z4113 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1537,Z2387,Z3322⟩,⟨Z969,Z1654,Z2686,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R u106 Z1755 106),Z2767⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,Z1199,Z1957,Z2900⟩,⟨⟨Z541,(R Z4031 u60 60),Z541,Z541⟩,Z1384,(R u108 (R u106 Z2261 106) 108),(R Z3210 u122 122)⟩,⟨⟨Z817,(R Z4156 u60 60),Z817,Z817⟩,Z1560,(R u121 Z2516 121),Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z1813,Z2798⟩,⟨⟨(R u79 Z346 79),Z3908,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1223,(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨⟨(R u108 Z610 108),Z4061,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1431,(R u101 Z2304 101),Z3263⟩,⟨Z903,(R u79 Z1591 79),Z2594,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3783,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1878 37),Z2837⟩,⟨⟨Z406,Z3943,Z406,Z406⟩,(R u121 Z1271 121),Z2053,(R u121 Z3040 121)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4097 u60 60),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u85 Z1481 85),Z2365,Z3307⟩,⟨Z943,Z1638,Z2674,Z3546⟩⟩,⟨⟨⟨Z174,Z3829,Z174,Z174⟩,(R u85 Z1159 85),(R u37 Z1909 37),Z2869⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,Z1331,(R u106 Z2152 106),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z757 79),Z4129,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1541,Z2399,Z3328⟩,⟨Z979,Z1658,Z2690,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1036,Z1761,Z2771⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1203,(R u37 Z1961 37),Z2908⟩,⟨⟨Z554,(R Z4038 u36 36),Z554,Z554⟩,Z1391,(R u108 (R u106 Z2265 106) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4163,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1574 u15 15),(R (R Z2563 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u108 Z1849 108),Z2804⟩,⟨⟨(R Z377 u16 16),Z3916,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,Z2019,(R u121 Z2940 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4069,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1440,(R u101 Z2322 101),Z3294⟩,⟨Z922,Z1597,(R (R Z2618 u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z1890 101),Z2841⟩,⟨⟨(R u65 Z437 65),(R Z3949 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2062,(R u108 Z3098 108)⟩,⟨⟨Z709,(R Z4105 u36 36),Z709,Z709⟩,(R u85 Z1493 85),(R u106 Z2372 106),Z3313⟩,⟨Z953,Z1643,Z2678,Z3568⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,(R u85 Z1170 85),(R u37 Z1914 37),(R Z2883 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4002,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1339 u122 122),(R (R u106 Z2168 106) u122 122),Z3158⟩,⟨⟨(R u79 Z763 79),Z4137,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1545,(R u79 Z2427 79),Z3339⟩,⟨Z985,(R u37 (R u1 Z1678 1) 37),Z2696,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,Z1189,(R u101 Z1935 101),Z2888⟩,⟨⟨Z515,(R Z4012 u60 60),Z515,Z515⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3187⟩,⟨⟨(R u79 Z775 79),Z4142,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1550,(R (R Z2456 u44 44) u64 64),Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R Z1788 u36 36),Z2791⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1216,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,Z1424,Z2276,Z3246⟩,⟨Z883,Z1583,Z2580,Z3451⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u108 Z1858 108),Z2814⟩,⟨⟨Z396,Z3930,Z396,Z396⟩,(R u57 Z1239 57),(R Z2033 u36 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z660 79),(R Z4076 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1446,Z2343,Z3300⟩,⟨Z928,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2639,Z3517⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,(R u21 Z1133 21),(R u101 Z1896 101),Z2852⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2083 57),(R u57 Z3112 57)⟩,⟨⟨Z722,(R Z4110 u36 36),Z722,Z722⟩,Z1532,Z2382,Z3318⟩,⟨Z962,Z1650,Z2683,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),(R u106 Z1752 106),Z2764⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,Z1195,(R u101 Z1939 101),Z2894⟩,⟨⟨Z522,(R Z4022 u36 36),Z522,Z522⟩,Z1372,(R u108 (R u106 Z2251 106) 108),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z811 79),Z4152,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1554,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1808,Z2795⟩,⟨⟨Z336,Z3902,Z336,Z336⟩,Z1220,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4058,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1428,(R u37 Z2285 37),Z3260⟩,⟨Z898,(R u79 Z1587 79),(R Z2591 u122 122),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3778,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u108 Z1864 108),Z2829⟩,⟨⟨Z403,(R Z3937 u60 60),Z403,Z403⟩,(R u57 Z1251 57),Z2047,(R u121 Z3029 121)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4080 u36 36),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u21 Z1467 21),(R Z2354 u42 42),Z3304⟩,⟨Z934,Z1633,Z2644,Z3524⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,(R u21 Z1144 21),(R u37 Z1906 37),Z2859⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,Z1322,(R u108 (R u106 Z2144 106) 108),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z754 79),Z4124,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1538,Z2388,Z3323⟩,⟨Z970,Z1655,Z2687,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1026,(R u106 Z1756 106),Z2768⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,Z1200,Z1958,Z2901⟩,⟨⟨(R u79 Z544 79),Z4033,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1388,(R u108 (R u106 Z2262 106) 108),Z3211⟩,⟨⟨Z819,(R Z4157 u60 60),Z819,Z819⟩,Z1562,Z2537,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),Z1817,Z2799⟩,⟨⟨(R Z349 u69 69),Z3911,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨⟨Z618,(R Z4062 u60 60),Z618,Z618⟩,Z1433,(R u101 Z2310 101),Z3291⟩,⟨Z906,Z1592,Z2613,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u37 Z1879 37),Z2838⟩,⟨⟨(R u1 Z408 1),Z3945,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),Z2056,(R u121 Z3041 121)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4098 u60 60),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u85 Z1482 85),(R u106 Z2367 106),Z3308⟩,⟨Z944,Z1639,Z2675,Z3563⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,(R u85 Z1166 85),(R u37 Z1910 37),Z2875⟩,⟨⟨(R u106 Z492 106),(R Z3993 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1336 u122 122),(R u108 (R u106 Z2154 106) 108),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z759 79),(R Z4130 u60 60),(R u79 Z759 79),(R u79 Z759 79)⟩,Z1542,(R u79 Z2417 79),Z3331⟩,⟨Z980,(R u37 (R u1 Z1666 1) 37),Z2691,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z1037,Z1765,Z2776⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1205,(R u37 Z1969 37),Z2909⟩,⟨⟨(R u79 Z555 79),Z4040,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1392,(R u108 Z2266 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1577 u15 15),(R (R Z2565 u52 52) u58 58),Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z1852 108),Z2806⟩,⟨⟨(R Z378 u16 16),Z3922,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,Z2020,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z645 79),Z4070,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1441,Z2325,Z3295⟩,⟨Z923,(R u79 Z1598 79),Z2626,Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u101 Z1891 101),Z2842⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,Z2063,(R Z3100 u122 122)⟩,⟨⟨Z718,(R Z4106 u36 36),Z718,Z718⟩,Z1496,(R u106 Z2373 106),Z3314⟩,⟨Z954,Z1644,Z2679,Z3569⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,(R u85 Z1171 85),(R u37 Z1915 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4004,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1340 u122 122),Z2170,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z765 79),(R Z4138 u60 60),(R u79 Z765 79),(R u79 Z765 79)⟩,Z1546,(R u79 Z2428 79),Z3341⟩,⟨Z986,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,Z1190,(R u101 Z1936 101),Z2889⟩,⟨⟨Z516,Z4014,Z516,Z516⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3200⟩,⟨⟨(R u79 Z776 79),(R Z4145 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1551,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1046 21),Z1797,Z2792⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,Z1217,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4053 u36 36),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1425,(R u37 Z2278 37),Z3252⟩,⟨Z894,Z1584,Z2586,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u108 Z1859 108),Z2815⟩,⟨⟨Z400,Z3931,Z400,Z400⟩,(R u57 Z1242 57),(R Z2034 u36 36),(R u121 Z3026 121)⟩,⟨⟨(R Z669 u69 69),Z4077,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1447,Z2344,Z3301⟩,⟨Z929,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2641,Z3519⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,(R u21 Z1140 21),(R u101 Z1898 101),Z2855⟩,⟨⟨Z460,(R Z3958 u60 60),Z460,Z460⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨⟨Z723,(R (R Z4111 u36 36) u60 60),Z723,Z723⟩,Z1533,Z2383,Z3319⟩,⟨Z967,Z1651,Z2684,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R u106 Z1753 106),Z2765⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,Z1196,(R u101 Z1940 101),Z2896⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,Z1373,(R u108 (R u106 Z2252 106) 108),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z813 79),Z4153,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1557,Z2488,Z3403⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),Z1810,Z2796⟩,⟨⟨(R u79 Z343 79),Z3903,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1221,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4059,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1429,(R u37 Z2296 37),Z3261⟩,⟨Z899,Z1588,(R Z2592 u122 122),Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),Z1867,Z2830⟩,⟨⟨Z404,Z3938,Z404,Z404⟩,(R u121 Z1265 121),Z2049,(R u121 Z3036 121)⟩,⟨⟨(R Z693 u16 16),Z4086,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u85 Z1475 85),(R u106 Z2361 106),Z3305⟩,⟨Z936,Z1635,Z2645,Z3525⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1156 85),(R u37 Z1907 37),Z2862⟩,⟨⟨Z473,Z3986,Z473,Z473⟩,Z1325,(R u108 (R u106 Z2145 106) 108),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z755 79),Z4125,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1539,Z2390,Z3325⟩,⟨Z971,Z1656,Z2688,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1029,Z1757,Z2769⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,Z1201,(R u37 Z1959 37),Z2906⟩,⟨⟨Z546,Z4035,Z546,Z546⟩,Z1389,(R u108 (R u106 Z2263 106) 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z829,Z4158,Z829,Z829⟩,Z1566,Z2541,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),(R u108 Z1846 108),Z2802⟩,⟨⟨Z353,Z3914,Z353,Z353⟩,Z1225,Z2009,(R u121 Z2938 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4064,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1435,(R u101 Z2311 101),Z3292⟩,⟨Z920,(R u79 Z1595 79),(R (R Z2615 u52 52) u59 59),Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z429,Z3946,Z429,Z429⟩,(R u121 Z1277 121),Z2058,(R u108 Z3095 108)⟩,⟨⟨Z698,Z4100,Z698,Z698⟩,(R u85 Z1488 85),(R u106 Z2368 106),Z3309⟩,⟨Z945,Z1641,Z2676,Z3564⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,(R u85 Z1167 85),(R u37 Z1911 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u106 Z495 106),(R Z3994 u36 36),(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1337 u122 122),(R u108 (R u106 Z2156 106) 108),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z761 79),Z4133,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1543,(R u79 Z2418 79),Z3333⟩,⟨Z982,(R u37 (R u1 Z1672 1) 37),Z2692,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1038,Z1782,Z2777⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R u37 Z1970 37),Z2910⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,Z1393,(R u108 Z2268 108),(R Z3237 u59 59)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4166 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1579 u15 15),(R Z2566 u58 58),Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u108 Z1853 108),Z2811⟩,⟨⟨(R Z379 u16 16),Z3924,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1229,Z2025,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z647 79),Z4072,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1443,Z2329,Z3296⟩,⟨Z924,(R u79 Z1599 79),Z2627,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1892 101),Z2849⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2064,Z3105⟩,⟨⟨Z719,(R Z4107 u36 36),Z719,Z719⟩,Z1527,(R u106 Z2374 106),Z3315⟩,⟨Z956,Z1645,Z2680,Z3570⟩⟩,⟨⟨⟨Z183,Z3839,Z183,Z183⟩,Z1180,(R u101 Z1932 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4008,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1341,Z2188,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z771 79),Z4139,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1547,Z2429,Z3351⟩,⟨Z988,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
