import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2691951 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 14430134419) (lf 210014908956734)) (node (lf 43432789811215) (lf 3557187603) (lf 6376054815) (lf 3326251)) (node (lf 118209782145171) (lf 103916399665309) (lf 62129454227497) (lf 3457393)) (node (lf 53330676293661) (lf 118211393151111) (lf 141303419363505) (lf 138548935098396))) (node (node (lf 13221568645) (lf 15906349229) (lf 122060220711062) (lf 3162371)) (node (lf 1812111379) (lf 1098981675319574692) (lf 6510321697) (lf 3375425)) (node (lf 84122707067016) (lf 9298010295745849426076) (lf 1080992019110461608) (lf 3375485)) (node (lf 125906229469349) (lf 7315628109) (lf 2056419) (lf 1474612))) (node (node (lf 11208302727) (lf 16040452239) (lf 14698569883) (lf 3522835)) (node (lf 3556974613) (lf 855784546461073558) (lf 13134550210374361710628) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 106115691372703) (lf 139104396091597) (lf 92368640737296)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 140754200461544) (lf 131954281152576))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 139103322218715) (lf 3293473)) (node (lf 30238247673863) (lf 33539064504349) (lf 131407277777063) (lf 3539301)) (node (lf 855771350710796430) (lf 106115624304816) (lf 13503521126143398363182) (lf 125354526933016)) (node (lf 10920940892388331929636) (lf 53331750395921) (lf 1711436586065690716) (lf 138553498501216)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 761925) (lf 141304224751841)) (node (lf 783713206245908614) (lf 12550840499) (lf 123710025195679) (lf 3424565)) (node (lf 118209782145159) (lf 106115557138589) (lf 13282196226605860044840) (lf 3391859)) (node (lf 87046200935750735069642768) (lf 181425459019852) (lf 9445818464107209818288) (lf 1294366))) (node (node (lf 13221666949) (lf 7449485359) (lf 712729) (lf 3252619)) (node (lf 12013707411) (lf 1098981675319459988) (lf 140752589668572) (lf 3506497)) (node (lf 32437673631771) (lf 35738356211743) (lf 62129722662989) (lf 3473789)) (node (lf 810742502202318980) (lf 15906513101) (lf 1859763) (lf 1490998))) (node (node (lf 13355835527) (lf 35737416605737) (lf 6510321755) (lf 3293463)) (node (lf 86321931657363) (lf 94905178124558541550665754) (lf 8707908163813707907236) (lf 3490133)) (node (lf 846763051944411276) (lf 864796144299327662) (lf 139104127590573) (lf 123154966773776)) (node (lf 100616656707719) (lf 16040730831) (lf 2056315) (lf 1835104))) (node (node (lf 756688309476966532) (lf 132504104607917) (lf 123709890863261) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 35738221977629) (lf 1071984270166999206) (lf 3457383)) (node (lf 18144022470681) (lf 140750441922736) (lf 131407143362735) (lf 138548666662936)) (node (lf 128104447402121) (lf 123709085573265) (lf 14020088513050138345532) (lf 138553766936676)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 1531274456344330260) (lf 141304224555201)) (node (lf 97316511015049) (lf 837769598330101906) (lf 122610245099679) (lf 3359031)) (node (lf 2214797335) (lf 139101174472861) (lf 136905372803303) (lf 3375481)) (node (lf 29139809902597) (lf 14631420108) (lf 1007667) (lf 126454441230366))) (node (node (lf 2617319431) (lf 11879702695) (lf 991257) (lf 3326211)) (node (lf 14161240211) (lf 1396146124410372118) (lf 1859683) (lf 3162439)) (node (lf 87421711769747) (lf 4228341815) (lf 68726792429645) (lf 3408255)) (node (lf 30239724216359) (lf 15906611405) (lf 16712114405) (lf 131953610063926))) (node (node (lf 1122313) (lf 62125695639569) (lf 6510321741) (lf 3244315)) (node (lf 99516339658901) (lf 12819325083) (lf 1892455) (lf 3375457)) (node (lf 1302559) (lf 35738356260913) (lf 1957999) (lf 138548129792016)) (node (lf 127005875298439) (lf 13893165199) (lf 1007707) (lf 2031736))) (node (node (lf 95117487743109) (lf 132503030800529) (lf 1135028616763637916) (lf 3424553)) (node (lf 87421443301511) (lf 68723839311901) (lf 1908841) (lf 3178861)) (node (lf 35736342749209) (lf 1459221259950268420) (lf 62129856946225) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 9445872513900345131228) (lf 136355548954736)))) (node (node (node (lf 4630683653) (lf 15906250925) (lf 122609976533143) (lf 141303419248833)) (node (lf 936845489248256136) (lf 1387137825643986964) (lf 1843297) (lf 3522871)) (node (lf 84122774184073) (lf 139100905906333) (lf 132506789388457) (lf 3473785)) (node (lf 55528894275589) (lf 7315529805) (lf 2056437) (lf 1376296))) (node (node (lf 4764917767) (lf 11745419407) (lf 8255135771) (lf 3514795)) (node (lf 3556941843) (lf 104465887019174) (lf 1876069) (lf 3162443)) (node (lf 981886983818403986) (lf 4228243487) (lf 13429788191944442740780) (lf 3539327)) (node (lf 56627600613383) (lf 5436465223) (lf 16443547829) (lf 117660629778496))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 68725987057693) (lf 3490077)) (node (lf 810733704834072708) (lf 1548349) (lf 13208364209916567371846) (lf 3375461)) (node (lf 86441664369572614550798350) (lf 1441187619047702560) (lf 7584211023) (lf 105563317338136)) (node (lf 1384489) (lf 8781650092566125265038) (lf 16980598971) (lf 125359358771296))) (node (node (lf 112710479093893) (lf 8855301943827497320592) (lf 53332689936415) (lf 3195179)) (node (lf 118207768879239) (lf 68723570745373) (lf 66528037642343) (lf 3285391)) (node (lf 18143888220177) (lf 56630687948871) (lf 111225344864161882050265136) (lf 125354795368476)) (node (lf 385069) (lf 712787) (lf 9335178535360133824700) (lf 385069))))) (node (node (node (node (lf 155653) (lf 1532079) (lf 761939) (lf 210014103650366)) (node (lf 87420906365063) (lf 3959873587) (lf 6375989279) (lf 3178801)) (node (lf 100615985488007) (lf 139100906021045) (lf 66527500738601) (lf 3482023)) (node (lf 35736342700049) (lf 127008023044231) (lf 9445818464107210014928) (lf 92369580261406))) (node (node (lf 10000375941) (lf 1433647) (lf 999917328870719638) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 1098981675319574676) (lf 12986944728738600452128) (lf 3408193)) (node (lf 10268885128) (lf 1564735) (lf 1117024664621465768) (lf 3391869)) (node (lf 99517413499013) (lf 7315496973) (lf 2056403) (lf 125356405981236))) (node (node (lf 13355786375) (lf 1450033) (lf 16846119067) (lf 3211543)) (node (lf 29139004465157) (lf 4228358203) (lf 13134568226422339960868) (lf 3178833)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 139104396091565) (lf 100065222246416)) (node (lf 100617059377319) (lf 7449862223) (lf 17181909236) (lf 136352327729216))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 123709890977949) (lf 3178789)) (node (lf 30238650327059) (lf 68723570860085) (lf 128108608413863) (lf 3359079)) (node (lf 999886538786652302) (lf 1153027620231151792) (lf 132507192058063) (lf 126454038577176)) (node (lf 10920940888539839889416) (lf 62128917192721) (lf 1711436586065690684) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 761877) (lf 141304224751809)) (node (lf 927837190414786694) (lf 12148170899) (lf 123710025162959) (lf 3473717)) (node (lf 7895918115861830975622) (lf 139101174472885) (lf 132506789404901) (lf 3424627)) (node (lf 1351717) (lf 1695949) (lf 9445818464106941382832) (lf 117658348077086))) (node (node (lf 13221798021) (lf 7449468967) (lf 8120885273) (lf 3260675)) (node (lf 14161191059) (lf 1499191) (lf 1153045214564942032) (lf 3522881)) (node (lf 50029859676187) (lf 4362592311) (lf 62129722662957) (lf 3539325)) (node (lf 1026915284316102788) (lf 14832738501) (lf 1728691) (lf 123157516910646))) (node (node (lf 11208417415) (lf 62126769446957) (lf 8389369947) (lf 3408153)) (node (lf 99516071190675) (lf 12819341499) (lf 9003056068993060733092) (lf 3391835)) (node (lf 990878240020267148) (lf 864796144299262110) (lf 1080994217999302828) (lf 125353990062096)) (node (lf 127005875314855) (lf 14027448463) (lf 1024123) (lf 1867876))) (node (node (lf 24740957921293) (lf 132503030833297) (lf 139103322218653) (lf 3227943)) (node (lf 87421443301523) (lf 68723839311925) (lf 1044962122311188646) (lf 3539303)) (node (lf 18144022470673) (lf 140750441906352) (lf 131957436039342) (lf 86871887822876)) (node (lf 128104447385737) (lf 132505178595473) (lf 141304224653501) (lf 131956831289446)))) (node (node (node (lf 2483101701) (lf 11879686309) (lf 1761367) (lf 141303956250849)) (node (lf 792713258540826760) (lf 1482805) (lf 122609976598687) (lf 3408183)) (node (lf 1677910025) (lf 103915996946589) (lf 132506789404841) (lf 3408249)) (node (lf 55528894308389) (lf 1679437) (lf 811059) (lf 131951999451166))) (node (node (lf 4764803079) (lf 12819243183) (lf 6376104027) (lf 3350935)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 6913040483) (lf 3211591)) (node (lf 102815008792731) (lf 4228341791) (lf 68726792429613) (lf 3441023)) (node (lf 56628003282983) (lf 14832738445) (lf 16712114357) (lf 136351656640566))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 8389402717) (lf 3277083)) (node (lf 99516071190661) (lf 16845889723) (lf 61029942616103) (lf 3490145)) (node (lf 52229017165851) (lf 35738356162593) (lf 7584211047) (lf 85772107743256)) (node (lf 819750800968704134) (lf 16040845519) (lf 1007675) (lf 2064508))) (node (node (lf 95118293082253) (lf 7084346957107568115856) (lf 1826911) (lf 3457321)) (node (lf 100615985504407) (lf 33538661785629) (lf 62129454243941) (lf 3309933)) (node (lf 35736342749201) (lf 125907840311429) (lf 62129856913457) (lf 1277980)) (node (lf 1044928033423917192) (lf 132506252353681) (lf 9445872513900345131196) (lf 138554572243056)))) (node (node (node (lf 9463472261) (lf 12684992677) (lf 122060220809414) (lf 1157563659344281792)) (node (lf 936845489248239752) (lf 1387141674136010772) (lf 6510338141) (lf 3359035)) (node (lf 84122707067016) (lf 7084401006900703232156) (lf 136904835899561) (lf 3539321)) (node (lf 10773348923201055662084) (lf 6241755205) (lf 2007267) (lf 125355600674856))) (node (node (lf 4765048839) (lf 16040452263) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 29139004497941) (lf 104465887019158) (lf 57731139264549) (lf 3195211)) (node (lf 981886983952621714) (lf 106115691405495) (lf 139104396091621) (lf 83572547584016)) (node (lf 56628540203047) (lf 6376005711) (lf 2039929) (lf 123158187999296))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 8389369933) (lf 3522845)) (node (lf 1237015) (lf 35738222026805) (lf 13208364209916567371814) (lf 3391845)) (node (lf 86441664369572614550765582) (lf 1441187619047604256) (lf 7584210991) (lf 1245208)) (node (lf 26940786663461) (lf 1712209) (lf 16846119099) (lf 126458870415456))) (node (node (lf 918828891648401540) (lf 1466419) (lf 6510338079) (lf 3244331)) (node (lf 118209782161559) (lf 106115557187765) (lf 62129454243881) (lf 3342703)) (node (lf 35736342732825) (lf 56630687883271) (lf 13577312605488242360368) (lf 126454307012636)) (node (lf 483373) (lf 745555) (lf 9445872510601273245884) (lf 483373))))) (node (node (node (node (lf 141838207991812) (lf 12483674284) (lf 679957) (lf 1720442135247568958)) (node (lf 96217938927759) (lf 3691405331) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 118208171532423) (lf 139100906021021) (lf 66528037642281) (lf 3539313)) (node (lf 53330676293657) (lf 117661570228358) (lf 9445818464107210014896) (lf 100066161770526))) (node (node (lf 11074117765) (lf 3288719399) (lf 794711) (lf 3195139)) (node (lf 10134659219) (lf 1098977826827436180) (lf 1153045214564942032) (lf 3440961)) (node (lf 10268868744) (lf 4362592315) (lf 1941613) (lf 3416479)) (node (lf 125906229502117) (lf 14027432133) (lf 2056371) (lf 131953475846196))) (node (node (lf 10134610055) (lf 35737416622121) (lf 9224371956933029675162) (lf 3227927)) (node (lf 3557007381) (lf 4094124083) (lf 9003074085041039229124) (lf 3391829)) (node (lf 103914386186389) (lf 105015911309471) (lf 132507057627309) (lf 1179664)) (node (lf 96218610196615) (lf 14027448519) (lf 16712106216) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 132503030833321) (lf 139103053766813) (lf 3260709)) (node (lf 30238650327047) (lf 68723570860061) (lf 131407143297191) (lf 3408231)) (node (lf 999903581552459926) (lf 140750441922748) (lf 132507192058031) (lf 131951596797976)) (node (lf 10920940892388331929608) (lf 12396644407632502292496) (lf 1711436586065559612) (lf 131956697071716)))) (node (node (node (lf 9798992004) (lf 7315267629) (lf 565269) (lf 141304224686305)) (node (lf 927837191354310790) (lf 12550856883) (lf 123710025162911) (lf 3506485)) (node (lf 1253401) (lf 106115557073053) (lf 136904835916005) (lf 3539315)) (node (lf 29140078370853) (lf 1794253) (lf 9445818463007429755056) (lf 123155906297886))) (node (node (lf 1105927) (lf 7449600047) (lf 991329) (lf 3293443)) (node (lf 14161207443) (lf 1396149973036711974) (lf 140752589668560) (lf 3547567)) (node (lf 10404369013426366930962) (lf 4362592303) (lf 68727060930637) (lf 3359103)) (node (lf 1026919682631049348) (lf 15906480325) (lf 1126034062429536434) (lf 125356540198966))) (node (node (lf 13355901063) (lf 35737416572945) (lf 6241869853) (lf 3424537)) (node (lf 99516339626131) (lf 12685107355) (lf 9003074083391570215076) (lf 3211615)) (node (lf 990895282651873428) (lf 860289795624386718) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 127004935774343) (lf 14966972615) (lf 8389615707) (lf 1884262))) (node (node (lf 42333143965709) (lf 106114751733905) (lf 139103053652125) (lf 3375401)) (node (lf 100615582834835) (lf 35738221912093) (lf 1071984270166769830) (lf 3260777)) (node (lf 35736342749213) (lf 6778626117) (lf 131407076245678) (lf 92369446043676)) (node (lf 792726454291169416) (lf 132506252353741) (lf 141304224522429) (lf 136354877866086)))) (node (node (node (lf 4630585349) (lf 12685025453) (lf 6376054855) (lf 141303956250817)) (node (lf 936828446616682632) (lf 1387141674136125476) (lf 1008928926708908190) (lf 3424567)) (node (lf 2214797321) (lf 139100905971885) (lf 136904835915945) (lf 3424633)) (node (lf 55528088969221) (lf 5436448837) (lf 679987) (lf 136350046027806))) (node (node (lf 1543626759) (lf 16040468655) (lf 6376087635) (lf 3416479)) (node (lf 1220629) (lf 11437260579116744491030) (lf 194620404039779) (lf 3227975)) (node (lf 120407194837147) (lf 4228309039) (lf 13429734148748914294828) (lf 3473791)) (node (lf 30239321546759) (lf 15906480269) (lf 16980549861) (lf 138550679928886))) (node (node (lf 22541666230281) (lf 91882494649641645491191824) (lf 6510321693) (lf 3326235)) (node (lf 99516339626117) (lf 12550824091) (lf 61029808365639) (lf 3514795)) (node (lf 52229017165847) (lf 11806208975238779502624) (lf 62129856897103) (lf 86871619387416)) (node (lf 1035923583082487942) (lf 14966972559) (lf 8255135803) (lf 131955757547606))) (node (node (lf 112710479126669) (lf 8855301943827497320616) (lf 6510338139) (lf 3522857)) (node (lf 118208171548823) (lf 68723570810925) (lf 66527500755045) (lf 3342701)) (node (lf 53328528793617) (lf 13691822212) (lf 13577312605488510992464) (lf 117658213859356)) (node (lf 1044931881915957384) (lf 1080978823360118928) (lf 9445872513900345000124) (lf 138555109113976)))) (node (node (node (lf 10000343173) (lf 11611185293) (lf 122060220809366) (lf 1157563658807279808)) (node (lf 1204243) (lf 103915996995749) (lf 53332690051153) (lf 3522875)) (node (lf 84122707067016) (lf 9298023808194401697964) (lf 136905372803241) (lf 3187075)) (node (lf 99517413531813) (lf 7315497029) (lf 2007251) (lf 131952670539816))) (node (node (lf 9597689991) (lf 12819226767) (lf 14967087323) (lf 3383707)) (node (lf 1946361877) (lf 100617260679318) (lf 13134568226422340206660) (lf 3244363)) (node (lf 1286173) (lf 106115691405471) (lf 132507057823949) (lf 85771570872336)) (node (lf 56628540137479) (lf 7449747535) (lf 25233924200) (lf 125357211287616))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 8389369885) (lf 3359007)) (node (lf 30238247673875) (lf 35738222026781) (lf 13208337187768711561254) (lf 3424613)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 7449927759) (lf 117657945423896)) (node (lf 22542605918217) (lf 62128917192783) (lf 138555311210682) (lf 131956428636256))) (node (node (lf 918828892453707908) (lf 3691421747) (lf 6376087639) (lf 3260715)) (node (lf 100615985488019) (lf 106115557187741) (lf 66527500754985) (lf 3375473)) (node (lf 35736342732817) (lf 1468220762757849094) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 163831125229612) (lf 679955) (lf 210014909087838) (lf 163831125229612))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 6241804309) (lf 141304224751857)) (node (lf 113810124972175) (lf 12282405043) (lf 123710025195735) (lf 3391797)) (node (lf 118209782210711) (lf 106115557138605) (lf 13282196226605860044900) (lf 3359091)) (node (lf 53330676293649) (lf 126457663250566) (lf 8892402629997261095088) (lf 105563719991326))) (node (node (lf 11074183301) (lf 4228259887) (lf 991319) (lf 3227907)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 123709958095056) (lf 3473729)) (node (lf 17044376608787) (lf 35738356211759) (lf 68727060930661) (lf 3441021)) (node (lf 125906229436549) (lf 14832771277) (lf 1859795) (lf 136351522422836))) (node (node (lf 11208351879) (lf 62126769446959) (lf 1810525) (lf 3277079)) (node (lf 3556941829) (lf 8254873627) (lf 9003074085041039229092) (lf 3424597)) (node (lf 121506572181645) (lf 105015642808479) (lf 139104127590605) (lf 117657408552976)) (node (lf 127005338443943) (lf 14966989007) (lf 17181909224) (lf 1753174))) (node (node (lf 756683911430455428) (lf 106114751766673) (lf 139103322218701) (lf 3309861)) (node (lf 47832446984199) (lf 35738221977645) (lf 1071984270166999238) (lf 3424615)) (node (lf 999903581552427150) (lf 1153027620231151792) (lf 132507191861423) (lf 136349643374616)) (node (lf 10920940892388331913224) (lf 132506252353743) (lf 14020088513050138345532) (lf 136354743648356)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 6241689621) (lf 141304224686273)) (node (lf 1187857) (lf 12282388627) (lf 123710025097375) (lf 3522869)) (node (lf 18143619768329) (lf 139101174472877) (lf 128108608659625) (lf 3252619)) (node (lf 55528357437477) (lf 1794255) (lf 1007715) (lf 125354929586206))) (node (node (lf 1543577607) (lf 7449468943) (lf 794649) (lf 3318163)) (node (lf 12013756563) (lf 1396149973036711958) (lf 140752589652176) (lf 3178821)) (node (lf 10404369013426501148690) (lf 4362592287) (lf 68727060930605) (lf 3383707)) (node (lf 1368103) (lf 13758931085) (lf 16980582645) (lf 126456051843126))) (node (node (lf 13356032135) (lf 62126769446953) (lf 68725718605853) (lf 3490073)) (node (lf 86321931657349) (lf 16845873339) (lf 9003074085041038983332) (lf 3318163)) (node (lf 990895282651824268) (lf 1581121) (lf 1135037413527748780) (lf 136349106503696)) (node (lf 127005875364007) (lf 16040714439) (lf 8389615675) (lf 1966192))) (node (node (lf 86321394720901) (lf 132504104607913) (lf 1008927827197264028) (lf 3408169)) (node (lf 118207768879251) (lf 68723839311917) (lf 1071983720075411622) (lf 3309929)) (node (lf 53328528793629) (lf 6778560517) (lf 1974385) (lf 100066027552796)) (node (lf 1044931881915957412) (lf 123709085556881) (lf 139104127525053) (lf 138553901154406)))) (node (node (node (lf 2483200005) (lf 11879686285) (lf 5839052823) (lf 141303956119745)) (node (lf 936845489248256140) (lf 1387141674136125460) (lf 1004422578034032798) (lf 3473719)) (node (lf 10330320810210796666888) (lf 139100905971869) (lf 136905372803301) (lf 3449251)) (node (lf 55528894341157) (lf 6241787981) (lf 1666398938913718322) (lf 138549069316126))) (node (node (lf 2617434119) (lf 12819226791) (lf 6376087579) (lf 3449251)) (node (lf 29139004465171) (lf 105015642742935) (lf 15504023779) (lf 3293511)) (node (lf 102815008776339) (lf 4228309023) (lf 13429788193594314162220) (lf 3506559)) (node (lf 56628540153895) (lf 1695823) (lf 16980549813) (lf 1572928))) (node (node (lf 9739988966106397196292) (lf 106114751783081) (lf 68725987057741) (lf 3440925)) (node (lf 702645114753925252) (lf 16845856923) (lf 61029808136231) (lf 3342691)) (node (lf 86441664369572614550798358) (lf 1441187619047702576) (lf 62129856897071) (lf 92369177608216)) (node (lf 1035927981531652230) (lf 16040714383) (lf 16980599003) (lf 136353804124246))) (node (node (lf 112711552868493) (lf 8855234388183685070992) (lf 6510338127) (lf 3162411)) (node (lf 100615582834823) (lf 68723570810909) (lf 57731273498665) (lf 3211631)) (node (lf 53330676293663) (lf 1630279) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 1044931881915941000) (lf 1728595) (lf 9445872513899808129212) (lf 1044931881915941000)))) (node (node (node (lf 11074084997) (lf 15906218149) (lf 118211594469526) (lf 1157561459784024256)) (node (lf 1543675923) (lf 846776247694688404) (lf 6510321745) (lf 3350935)) (node (lf 10268885140) (lf 9298023808194401632412) (lf 1117024664621465828) (lf 3219847)) (node (lf 99517145063557) (lf 5167947789) (lf 2007219) (lf 136350717116456))) (node (node (lf 10134560903) (lf 16040583343) (lf 14967070875) (lf 3211529)) (node (lf 29138736029701) (lf 104465886920854) (lf 13134568226422340206628) (lf 3293515)) (node (lf 51129237069845) (lf 106115691372719) (lf 132507057823917) (lf 86871082516496)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 140754200461544) (lf 126456722931776))) (node (node (lf 84122371432581) (lf 132503030849681) (lf 68725718491165) (lf 3440927)) (node (lf 30238650343447) (lf 68723839311931) (lf 13208364209916567142438) (lf 3457381)) (node (lf 122606218076303) (lf 106115691421873) (lf 7449927727) (lf 123155503644696)) (node (lf 57727649128487) (lf 62128917192781) (lf 2072701) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 3959857203) (lf 6376087583) (lf 3309867)) (node (lf 118208171532435) (lf 139101174472891) (lf 66528037642341) (lf 3408241)) (node (lf 53328528777233) (lf 127008023109831) (lf 141303419363565) (lf 136349911810076)) (node (lf 1433773) (lf 14698602707) (lf 210014909087806) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde0b6832906b1 0xa7e14f859f0551 0x1fe606a81a30626 0xa7a3fdc2870575) (w 0x18023fec0d5033e 0x200619b87ff8b96 0x17da36dc7250db5 0xa5a2ccc5fb0b32)) (q (w 0x17ee13e85f78182 0x2002401c72f0d21 0x1c94391480588f6 0x13242cd84ce900f) (w 0xcd40d882ac8993 0x198c33d819b03fa 0x188431386230c52 0x154c2ff44cf800a))) (q (q (w 0x53c166813a9013 0x1644157480b8296 0x123c2448390901b 0x204613e82ae901f) (w 0x1c84409c72f0e59 0x205e2f28601102b 0x3240cc5cb0902 0x45a075c0eb01e2)) (q (w 0x1bfa05ec17b017a 0x15d42f0881b900e 0x207e05d8296903b 0x208631e872d0c05) (w 0x208e2d985b70fe9 0xcf619e83430409 0x1c421a1c4b309b1 0x1a82412c72d0e5e)))) (q (q (q (w 0x1a8a1aac3551042 0x1c7c35d48218e4a 0x18f43838596904f 0x18f439686008e0f) (w 0x1c5c34448298d42 0x20b627c857a9057 0x1b12417c8030d09 0x1b5436946c58e4a)) (q (w 0x20c641086868da7 0x1cde39b86d30945 0x4be21c82c7025d 0xa62163c5cb0bf9) (w 0x16bc2e144398022 0x1b1e38b86c69067 0x17fa41ac48d0839 0xcac30048378b96))) (q (q (w 0x1a8241dc5cb1073 0x1a841ad483d8e5e 0x17fc41fc72d0c7a 0x210e39787209083) (w 0x3a2422c8030d41 0x98410246438c86 0x2126195835a908f 0x17e2425c26f06d5)) (q (w 0x1a44156484d876a 0x214639786fc909f 0x14ec2cc48538dc6 0x18be317864890ab) (w 0x1afa31cc6390cb1 0x7f41c4867f0d9e 0x19662e187d08c93 0x1f4442bc5b30f41))))) (q (q (q (q (w 0x216e14582a290b3 0x1a060fe86330d01 0x1c4a42ec59d083d 0x17d242fc6870e4a) (w 0x812430c3170b6e 0x1c3c32248638bb2 0x21962a986028c8b 0x1a1a433c2130409)) (q (w 0x15042cc48698e4a 0x1d82236c46d10d7 0xa8a436c76509fe 0x20f4396486f862e) (w 0x21c641f8602907b 0x1da2364c6d50d91 0x14942cc487388a6 0x21de38b871490eb))) (q (q (w 0x21ee2de88798d4a 0x1234210487d86b6 0x220639786e290ff 0xaf2441c5d10c01) (w 0x164430048858b56 0x22262eb8444910f 0x1292053c0a702c1 0x22361f6888b88ce)) (q (w 0x1cb233fc67f03f9 0x223e2ff885190a2 0x180a430c46b10c1 0x20fc40448918aa2) (w 0x225606881249127 0x3e444bc0ef0019 0xa1c2db886e9133 0x226e188836a90df)))) (q (q (q (w 0x1c9a44ec37f0f8d 0x1c5c393489f9056 0x228e44f85e49143 0x1a8c452c32b06b1) (w 0x9f414b86870c6a 0x172c39385e4914f 0x1792454c6890c6e 0x103414c48ab8b96)) (q (w 0x22b625f84c30b26 0x178a457c5cb0bc5 0x200c39048b1902a 0xd6425085e49167) (w 0x1a4439786a10e42 0xbac2e5832b055a 0x179445982ac8943 0xbac459c5cb0656))) (q (q (w 0x11cc2e58816916b 0x3ec15d841d0646 0x1ea413e88b2902f 0xbac0d78453102e) (w 0x22de19582ac902f 0x1a1445cc63d0d22 0x1e8440b875a9177 0x167c2d785b30fa6)) (q (w 0x179240bc5c50b3a 0x1b7445648bd88a6 0x178439386370d12 0x18543e785270a02) (w 0x114c3e587b70326 0x1e842d787d30b62 0x16bc3e985cb0b66 0x10bc3e388170b8a)))))) (q (q (q (q (q (w 0x2084391463789c6 0x22d240bc3590d13 0xc8c053482184fa 0x18c300808b001a) (w 0x47c091847300ca 0x20143c480f5083a 0x1784390863d0e5a 0x172c30a87cf0a4e)) (q (w 0x114c3e588210f6e 0x1e640e581c70f52 0x16cc2d887d30f42 0x1d6c2e2859d0b5e) (w 0xdfc02781af0c6e 0x171c271842f0f8e 0x33c09240a789c6 0x19c438b86a48c6f))) (q (q (w 0x29e21280a68e5b 0x208642488b90d41 0xa522edc5db0b59 0x5dc3aa48ad9146) (w 0xe2441386f6916b 0x1a5245cc5610def 0xab434ac7330e2e 0x1c3c31348bf8c02)) (q (w 0x230e002867b1183 0x19c2462c3150409 0xc0c46246718e2e 0x1446086bc918b) (w 0x1c8c2f248c18712 0x9f414a48c78c6a 0x232e14382a49193 0x111231ec63d109d)))) (q (q (q (w 0xab2222c13508ca 0x9f415644658b26 0xc1418c8204909f 0x58c1688348860b) (w 0x18cc318431982ce 0xd1410d82048693 0xa1c3fd82a50546 0x354066800c8c63)) (q (w 0x216e066885a8c67 0x2336280819303c1 0x1782467c28d0409 0xcac42748d18b96) (w 0x23562eb85ac91a7 0x11ec46bc337117d 0xcec1b248d98b96 0x237616c836691b7))) (q (q (w 0x237e3d685270f61 0xa5c470c83106b1 0x162c10c858291c7 0x178a2a7c5830a9e) (w 0x14bc2f1458b8d12 0x239e2b885e291cb 0x1c9a474c5b30b81 0x189c00246c78d8e)) (q (w 0x16c426246278c52 0x8dc11883628c53 0x23ae099816486c7 0x23b63e585270f9d) (w 0x176a477c0db0565 0xe742f045db87fe 0x23ce14382a091e3 0x1a6233ac63b0ce9))))) (q (q (q (q (w 0x71c10246998c76 0x18ee31d868e91eb 0x23ca461c8c303f9 0x19ec0fe48f7834a) (w 0x23e62c784bc8cf7 0x81235ec6bd0711 0xc0410248fb85f6 0x1c0c38048fd8626)) (q (w 0x233612788cc8e03 0xa8a47fc0270545 0x2bc14849018436 0x240e2c88838815f) (w 0x53a482c3e30e89 0x1524263490780de 0x188c31080049213 0x188e38186728c43))) (q (q (w 0x19ce31a87231155 0x2436452890b8d46 0x1932487c1350721 0x9f4158464d8e2e) (w 0x244e19b87929223 0x179248ac073012d 0x1c8c48bc2970b22 0x25a31ac6350d0e)) (q (w 0x172c2f3468784d6 0x1a44397866c8bcf 0x1c8e13e88d88d23 0xa5246cc329109d) (w 0x149c2f048e191c2 0xb5c16a85ac9233 0x14bc17a85e285af 0xe2441386cc9237)))) (q (q (q (w 0x209e166831c8d9b 0xd7248ec2390115 0x16cc2e2491f849a 0x23ee18388fa9243) (w 0x15da491c21b063d 0xa5a492c5fd10a2 0x2114159482f905e 0xf44487492786b6)) (q (w 0x24a6407816702ca 0x1802495c3c5094d 0xaea496c481065e 0x164c25f492f81e6) (w 0x1b74499c2991263 0x1c9c35687170d1e 0x103c14c468f8e56 0x178425f84c30b26))) (q (q (w 0x64c39086850db2 0x23249ac5270a02 0x223c2bb49378472 0x24e62d985c2911f) (w 0x17cc2d282130541 0x154c2fe493b8432 0x4a40958648927b 0x2506428857a927f)) (q (w 0x1c5c39949438bfa 0x251e30985c0928b 0x8041a549498a22 0x12dc275494b83fe) (w 0x42a4a7c50d129b 0x170a085c009000e 0x254e2d989518c2e 0x178c4aac8a10db9))))))) (q (q (q (q (q (q (w 0x2566245841a92af 0x23fe14388ff11e5 0x256e1ff84870835 0x25760808401083d) (w 0x16324afc1010019 0x1d12270c58909c2 0xc34102496180aa 0x118c09d42fd85fa)) (q (w 0xdac10b8149029e 0x178c42186e292c7 0x210e259852709b6 0x80414481ab0541) (w 0x13402782bc92cb 0x25a61e7856a92cf 0x25ae2ae855f0c91 0x19224b6c23703a9))) (q (q (w 0x14bc198833508fa 0x17fc2fe83bb0732 0x1bf4399857b0aee 0x1b8c373872f0e2e) (w 0x154c2e581b709be 0x1b8e020812288fb 0xaf415d896712d9 0x210a4b6c0fb083e)) (q (w 0xa92421c5cb0aa6 0x25be0698125003e 0xbf24b8c55309b1 0x25ce1b4836b067e) (w 0x97410282fd11b5 0x15da46dc97304d2 0x163c26c49758aa6 0x104436385e892ef)))) (q (q (q (w 0x1b72363c36d0a62 0x251437346dd8e2e 0x250e2e58942928b 0x12b2374c7030dd1) (w 0x122c2564979891a 0x11a4257497b87ce 0x118c254497d87da 0x3dc0ea497f890e)) (q (w 0x260615c82bb0462 0xaf24c1c5270bc5 0x261607d841f09c6 0x47a36fc7030dbd) (w 0x1712381c123003a 0x262628689878b62 0x184c4c5c5110b8d 0xa8c1658922931b))) (q (q (w 0x34414f4923854a 0x26461188368931f 0xcec19f82690409 0xae24c9c36506d6) (w 0x228438a4995839e 0x228619d82048e2b 0x265e00e801f053d 0x17ca4ccc4fd0f99)) (q (w 0x8cc433499b8a76 0x267602184ea90cf 0xa8c154828910cd 0x206c2be42a986d6) (w 0x16a4150499f8bc2 0xea425749a18b36 0xd261a480049347 0x5040a1806b127d))))) (q (q (q (q (w 0x121c210406b82d6 0x269e2e5899e934b 0x1fc49f82f900d5 0x197c0ad81570102) (w 0x13aa03fc16b0cae 0xd92040c4b70a16 0x197e16c86578646 0x59a49fc1d10579)) (q (w 0xb2c1a549a9810a 0x26ae19788188697 0xc7a4d6c45d0bc9 0x69c152431f8406) (w 0xf6c25649af8b72 0x26ce11d82b89363 0xa1c3fd82370579 0xd562a98354936b))) (q (q (w 0xd2a4dbc4b309b5 0xa924dcc7fb136a 0xcbc1aa49019202 0xc8c15f43558902) (w 0x9343a649bb835e 0x1ab435549bd849e 0x26fe11882be8d57 0x26e213ac21304e9)) (q (w 0xa1c15189b50c62 0x10402380929383 0x1f3c12887449387 0x2c00380d6938b) (w 0x272602582b8938f 0x12a2373c7170dcd 0xbfc10249cb88e6 0x80c19049cd861e)))) (q (q (q (w 0x12dc273432183fe 0xcfc4df8368939f 0x22c645887fe937f 0x24b24e5c4471395) (w 0xbc43bd492d8b96 0xbc43b949d18fde 0xcbc41f49d38fa6 0x14143e7483f925a)) (q (w 0x17c42d084cc93ab 0xc2c154836493af 0x9410e81aa8553 0x8760238936804b) (w 0x23ca48ec0471239 0x16cc46549378b66 0x2be16a80ae9197 0x275a16ac5b51211))) (q (q (w 0xc5449d49098b6a 0x210e27988429277 0x18c2363c45b0d8d 0x8044b14631936a) (w 0x11f627d847c92c7 0x12316c62d0009 0x18ac00246258c4a 0x28e32080a2800b)) (q (w 0x7f2315c67703f9 0x19f40fe46418cf2 0x19de34d82c883fb 0xe22164c69d0591) (w 0x1aec1c446798d72 0x1a6e35f83888cfb 0x10ea1c4c6c10711 0x1b5c25a443b8d96)))))) (q (q (q (q (q (w 0x1a763848596896b 0x165a35cc70b0b2d 0x1cbc32e45978e1a 0x19de39786768cbb) (w 0x1a7221dc7250875 0x1c5c35c469d8e4a 0x193e36a864e8d73 0x28a32dc6ad0cb5)) (q (w 0x1ab416440a38d5a 0x1ab638e86b08593 0x19e2315c71d0c55 0x1c7c31246798e3a) (w 0x190638f86408c4b 0x19aa33ec71f0cf9 0x1c3c35a466b8e1e 0x199637c86648d63))) (q (q (w 0x1235ac6f90dd9 0x1be40fe40058df2 0x1986367866083fb 0x18b235bc6cf0d6d) (w 0x1b3c34d462d8d9e 0x195634f86548d37 0x24ea34fc5b311fd 0xc344b146bb8b6e)) (q (w 0x1afe0c98932861b 0x1b0607b80ed0019 0x21f2365c1930985 0xbac3c046cf865e) (w 0x140c3e546d585d2 0xa0413f88c28daf 0xa6c14b81910ddb 0x240400f81aa8df3)))) (q (q (q (w 0x24c414a4709854a 0x1cac393863b0dba 0x64c28085270bc6 0x1c360e584ea8e17) (w 0x1c3e2a582210be9 0xa5a13cc23304f1 0x1c5e13e85bd10be 0x1c762de887906b1)) (q (w 0xe74324471f865e 0x1c9625f84c1041a 0x1fda397c25310f9 0x13fc3e5485f90f6) (w 0x1c3e38785f090f7 0x1ea243ec3e70949 0x12fa47fc7890652 0xa542c7868b0dbe))) (q (q (w 0x149c0c985010e16 0x96c13388a09267 0xda2450c36b06ca 0x273412d893b867e) (w 0x164449949639142 0x8f4049470b8e16 0x9c15049338466 0x8144b2828913af)) (q (w 0xdac1b286bb0466 0xfec46049658552 0x86443148c187fa 0x230a431c5990bea) (w 0x25920d9c1b30372 0x8120dcc30b0b6e 0x189a4b2c26704b6 0x11d444149d981ba))))) (q (q (q (q (w 0x276e2d1841e9107 0xd724eec1b7136d 0xffc22249df849e 0x2ca222c5d70922) (w 0xaea2ebc40101fe 0x278e08389e18682 0x14043f349e5850e 0x17642fa49e78a0a)) (q (w 0x84e10981aa93d3 0x13724f5c4730c01 0x12cc4b849ed836e 0x27be0da82b092e3) (w 0x27c604180730125 0x27624f9c3330c01 0x37c15749d981c2 0x27de2e5898293eb))) (q (q (w 0x17924fcc4930841 0x149c46849fb8b9e 0x27fe084895e93fb 0x280611382290bfd) (w 0x19e633c86f10a6d 0x95612a862b0d05 0xa8a29bc20d0a6d 0x164c26e4683850e)) (q (w 0x281611382ac9407 0x13724fdc2df13f5 0x8944db4a078072 0xdc5034a098452) (w 0x282e25984bc940f 0x28362db830b11e5 0xd62507c5d30c01 0x23e42f14a11864a)))) (q (q (q (w 0x285600b81e29427 0x14e0ca805303cd 0x108250bc1070581 0x36c50cc37708e6) (w 0x28762e985fe9437 0xfac2b1837f07b1 0x14d21f5c493010e 0x158250fc69b0de6)) (q (w 0x1ac435e46fb8df6 0x284616f8a109443 0x1cb61ad872d03c9 0xd62511c6ab06b1) (w 0x17642fc48299052 0x289e0838794944b 0x200c4098903055d 0x12fc2c785e89207))) (q (q (w 0x17844aa84bc9453 0x13724aac531072a 0x12cc27b89dd0782 0xddc2104a2b836e) (w 0x22aa517c0db145b 0x17642f94817902e 0x23cc34f81aa9463 0x150c2f941ab8b66)) (q (w 0x6aa519c205118a 0x1fec4dc81ab9296 0x162e2c583589373 0x11d623b84750d79) (w 0x81231ec63d0cd9 0x13aa51ac26904ba 0x25a51bc4230b4e 0x200c1574a3984be)))))))) (q (q (q (q (q (q (q (w 0xcac4814a3b8d42 0x139c11d81d29207 0x11ec4384a3d89d6 0x6dc4934a3f865e) (w 0x1cb60db872c9483 0x10824ebc9d70545 0x172c44948ef91de 0x290e200800c9127)) (q (w 0x170a522c075029d 0xca4157460b8c16 0xec1be4a4781be 0x27640de82b09493) (w 0x292e33f867b0c5a 0x29361de83b909b1 0x293e04c801b012d 0xe12528c2eb0bc5))) (q (q (w 0x106602683cd0832 0x5940b1823d0115 0x154c2e5892494a7 0x29563048832924b) (w 0x8c1d9814700f9 0x8e04a8099042e 0x51e29385cb111d 0x85e30885b70551)) (q (w 0x17c2154c60d0be1 0x2c03343b38a76 0x1c0c08f812301b2 0x273451a893a911f) (w 0x47a52bc99305fe 0x10c1c34a5981f6 0x107420f848b14b7 0x297e07a883494bb)))) (q (q (q (w 0x13224cec0411339 0x149425e44c98a7a 0x298e07d841c94c3 0x295a463c8c70e61) (w 0x17c0924a578c1e 0x182a533c0cf14cb 0x181c2e1460b8b5e 0x221420f4a698b5e)) (q (w 0xf341c34a6b81f6 0x29b6200841f083a 0x3c602c80f10245 0x29be197847b10c9) (w 0x29c602880db0241 0x29ce02c80f90245 0x29d608f803f0249 0x59a53bc0210249))) (q (q (w 0x694263408b8116 0x29c274453f8a7e 0xd1c4974a7989ce 0x29f625b84c694f7) (w 0x33c08dc05f0235 0x143425b862894ff 0x21411880928c53 0x26ce11f89b29503)) (q (w 0x272614389c90ff5 0x29e2541c04b03a9 0x1702542c50d096e 0x21442ba4a878a1a) (w 0x2a262a9893d10a3 0x752545c33b10cd 0x2a2c4794a8d8462 0x2a3e4a285fe9517))))) (q (q (q (q (w 0x26ba189c31311ed 0x12344dc4a9181aa 0xa1c4b381090842 0x12cc27984be9527) (w 0x2a5e19582ae952b 0x12a254cc2eb0e15 0xbc440b4a9b8c2e 0x2a7622e816d0652)) (q (w 0x2292473c8e70bfd 0xfcc25548a58302 0x117440b4a9f8c1a 0x122c4954aa185e2) (w 0x1e603c880a9257 0x19ce2de86730e25 0x12b21e5c3cb02cd 0x31414b480b87d2))) (q (q (w 0xb3418481389547 0x2a962a385f8859b 0x33c0a7801b0239 0x21863048860954f) (w 0x107a554c63b0dc1 0x27d2555c41d079a 0x1cac45549f584fa 0x2abe126835a955b)) (q (w 0x171a558c5b30545 0xcdc4fa4ab38c2e 0x2ad630985c693eb 0x2ade20d804d0839) (w 0x17121c0c3810841 0x14ec2634ab98b36 0x1bac34c88b69577 0x2afe0db88be957b)))) (q (q (q (w 0xa5a560c27d052d 0xcf41b04ac385d2 0xece2da83b2958b 0x1662563c5a3156d) (w 0x5c41ac49a39346 0x2b2e38885bc9593 0x32c14584010165 0x14ec5184acd81de)) (q (w 0xe0607c83809463 0x12dc2654acf8916 0x2226243888895a3 0xd5a4cdc5b51335) (w 0xbbc4724ad38656 0x2b5613e8a9691cb 0x15324b8c4f312e1 0x13c42e24ad78442))) (q (q (w 0x2b6e28a85c495b3 0x1b3a56ec18106b1 0xffc20e4adf82e6 0x2b8e14782bc95c3) (w 0x2b962d786070b81 0x1c7a573c5ab0575 0x10c5354ae985d2 0xe3424a4aeb8082)) (q (w 0x2bb62888ae4892b 0x2bbe14385b90549 0x108420e83831485 0x2bc628b89869487) (w 0xa8211ac2350ad5 0x211a579c1a10512 0x10cc1c4484784ae 0xac0d44af58742)))))) (q (q (q (q (q (w 0x61c0bb873e95ef 0x22d60c288b495f3 0x289610283051449 0x2bee05c80c70691) (w 0x222623083ff1111 0x2bd257ec2d10271 0xa5c2f180170692 0x7b257fc2950bca)) (q (w 0xa5a580c027003a 0x2bf40b146ed8dda 0x2c1617a85e49607 0xc72583c0fb0841) (w 0x248218ec1ff0406 0x26144b64b098a2a 0xbc40b6871c930b 0x2c360b6871e9617))) (q (q (w 0xd62587c59d0165 0xfcc04c4b1182da 0x2c5657581229627 0x17ca565c8031595) (w 0x17fa58bc4670a96 0xeb41ba4b198d2a 0x2c7640988009637 0x2bce2dc82fb15e5)) (q (w 0x21d258fc5050b79 0xf1c257487585b2 0x2c861978358878f 0x25b210cc2190a95) (w 0x4924b6c59d0b3e 0x2b2c4274b2380c6 0x2c9e1f98978964b 0xdd2573cae70839)))) (q (q (q (w 0xfb42c64b298056 0x119c4d14b2b8a82 0x2cb61f984ac9347 0xdaa597c31108d9) (w 0x183c5974b3185b2 0xc4e2dc8312965f 0x29b2518c5b51461 0xe5c4aa4a6d8016)) (q (w 0x28fe0bb8a3e92ab 0x258a53bc02914ed 0x16dc51949638c22 0x2a4e4a98a929467) (w 0x1e624eec4f713b9 0x25843ad4b339332 0x27c50388c292c3 0xa6414a82270586))) (q (q (w 0x18ec42782b103c2 0x6dc13e86990cea 0x7841058294844f 0x9f433a863b044e) (w 0x18f40f04227836e 0x6dc27b8a09045a 0x27c316422d93ba 0x13041588019140e)) (q (w 0x21a436d88030532 0x12cc13e866f0cda 0x660db84f70326 0x9f431d8439044d) (w 0x17341fe8596844f 0xe742b885370c5a 0x130425f8725002a 0x78401982270dc2))))) (q (q (q (q (w 0x18ac378801903c6 0x13dc26e8a2b0cfe 0x9f411684b3036e 0x165a00cc9dd0326) (w 0xe7433c85cf1182 0x17541fd8596845b 0x15c41068019045a 0x89c37084c1097e)) (q (w 0xcc0f089dd1456 0x6dc27b84dd03c6 0x10bc3ac422d8966 0x14de1d685988873) (w 0x2ca22eac4290eb1 0x145c2df463d8756 0x17022dfc6070b5e 0x2aa426046798a3a))) (q (q (w 0x146c0f746f18532 0xb0c16282ac8e4b 0x119623284da858b 0x23062a183150b31) (w 0x362018c031037d 0x12f24eec00b000e 0x34c5324a098a52 0x3bc065811e9457)) (q (w 0x2cd643d87ce94cb 0x5fe39f817f0ed5 0x5fc0b781750e79 0x5d61f187ce82df) (w 0x12a20bfc27d0941 0x11ac2fc43c7878e 0xfb423484aa87c7 0x894115857a8943)))) (q (q (q (w 0x2cde36d86be8957 0xcac13e8a3b06ad 0xab401b80e89477 0x13c2104b39855e) (w 0x10c2104b3b8096 0x20942de4b3d807e 0x290a59fc801104b 0x2d06004848d01fe)) (q (w 0x19224a0c9410c05 0x130425f839d0a56 0x1cac3558356873b 0x17de13f85f69687) (w 0x2d161f783e90721 0x32564c32f1591 0x2d260648b47819e 0x11ec443817711c5))) (q (q (w 0x10b43e84b4b865e 0x55c01a8158969b 0x56657d812d006b 0x1714534851b0fc9) (w 0x55a5a7c7990b5e 0x792050c09f0142 0x12f20abc19b0a0e 0x8a40ab81930a12)) (q (w 0x2d3a0abc1f90abe 0x56a283c197031a 0x8ac1178157005e 0x194c33286b503fa) (w 0x55a01ac035025a 0x1bbc31f822b00ae 0x18b4312867b0cce 0xf8428380350c4e))))))) (q (q (q (q (q (q (w 0x16ec23d83df0732 0xe2432a8158806b 0x31425183bd006a 0x163c3e9840b081a) (w 0x18042e980c1002e 0x28430187ff1106 0xcbc23d81770cba 0x1aa436d86710da6)) (q (w 0xd6435086a30d4a 0x2d345a5832f02ee 0x11ec443817711c2 0x1940f64035865e) (w 0xd4511873880af 0x199a01ac177065e 0x6fa050c19b0c5a 0x261a096c67b0cd6))) (q (q (w 0x2c6442741578a36 0x5660dd855f066a 0x56e20081010839 0xa620fec3ab0a6d) (w 0xef613e822f8326 0xf860fa801f03dd 0x2c605884410271 0x4e607c8b3d0239)) (q (w 0x110652183870841 0xa5414b80170141 0x17f41dd8574802f 0x1c0438888130ab2) (w 0x80c18d40a18e32 0xe0c275431b83fe 0x8a42b041cd839a 0xaec0e188ce8777)))) (q (q (q (w 0x31448b4507857e 0x1426403886908ba 0x129a29bc0d3135d 0x2a8a1d8c3b10752) (w 0x109c3e3456185d2 0x194e53b83748c7f 0xaba32ac0fb0579 0x294092465d9596)) (q (w 0x6dc42746658246 0x1ad62e588088ccf 0x154c0a346ef9026 0x1ffc23f896a91c3) (w 0x16c42e149178bfe 0x288e28b85c6930f 0x28b426f4b198c2a 0x2d2e2978648945b))) (q (q (w 0x625a7c1b703c9 0x199c14a83310422 0x2204401886904fa 0x19bc36d84bf0cda) (w 0x6627b84b30326 0x2a0e15c8a830575 0x19225a8c01903c1 0x2bdc2624b538866)) (q (w 0x3dc1c24b55898e 0x2d6602581d296af 0x1b3a371c04b0dc5 0x20943ff46cf82da) (w 0x2d7607d812296b7 0xab25afc24315a5 0x1c4434c8813110e 0x5c41ad4b618e36))))) (q (q (q (q (w 0x221420e4b63865e 0x2d9e418835696cb 0x2bd2470c4f311c1 0x22ac0de855d15f6) (w 0x17fc41c82970bc6 0x204c4348807109e 0xd5c35086a31006 0xbac2e5832b04fa)) (q (w 0x2da62cf82b895eb 0x13dc0db819316a1 0x6dc50188b696a3 0x1c44440871b0d32) (w 0xa1431286429407 0x173422585e08c4b 0x11cc5b085bc8c87 0x2db6027838696d7))) (q (q (w 0x5a5b7c5570c91 0x199c14b82af013e 0x23944c181bd04fa 0x1a642e582eb11a6) (w 0x1cc440387390c76 0x2d925b8c32b0d6a 0xd444044b7396da 0x1bf439a89830aee)) (q (w 0x1b9444086e9100e 0xd462e585530a4e 0x19225bac4731675 0x290a294c52b0a52) (w 0x48a5bbc0f50e06 0x64c14a4b7980b2 0x1cb6195872c96f7 0xd5a5becb431305)))) (q (q (q (w 0xe1a5bfc6b5107a 0x9fc14a4b818092 0x11dc2ae85fc9707 0x6ce0d984dc8bfb) (w 0x13060ca836f0981 0x189a5c2c3251439 0xd5a5c3c67b036a 0x10cc2f04b89849e)) (q (w 0xb8c2f14b8b8b9a 0x156c33d4b8d8b9e 0x82c3244b8f93b2 0x2e4e2e5893c9723) (w 0xbbc5cac24b06ad 0x19063208668972f 0x14b42f083970ae9 0x1c643808713100e))) (q (q (w 0x70632081c0872f 0x190619683250cfd 0xd5a334c9771011 0x6bc26f4977849a) (w 0x2e6e2c784da9733 0xa525cec553127a 0x18ec1ab884f03b6 0x191a0edc6ab0d32)) (q (w 0x199a002cb39000a 0x89c0f146478656 0x131a113c1930966 0x63c33f4b398b6a) (w 0x112c4fd418f8d36 0x178a4fdc6bd0cf6 0x1540f34b9f8a66 0x173e2e785e29743)))))) (q (q (q (q (q (w 0xa6a5d1c32b0bfd 0xa6a5d2c19305d2 0x2e7a5d3c2e7032e 0x22442764b9f85de) (w 0x2ea616f85ce9123 0x2eae185861106d5 0x26ee5ce89bb10c9 0x8125d6c1d109d5)) (q (w 0xaec5d7c33b067e 0x28560088a149763 0xf061dc83c10ae9 0x2ece0c682e70535) (w 0x180a2e9c5d313e5 0xcc450749f38ab6 0x116c22586bc941f 0x1f2423587728d7b))) (q (q (w 0x2e0e1718b82976b 0x1ec226fc1b709bd 0x13125dbc7ab0c1a 0x15240d44bb98a16) (w 0x2ee625b8bb89777 0x28a5dec24f0af9 0x176458b40a3824e 0x1aec423886315e6)) (q (w 0xc2c5d5884b04ae 0xcec42341278b6e 0x24ea19dc36b06ca 0xcec17f89cd108e) (w 0x212e25984be85ff 0xd5a49dc50f15a1 0x5e14a80170412 0x2b4616d82e70cfd)))) (q (q (q (w 0x1e92579c1830e79 0x152a3d2c7650182 0x53c2fc807300ea 0x2c5e29384c28a97) (w 0x2efe2dc81a111e5 0x2f061a383450409 0xa7c2d281a10a95 0x152e2db83170546)) (q (w 0x17d210dc21b0b31 0x1d4a2ccc5b7118a 0xa0405145f58c66 0xb9c0cb82948147) (w 0x1ec2d2884c8503 0x53c151854b033a 0x1ee3fe85b7053e 0x6b2093c611024d))) (q (q (w 0x152e0f681f50a32 0x322d2c8c511e5 0x17fa3fec0fd0206 0xeec1ab484d8ab6) (w 0x183443e43bb8bfe 0x2f0e30c88da90fb 0x23ae5e088eb0409 0x2f1630c860d0f89)) (q (w 0x15da5e3ca0106ad 0x31c4614bc98ab6 0x6b40f748c38172 0x28d41b34bcb87c2) (w 0x25cc12b82fc86cf 0x3cc08f433b8676 0x2f3e07e800c979b 0x25a25e8c96909d1))))) (q (q (q (q (w 0x2ec44e04bd3847e 0xcea5eac2871202 0x184c33c4bd78c2e 0x1c07b80d68cf3) (w 0x231449140d7814a 0x109c3e849238546 0x6fc33589fa97b3 0x8941258955100e)) (q (w 0x2e4c4928a890e62 0x26dc20a837906f6 0x23b42a9835112e2 0x29543db87d30b96) (w 0x1f243e784b312a6 0x145428d87cb0f9a 0x2f642d985c50a3a 0x1e8421282ab03b2))) (q (q (w 0x89640d8982837f 0xa8a1bdc56509d1 0xa2c0668131161e 0x25561f984ae9037) (w 0x16c4f849fb8c1a 0x263e18b898e93e3 0x2ad2587c23302cd 0x23e448c4bdb8a3a)) (q (w 0x2f76377872091f3 0x2f7e2658b1b098d 0x2f8606888fd053d 0x1d125f1c51b1241) (w 0x90c12981af00ae 0xcac1a88147136e 0x185c3e687b70aa6 0x16cc49085c30a2a)))) (q (q (q (w 0x202202bcbdb0f9e 0x2a5419586d91026 0x145430b87cd0f6e 0x1f3c2d989210b86) (w 0x23b402b818b17b6 0x2f8c2e58bdb0f96 0x10943e987c90f52 0x2f8e52a87c880af)) (q (w 0x2f640df842500ae 0x6fe35c872680af 0x2c6a5e4ca011791 0x2c6e26584c70052) (w 0x136a131c26313e1 0x2d2a2abc5570376 0x10a43ad49f18a5a 0xe4202bc0571697))) (q (q (w 0x118e2318be588d2 0x1e821cec58f0739 0x8ac2ff405780ae 0x2fa6214876697cf) (w 0x2f1a5f5c46b0951 0x18ec00b4bc7865a 0x2f0428340178d56 0x2bec25a85968a0f)) (q (w 0x2a3e54789b68b2f 0x75a57dc9670019 0x112c3244bed8462 0x198433f4bef88b6) (w 0x2fc61a382c08cc3 0x171a5f9c3ed095d 0x146c2e34bf58a2a 0x119c1c84bf78f96))))))))) (q (q (q (q (q (q (q (q (w 0xcbc4324bf988c2 0x2ff6440822c97f7 0xa64378868506de 0x9f40c984b30032) (w 0x133e0c884ce97ff 0xc62431c23310c5 0x30062b483d307ae 0x1b8436c867517f9)) (q (w 0x9f42598193097e 0x300e05282bc97fb 0x1afe14d88750d7d 0x2bdc1ba830f03f9) (w 0x142c26284c70056 0x21d625b85b50a76 0x16d42628bbb0995 0x2eee02584ea95ef))) (q (q (w 0x1e6255dc5b51575 0x13041164c0593aa 0x1a5c36d86230dd2 0x9f40c984b30d26) (w 0x22044098b9c980f 0x302607989be973b 0x1ae0a1806d00d5 0x2732036cbd109d5)) (q (w 0x28d25e8c5850aca 0x301c3334c0b9462 0x212a603c32b09ee 0x159c2c14c0d89ee) (w 0x303e0bd87768acf 0x2ffa53ec50b14f9 0x18b45684bff89ee 0x2334348884e9823)))) (q (q (q (w 0x1e12193c3270362 0xea43874691865e 0x73c5f8470f8be2 0x2bde1ba8af6919b) (w 0x86c16a4bf18012 0x9f42b0421b8a92 0x15261238ad085ab 0xa522aac55516dd)) (q (w 0x33c483418d831a 0x4ee21f813a8ac3 0x9f41958b67052d 0x14de1438536887f) (w 0x2caa483c5b1150d 0xd7c5454a878c1a 0x2a2e27e8b4e86bf 0x28a1a8c4f306a1))) (q (q (w 0x12345bb40a3816e 0x1ee18b807a9657 0x8b25a7c4f717f9 0xc5c42d422d8326) (w 0xbdc2844b6f8b6e 0x2dde1e284e68a13 0x29545fec4250f91 0x2204311822c9827)) (q (w 0xac420b84de982b 0x105e0db86930dca 0x8662f9821906d5 0x23aa108c2110aed) (w 0x2312475cbc11352 0xfb40fe85830aca 0x29f426281a706ea 0x18342db850b096e))))) (q (q (q (q (w 0x304c3e841fd8a76 0x6040c287529353 0x1dcc06287a09827 0x1e8c0628778982f) (w 0x30662ad88708f47 0x12f218ccb0f0631 0x1c0434b44bd8a52 0x20265cd8808961f)) (q (w 0xdd260dc6d70f31 0x109c4d44375874a 0x1d4c2fa886e9353 0x23144f4820490df) (w 0x13d43e649e98b6e 0x3043b14c1d8f96 0x308606d8ad4983f 0x308e3e784f90f99))) (q (q (w 0x64c43486db0d7d 0x190460c867e8d7f 0x1bb260cc2db05ce 0x1bb65d3829b0332) (w 0x2cda5d3c5491831 0x73c1024b3790d2 0xd642a4835a9833 0x5745a280948a93)) (q (w 0x218c1b5415d826a 0x87c0d6486386ca 0x8120d6c1ef07c2 0x1bc0ae421f8466) (w 0xb84179867e82bb 0x309613f82968cff 0x309e173824b087d 0x1f2a215c42b0fa1)))) (q (q (q (w 0x213a614c7cf0a02 0x9e2615c3350362 0x20c04a42799296 0x39e07389ee812b) (w 0x1bea4a5c3ed0721 0x16d453e46fb8d02 0x2d9e5b38b7a93df 0xda41b582371399)) (q (w 0x161429d81ac985b 0x16220d6c51311ea 0x8ba2a1c543042a 0x1b8433a863b142a) (w 0x13dc0c98b4f181a 0x266a2c2c1b704fa 0xf2427348f58b42 0x2d3e4b183f49337))) (q (q (w 0x30be4de896103cd 0x30c63e784fb0f99 0x23044f44c338f32 0x7f60fe88749183) (w 0x89e33a81b7044d 0x21d6196824506b5 0xae212fc25f0409 0x6dc5ce49e983a2)) (q (w 0xda411e89cc986b 0x9b4032809906d6 0xea41d284c4986f 0x1d8c27c87649873) (w 0x1f0427c87be9877 0x1f0427f87bc987b 0x2c461748b10987f 0xd5a128c2511741)))))) (q (q (q (q (q (w 0x61c39e4ba1865a 0x20c45bd4c418302 0x20c60c082e906ba 0x1712621c2eb0b15) (w 0x1c542de485d90ba 0xc8c23986028e2b 0x29725b2c2bf16ca 0x158c4e74c458802)) (q (w 0x311e2ce841a939f 0x310e0b8832f1885 0x2e1a23cc4790945 0x15444384b878362) (w 0x17fc2b88a509893 0x1a1431d88130e56 0x172c13e8297087e 0x123c1e584a69897))) (q (q (w 0xcd40dd8a8e8797 0x139c02781d2891f 0x227c2f4404f89d2 0xbdc062845d052e) (w 0x17a611b899083a7 0xe1a4c8c4610951 0x10c43ad4a8f956e 0xe3c52b8b4e989b)) (q (w 0x5c439f4b4f871a 0x121c4c84c4f8306 0x11845a784ae9323 0x2ebc1b24b4f8c22) (w 0x2836506830b034a 0x1d9a628c4310fa1 0x18444194c53989a 0x31543b38c5118ab)))) (q (q (q (w 0x12dc60c84ee98ab 0x30140fe8b329833 0x313462a41fd8c22 0x26fc07d84969667) (w 0xfd44d189cd1812 0x184425483c7095e 0x2ccc4b18a57169e 0x295e31f87d6937f)) (q (w 0x6e25a7ca551352 0x283630882ff141a 0x28345a780fb111d 0x26fc23582ff12c6) (w 0x49217fc6111666 0x2d624b1c0d900ce 0x169c27749bf8bd2 0x1f9a5a7c41b141b))) (q (q (w 0x1e9c3f687b317fe 0x6dc592479f8f3e 0x1e643c487cd066e 0x1e9e61987a90f42) (w 0x16d426585a70835 0x169c3d3879e8b4f 0x2d401385238a46 0x7c60b85228f3f)) (q (w 0x26fc5a7879f024a 0x122c25683c50792 0x3bc4b1839112f6 0x194c44780f501f2) (w 0x119c17f861114aa 0xe42291c46108d6 0x24243d1479f878a 0xe445bd83a9074a))))) (q (q (q (q (w 0xa54062818b0eda 0xb64188827d1582 0x1e8e4d18390874b 0x16f438d863b074a) (w 0x306a1d2c611078e 0x20cc3e883a503fa 0x18442548487095e 0x148c3d082ff0f52)) (q (w 0x12bc1c883ef03fb 0x18442548487078e 0x148e1f48bf8874b 0x1844256848b17f1) (w 0xe9429181fc8f4f 0x202a0fec3a50f4e 0x9dc5fc83a58916 0x302c1b288630466))) (q (q (w 0x2eac0dc830b0d76 0x6e630881fd0b6e 0x24cc1f78b0100f9 0xc3c4e68c37185a) (w 0xdac1b4889b024a 0x1f6308826d00ca 0x4641c389a50721 0x49c2a581ad13ba)) (q (w 0x226c2f4820303fe 0x184412b8369047e 0x11841c841198372 0x1f408c83f5095e) (w 0x1f4208cc6110372 0x1ea43d081ad8e2e 0xbfc2d084e909e2 0xdac16c85e9024e)))) (q (q (q (w 0x184412b8369047e 0x6b409387a083fb 0x166c27484f10f52 0x100452e81fd0be2) (w 0xea406c80ef0cca 0x2d408c8467095e 0x17a4093883305fe 0x8fc1b582d91136)) (q (w 0x6e4308825706d2 0x47c53a88968233 0x2c0459141198232 0x184412b85e90232) (w 0x27344d141198372 0x264408c83910c22 0x169c59a41198c22 0x9f432e41ad89e2))) (q (q (w 0x108406d81ad0f52 0xff405141ad8646 0x196c035867f0c5a 0x17cc29285790e0a) (w 0x154c0dd81bd0b6a 0x2d3c0f987ed0a3e 0x1fc421080db035e 0x154c2bc406b82d6)) (q (w 0x24ec2f987ed0a4a 0x2c3c15a40a38b6a 0x1fc413e806b0146 0x1ecc3a787950efe) (w 0xc8c21080db035a 0xbfc3d085a709e2 0xedc03e81271066 0xf1c329846b088e))))))) (q (q (q (q (q (q (w 0x108407a83c907b6 0x8641b5824306ca 0x311c4bd838b0372 0x46424584ad078a) (w 0x211c05a82d30c22 0x3c0318b23004e 0x2734006836b06ca 0x108407780f90372)) (q (w 0x122c30884ad078a 0x17a40f6406b8232 0x18c591802704ae 0x3e4077800d00d6) (w 0x122c25683c50842 0x1ae30881b90232 0x1f623b85590c05 0x28e100820304ed))) (q (q (w 0x137208cc2f50319 0x40405940338066 0xe42059c401051e 0x106a093c991111a) (w 0x11cc5ad416b8b56 0xcac2e58b7c831b 0x6e621387b8835b 0x6ee34086f50a71)) (q (w 0x24e20fec0f30ff5 0xbdc38542198c26 0xad628684ca84db 0xd2185c61511b5) (w 0xa3451a430f85d6 0xede54183690753 0xaf411b86e303a9 0x2f6c2e1859f0576)))) (q (q (q (w 0xbac1ab43c78c26 0x11de1278b7e88c3 0x170a26ec2fd06c9 0x18542e1451f96d2) (w 0xd941af89728a47 0x60c48f435f8612 0x152e29d89ee8a73 0x172c2bcc8250bfd)) (q (w 0x121636684848b4f 0x122f4c5470999 0x17c613e80b9018e 0x108452983d102c5) (w 0x184619b86668be7 0x1a82316c9870a41 0xcc450e46538dde 0x19762a98a3e8cb7))) (q (q (w 0x19fe26d8a4909b1 0x1b36389880711a1 0x9f43428c150d15 0x1c161d384a88ddf) (w 0x154c2e582250aed 0x27da112c52709e6 0x239c5694717900e 0x21fa3d3c5cb0656)) (q (w 0x154c2d3480b81ea 0x112c2f2484789f2 0x139c11d856a90c7 0x1ac433f423b89d6) (w 0x223627d8c3490ff 0x1922366c6cd0b79 0x113c17282f91792 0x121c55b42e588be))))) (q (q (q (q (w 0x117e0b9883e85f3 0x260a215c42b0fad 0x172c46880a105ca 0x204c38988070a4e) (w 0xb9638c87010e22 0x20fe06580d30019 0x32447c0f70019 0x226e02f889780b2)) (q (w 0x5ec2f3868913bd 0x61c48f48d185e2 0x9340b9835c91cf 0x247e1bf89ce9213) (w 0xbf2488c1b71221 0x1244570425b84b6 0x1186127846085fb 0xa5449dc5911305))) (q (q (w 0x1b8436f863b0e52 0x2ec24b1c527152a 0xf4c20d48cf919e 0xf4c21044e789ce) (w 0x2eec51e43d3879e 0x25661bf8958930f 0x269605d82f70535 0x209e0a58827029d)) (q (w 0x2b824dfc6131445 0x184c25249cf890e 0x12dc15a49ef87ce 0x2a400642b58b62) (w 0x123422040a9804e 0x28760b98aae8883 0x2dfa51ac0ef083d 0x197c4704a498656)))) (q (q (q (w 0x2f742f1465f844a 0xdac1b482d90646 0x172c293865f0486 0x2ade575800c8cbf) (w 0x3ec53687030246 0xe34234807895d7 0x1a761fe869c80f3 0x205a580c2410119)) (q (w 0xb2c1a64817865e 0x200440a8918869b 0xbc440b4b0f8b96 0xbbc5f74b2588ba) (w 0x51c0d6855905be 0x2d66280832b049e 0x117a5bdc55917dd 0xd444b8445f849a))) (q (q (w 0x2eae064811e96fb 0x19f423a85d11279 0x19ea23ac6b30d62 0x3fc006467d90fe) (w 0x250207fca43020a 0x1b9c23246b3849e 0x1174468487f8d32 0x282e2798a0a91a3)) (q (w 0x1cca5ddc283170d 0x21fe2ff873910fe 0x262a53ccab914f1 0x41c573498b8c2a) (w 0x7fc5e54ab98682 0x11d623a867e95cf 0x22825e5c8811026 0x177212dc97304b6)))))) (q (q (q (q (q (w 0xb5e16b85ad0886 0x97612e89cd1815 0x108a221c53d1771 0xf5c5804423820e) (w 0x228607a8ae08bbb 0x154c44088130cd1 0x209641288648cd3 0x2e8a12ec60f04b9)) (q (w 0xe2c24a480d901a 0x247e285891e892b 0x107a4e6c0590129 0x40415e4ae18706) (w 0x214c2ba4b01851e 0xd44279834290a7 0x1b6c4038a1297bb 0x8fe11f856a9427))) (q (q (w 0x1e600480cf00f1 0x1e843b980d10eb5 0x2fec4a289709813 0xdf435686c2928b) (w 0xec1dc825307ca 0x136c5ee8a89124a 0x12cc2a984f306a2 0x48a129c5270b96)) (q (w 0x85410f43e581ea 0x296c20f421f8596 0x2e6450b46ad9556 0x107421085ab06ee) (w 0x6945ef46c3820e 0x1a0a492c5b9096e 0x2b43fd42cb8596 0x2ae2dc80ab0596)))) (q (q (q (w 0xb4c34180a50ff5 0x12dc05585ad059e 0x812055c5b9050e 0x2ac00481cf124a) (w 0x241438c028013 0x131c11082a6815b 0x812165c5b9034a 0x13a405682cb1366)) (q (w 0xa1c25b80ab0012 0x69c58d89ae8013 0x259c27540ab8b72 0x3414384b703a2) (w 0xa1c25b80ab0012 0x2ae2dc853e8013 0x2352056c3831759 0xdcc2f442cb87fe))) (q (q (w 0xb4e2dc81a70722 0x143429fcc4d0fa1 0x2c0400645ad8012 0xe0c2d685370bd3) (w 0x1f42271c00909c6 0x138c004850d0c7e 0x16b65f487d689c7 0x4d609a848902c5)) (q (w 0x23ec244c9b31831 0xa1c341890105f6 0x1e22341c4e30b72 0x23da46ac7c7125a) (w 0x23de2dc8baf11f6 0x24fa492c1710ed5 0x26cc47b492d81ee 0x744277828713d2))))) (q (q (q (q (w 0x23da4b3c4e3096e 0x12224d9c7fb136a 0x275c17d88fb060e 0x259c4d980a5001a) (w 0x138c2dc82870d06 0x100416b80b2814b 0x14dc496800c8167 0x8fc16042d7850e)) (q (w 0xb5c62642fb89de 0xa1c25b87c70166 0x18fa059c4270b72 0x32c16b44898202) (w 0x14343e880b3189a 0x14343e840b38012 0x73c2d242d78012 0x15a446282a08b4b))) (q (q (w 0x69c16985a509de 0x12dc1658109001a 0x2cc27185b9050e 0x16964d4875c8ad3) (w 0x122416b85690c7d 0x257431f448985ae 0xbea2b4c4e305ae 0xb2c169800d03a2)) (q (w 0x138c16b84890c7e 0x16e405980090a16 0xbee2b484b7050e 0x122431f848b0841) (w 0x1a0e17d84e305ae 0x11bc0d38633054d 0x7444628599001a 0x276c1e984ef039e)))) (q (q (q (w 0xbec1c586830c3e 0xb5c244863f0596 0x142c28684e3014a 0xa1c2dc80b30012) (w 0x1f42004c569096e 0xe8445c40a5980a 0xf0c21982290ae6 0xd5c2de88ab14a2)) (q (w 0x1c4c39586010bfe 0x21a431d88130d46 0x2ce17585cb0d0a 0x15c41e184331171) (w 0xd5c30085ff0452 0x1c44409871b0d56 0x22ac2e58a510742 0x73e389880705d6))) (q (q (w 0x152a114c28d10cd 0xb5e29d8bb90c7a 0xbee2c88acb116d 0x178c1dd83a10ded) (w 0x179421985cb0ce6 0x201c38d86ab0b96 0x16f438888130e26 0xeee2d38b5b0786)) (q (w 0x178a1e9c9cf1689 0x11be1778357041a 0xcac178890b06ad 0x138e13e88d68913) (w 0x2a7a277c4911141 0x3ec42e456988d6 0xbe61ff82f88b33 0x23da30fc4011469)))))))) (q (q (q (q (q (q (q (w 0xdfc273433f867e 0x18f607b8b1489cf 0x49a116c27d0459 0x13dc11341278c1a) (w 0xb9627f82e4844f 0x161c2748231009d 0x11c61c58470809f 0xf6225dc4bb0e0d)) (q (w 0x10b43e443d987ce 0xc7e0ff831e8b0f 0x1a0e28e861511d1 0x278237bc61312a9) (w 0xc5c0a7485d8b3e 0x2ebc15c48a188d6 0x6e60dc87c291af 0x207a474ca0503c1))) (q (q (w 0x3e4006481f85ee 0x242e069829e91ef 0x1bbc00a80110de1 0x6dc00c88c903c6) (w 0x460c984b304fa 0x2fba00ac4470ded 0x27dc48c83c105be 0x1cd412588070e02)) (q (w 0x2e8c24788e10e62 0x29ac40587a911fe 0x2df44db8377035e 0x146c3e588ed06a2) (w 0x1edc02b87c71242 0x18243e985cb0c2e 0x16cc56d87cd0aa6 0x2b6430987cf0f42)))) (q (q (q (w 0x3202bc7a10b66 0x92e53a8125003e 0x274c42d8c09053e 0x16cc08682d905e2) (w 0x1f4c30b87b70f42 0x7f43c446ef8c12 0x1aac1ab8323065e 0x178c0d6872b0f52)) (q (w 0x1f3c4c487cb11da 0x14dc07541fd8b96 0x1ea43e587fb0f12 0x29241128323065e) (w 0x1bbc0fe87cd16fe 0x1f3c02b8799049e 0x182430987b70fa6 0x16cc2e187a10c2e))) (q (q (w 0xdd402740578f42 0x29f425b81a70342 0x13e2dc850b1772 0x2d2a075c17d155d) (w 0x1c144bc41fd821a 0x10c2204375891a 0x3d440587030246 0x1bbe5ac89fc8883)) (q (w 0x129a37bc3f31471 0x12b2382c3e90916 0x311a1d3c4a9074e 0x1cd440648e1951e) (w 0xcac37586e90d32 0x13a42a88ba291ff 0x3cc42e85c2925b 0x10f4238849690bb))))) (q (q (q (q (w 0x32238c4ad095e 0xa3c38184978dc6 0x2fc1164967857e 0x188c3498869045e) (w 0x25d205fc6970dd2 0xa3c497422d89f6 0xd8e19083628c47 0x24ba1c2c3851479)) (q (w 0x6441a4492f8682 0x34c0658afa8693 0xa1c15e4975850e 0x26de30e89389367) (w 0xca42de88791439 0xc945a185ce90f3 0x190c32445cf85be 0x9ac12f4395872a))) (q (q (w 0x9ae1e7854e84bf 0x12222a7c59d11c1 0x1874483448988ba 0xe2429a864291c3) (w 0x1cc34346f58dea 0x27862458b068d0f 0x183c1b349e986fe 0x280c51782b286cf)) (q (w 0x1a6419581b709fa 0x1040eb4a058e36 0xca40b9872e83af 0x28d61e88b80945f) (w 0x6c434c867511d1 0x28e617b8ac091d3 0xea44c04a5b818a 0x23ec3d043a986d2)))) (q (q (q (w 0xe6e1cd88f091f7 0xcac0db82fb10fd 0x12dc28580aa85f7 0x222e306888a8157) (w 0xe42478c59d1381 0x287a248c4930922 0x17fc1e18649109a 0x2b8400644938ffe)) (q (w 0x260607789ce909b 0x1d1253ec2851775 0x20ac19183f300fe 0xa6c1d4847101b6) (w 0x1b1c21287c9078e 0x64c3c483f90902 0x117417b892f0f8e 0x167c4b688590b96))) (q (q (w 0x24e43b98c170fa6 0x16ec185860b0a46 0x1f2c28e87991316 0x1f3c30a85c70a2e) (w 0x90c598801080ff 0x19621d4c79916a2 0x1f342dd83a910b2 0x1f2c28e84f11316)) (q (w 0x1ea430a85c70a2e 0xdf203fc7cf00fe 0x10bc3ee43a98d6e 0xfe630a8938878f) (w 0x1d943d08953078d 0xf1e03f87a107f2 0x22c202ac05504a9 0xb1402a42558b96)))))) (q (q (q (q (q (w 0x440f1820d1856 0x16145a88019017e 0x6dc13e819309ee 0x660608bfe8023) (w 0x145c3e680110f95 0x227c58240118a22 0x10bc3ad40558232 0x2d2a0f1c07f017f)) (q (w 0x5e43b9420d80fe 0x1d144b0897f022e 0x20d41f9839101b6 0x27d43c4897906ea) (w 0x1a1434688030c9e 0x25ec2ce87cb045e 0x1f1c0608947137e 0x2f6c3cc8011041a))) (q (q (w 0x1d6c30a834f04fa 0x1f2403f83c70f9e 0x11cc302401183c6 0x4a4095854f12d6) (w 0x30340a0897b0746 0x1b7c31c87c70286 0x1a340fe81691026 0x81c3c486850d16)) (q (w 0xc8c5d78341134a 0x1e641db87cd0326 0x1f2c2918bdb1316 0x264c19082d91632) (w 0x117405d85cb0526 0xbfc3e988db0ee6 0x1f2400887a90c2a 0xf1c3e781e30eb6)))) (q (q (q (w 0x1a74525401180fe 0x27d434a88008253 0xbdc22e88a282d3 0x29d4006417994b6) (w 0x7f6218876483c7 0x5960b283d502c1 0x1fec15f8363119d 0x1c544574207975e)) (q (w 0x12ba162c2f7041b 0xafa1b1c4ad087a 0x29721d1c041007e 0x100458083ed09c2) (w 0x341c882690442 0x1c0c09189cf040e 0x3ec31e897b1326 0x109c3e38c4d1786))) (q (q (w 0x81e3e782ff0c32 0x1922110c47b0f11 0x28cc3d04269971a 0x83e107829a85ff) (w 0x192214dc2f5115e 0x242a19cc3330672 0x10b43af41a38346 0xf5630a856a876f)) (q (w 0xfe62b581ff16a9 0x2642026c04d02cd 0xdcc1c844018c12 0x11c62e58c42887b) (w 0x2da43868bd309d1 0x72c28a8adb0b36 0x16bc56d44e18f52 0x16161f784ae8a47))))) (q (q (q (q (w 0x2b82302c9210f41 0x13843cc4105820a 0x15c3ad46599532 0x1b1e17786808d3b) (w 0x1a7232cc6590d39 0x195c3ff469d8526 0x2cdc24082d90e62 0x21743cc87890e16)) (q (w 0x1edc559861709e2 0xc3413b46578a4e 0x167c4ca427792e6 0xc342e18277175e) (w 0x17c3b987b70c2e 0x29d408f80ed001a 0x2d40628bcd024a 0x138434e87a10cae))) (q (q (w 0x9de3ad87a90cb2 0xc360918bab156d 0x26e43d046578e06 0x196632c87b68d3b) (w 0x167c3ad89850f8d 0x185c2e185c70b3a 0x13843d482770cb2 0xd7a13bc9890f96)) (q (w 0x1e621afc5b30c2e 0xf4c25346599532 0x1f2a1e9c48d020e 0x185c12d46598cb2) (w 0x19bc12887b70e8a 0x1ea42808193166e 0x149c32c87990182 0x9dc4c484e10f96)))) (q (q (q (w 0x19c44998c2e84b7 0xc8c3db8b890d4a 0x9416c88fd132a 0x232c15187090316) (w 0x16cc614835f050e 0x1a8440988d48cb3 0x6aa386c3231712 0x27241af870d05b2)) (q (w 0x42408187b70c66 0x1e6432c8633127e 0x96c3d0828706be 0x43427087a91312) (w 0x25443db41ab84ee 0x23443b9425b8b66 0x9dc4c4825b11da 0x96e27087990356))) (q (q (w 0x9de3bc8a990ee1 0x1dcc3cc826d0f95 0x26240d5825b0f42 0x12345f541ab89c2) (w 0x9b652a87d284b7 0x26a43ba41ab8356 0x6ae0d587ce86bf 0x2c02270c9ff1099)) (q (w 0x2212053c61f014e 0x1c0c270800d03a2 0x29e3ad87a9014e 0x1ea405380fb0eb5) (w 0x10943e340a7885e 0xb6c1928b6683a3 0x29c0e8432584fe 0x26340d587c9014f))))))) (q (q (q (q (q (q (w 0x2f9425741ab8f92 0xdfc276436386c6 0x29c0d544e18ac6 0x6ae30b8bf4814f) (w 0x225a276c46b095d 0x2c5a30fc11d14fe 0x19660c9822f1552 0x149c36d880711f1)) (q (w 0x149c17b8a288e1b 0x6bc409892c8e2b 0x172c45588b30e42 0x9a648d82688eeb) (w 0x20ae28a8ab30f91 0x26343e741d183a2 0x1dd242ec7c9109b 0x9f428a8adb0b36))) (q (q (w 0x102c442c2eb014e 0x111c3ba48978f42 0x22be1958c4a9147 0x1e8417580a7112e) (w 0x7443db8b0910ba 0x217429187d290bb 0x1ee4175877490bb 0x1e8413e859b0a2a)) (q (w 0x1f4c22980a71612 0x7442128adb0b5e 0xdc2f841d190ba 0x2b5446982990be3) (w 0x9f419586990c76 0x180c34a8ad490bb 0x106c20f847301b6 0x217439c441b8656)))) (q (q (q (w 0x1a642f88ad48d2b 0x5fc01a88ab0e56 0xab242ec2eb0656 0x17c613e82af0be2) (w 0x234c06d81af146d 0x1394573489795aa 0x22e2458c969046a 0x2f1c5d185710786)) (q (w 0x1a8439c8a5106ae 0x1a4c4018699100e 0x13a40d788d3117e 0x172c22d844b1162) (w 0x8ec3e982eb110a 0x26243d0827d09a2 0xcac28a85af0b36 0xbac3e94571814e))) (q (q (w 0x180c39c863b052a 0x340778a4308e6 0x13940f783e10316 0x9f42a885810836) (w 0x102c41743e18656 0x6bc17588b311a6 0x15c41f084e90fa6 0x16742d781cd09ce)) (q (w 0x145456d85c70b36 0x29c58487a104fa 0x2f6c53c875e839b 0xf860e881cd0a2a) (w 0x201c14b840b1155 0x2e8c39c87310c76 0xbac2e583e10aa2 0x1e8413e8aed0ed2))))) (q (q (q (q (w 0x7440e680a71612 0x22ac25881be87c3 0x312c20584050eea 0x148c3b482eb0b96) (w 0xcac0e683e10eca 0x1e8413e81d10a2a 0x1eda0dfc0a71612 0x8ea0e6c1bf1316)) (q (w 0x248453c81cd1162 0x166c2ce84e71312 0x7360e8851515b6 0x73441581bf0f6d) (w 0x38c0638b86837f 0xabc11781191706 0x9f434c863b109e 0xb8c24941cd8326))) (q (q (w 0x1542f2847f0a5a 0x172c19b88010bc2 0x74639c872b04fa 0xa5c14c82e3099d) (w 0x36c071811f016a 0x18ec42782af036a 0xcdc0e880550d32 0x172c13e87e50f1e)) (q (w 0xcdc0e6872a80ab 0x1543e7878913fa 0x1e844c58b2b1312 0x2a6a02ac0a712a6) (w 0x74c239876d08c6 0x1e6c3ce8527161e 0x25642e580550f06 0x2cac3d0859d04fa)))) (q (q (q (w 0x29c3e4895312a2 0x1564c58989037e 0x12ac2ba855904d1 0x1cd427188070e02) (w 0x1e7440085270e62 0x7362e587830f36 0x1f3c3c48b1d1269 0x1e844c58b2b014e)) (q (w 0x7343e585cb12a6 0x1e84278847307b6 0x2acc5958a9b095e 0x2624053861712a6) (w 0x116c22587c91316 0x1d6c0df8055088e 0x4645c188c280ab 0x1a6431d88e901ce))) (q (q (w 0x149c36586590dc2 0x1034073c19304fa 0x170c2d987a10f8e 0x29c30b85c709e2) (w 0x1a3c20489fc839b 0x64c3e380e7039a 0x1e842e384f10a4e 0x29c30b85c30b66)) (q (w 0x6fc3e480550f32 0x241c3e540558022 0x15602a87c90c2e 0x154073c60b0fa5) (w 0x51c2ad86ee80ab 0x736280824f0656 0x7461578a7d0565 0x17442ad85590979)))))) (q (q (q (q (q (w 0x20e43018a0f0b1e 0x1a8c36d86a11026 0x29c19587b684d3 0x24e43d043e180aa) (w 0x76e13e81da8837 0x7e41228b670a69 0xf0c34d88b90de6 0x20ec2ff84330742)) (q (w 0x1cac39c88ab0bc6 0x6d446141f983b6 0x12c64eb87a08867 0xe44233870f0949) (w 0x108420e837f0b46 0x9f42e581f8894b 0x10dc33b41f985d6 0x10de1e186fb1172))) (q (q (w 0x1f4c05384d103f1 0x12f61f087c914aa 0x1f2425e898d0f39 0x29cc00644bd837e) (w 0x138e47b8a42899f 0x1d6c3e484bd00ad 0x1f241498056897b 0x308408f44e58eb6)) (q (w 0x172c4c1872b0d32 0x14061758c4b016a 0x234c2ac81b515fd 0x200c434883b1746) (w 0x1a8c3958739013e 0x11840ed8a3b0d42 0x14043cd809f849e 0x1e8413e82eb1896)))) (q (q (q (w 0x29c25e898909ca 0x1f2452a87d30b96 0xf860df875b07c2 0x312c13e85cb013d) (w 0xf843db409f85d6 0x2e0c219405580aa 0x30ac427822f0232 0x64c13e86990c76)) (q (w 0x138c0778a4287c3 0x12f621280548867 0x1ce43e583e10f31 0x47a1f0c805066e) (w 0x3d40b08321028a 0xf843c481ff158a 0xf5411f82350482 0x1e842cd859d09ce))) (q (q (w 0x171c49085c514f2 0x6fc053860b00aa 0x5820ffc98b1312 0x2994166800d007a) (w 0x8d607a870307ca 0xa5c31d872b1179 0x2d411a87a104fa 0x3d41b0811f05b2)) (q (w 0x154053878909de 0x8bc3cc42418b96 0x1ffc39c863b04fa 0x4140208a0c859b) (w 0x1e84532800d0706 0x10cc05a8473059a 0x3d41f28703023e 0x6fc191823f0f12))))) (q (q (q (q (w 0x582082c0a71316 0x2594048800d026e 0x114c4d3890501e2 0x4438182430a4e) (w 0x9043c480f507ca 0x7fc2788055020a 0x41607a89f88123 0x246048837f0f12)) (q (w 0x4209bc45300a9 0x24423d8137161e 0x26243e58055014e 0x29944cb81e28123) (w 0x4de44a80d10612 0x24630580910fa5 0x2440ffc4bd0f8d 0x7e2048c75b0f6e))) (q (q (w 0xcac053423f8656 0x28ac0f142418122 0x1e3a0f1ca6501a2 0x78c3d08a9911c2) (w 0x1e4c3c1876b15f2 0xd3c24c81bf0eaa 0x2440c081ff0bbe 0x149c3cd42cd80aa)) (q (w 0x954483809f06c3 0x10cc239861d0656 0x6fc1a780550932 0x24417585df014e) (w 0xad413b425583fe 0x4743b68029004e 0xd3c0df805f14fe 0x9e02a80910302)))) (q (q (q (w 0x474010801f0569 0x310454c80cf0e96 0x3d412a80270e82 0x1540c381ff037e) (w 0x26dc3d0875b0122 0x2441a780550932 0x7e43d040218bbe 0x1e7430e832b1272)) (q (w 0x29c26882cd0042 0xd3c02a8499037e 0x1e82010c5df0122 0x24405384d1047e) (w 0x26da013c1bf0f3a 0x2441a780550932 0xd842c540298bbe 0xcac2e58907013e))) (q (q (w 0x1e8401382eb0c3a 0x6fc1a784990052 0x24402a85df014e 0x27e4db87a0804f) (w 0x1e82010c021004d 0x2440108055061e 0x144449040218052 0x16a445140278042)) (q (w 0x57c06485d70296 0x290c4e68097001a 0xe4453f83f100ea 0x1db427084ef01ea) (w 0x6bc3ab87830e82 0x7fc268817f03f2 0x2b7413e85110ade 0x90c1ac818702ee)))))))))) (q (q (q (q (q (w 0x1e84175805506ae 0x2440108241004e 0x10da014c0a7037e 0x17fc14083930456) (w 0x204c43483910ffe 0x1a8435184e109de 0xa40d787570f06 0x172c01a817f03f2)) (q (w 0x9c3d0827d05d6 0x15405381bf09a2 0x14442b781ff0122 0x1dd2013c0210482) (w 0x7e43cd84b708a6 0x24843d0827d05d6 0x15405381bf09a2 0x904288856f0122))) (q (q (w 0x3002010c0270042 0x1e2425b850d130e 0xaac1278a3f0f96 0x24405381bf069e) (w 0x1e641e7855100aa 0x2644de4027837e 0x30043c940298486 0x28f40208029147e)) (q (w 0x12dc286894f130e 0xf24013879d0fca 0x15442b183d7079e 0x29c0df834f0556) (w 0x1f2a013c0550122 0x9e02a8027150a 0x16c44908aed07f1 0xa62a3850d096e)))) (q (q (q (w 0x125430181510d29 0x22640c58a4308e6 0x110c2bf8373098e 0x12640df80290c3a) (w 0x244053832b069e 0x2a142a884b70b62 0x1e84483841300aa 0xe44286875b1242)) (q (w 0x9e01387cb03fe 0x143425b838d15ed 0x1c01089210fa6 0x1f2c25b850d070a) (w 0xaac0df8027071e 0x2fc41484029814e 0x2bb4165856b0406 0x16c4013838d071e))) (q (q (w 0xaac02a8a85096e 0x143449081bf014e 0x18a2014c7cb0052 0x18742bf84c71652) (w 0x143454289070052 0xe343e585b1096e 0xd3c02a8499004e 0x843e940278122)) (q (w 0x15423d82688043 0x29c0488329004e 0x154194817706b6 0xa63c480a70122) (w 0x244014824f0f31 0x11ec02a4029837e 0x78c1de87a0806b 0x1024251840d120a))))) (q (q (q (w 0x1aa443486d3006a 0xca40bb835b0d46 0x1e6412780a700aa 0x1e2404881bf004e) (w 0x30a43cc40298052 0x9c25c81bf0052 0x2bb43e7802115da 0x2bb43e740298042)) (q (w 0x3d408f40358042 0x2412014c02902bf 0x11cc00684a300be 0x16ac145841d15c2) (w 0xabc06d81210e12 0x1a8435488030da6 0x20c43d0832b06b6 0x16bc01384b9014e))) (q (q (w 0x6fc3cc824f0042 0x11540488181006a 0x5fe02a80290ee6 0x3d435082211205) (w 0xb6409089df01b6 0x9f43d08ab10e12 0x1dcc0c0817f04f6 0x15401480350f32)) (w 0x12e405381bf0122 0xa601085af004e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329277412593564895366843241381892),(4,127008962437301),(8,16711688304),(10,1121528813467082845),(11,71946493673769882459112421467768373254),(12,3800484172986658922521),(16,138555177099288),(17,8154397711225463095432),(18,125355601207437),(19,136904700624920),(20,9187518998429048143896),(24,10846928735012546469897),(25,108202698242201282962071559),(26,136904700723224),(38,8191250689517163757703),(39,72846562344937014544482485),(41,89464348029139843910148101),(42,136904700592152),(43,136904298405940),(53,1139534415212847257),(54,8855482117502895767718),(60,8301958157964865118341),(61,76473413518672111051448468),(62,1720437186572705854),(63,136902150922352),(64,1085494519158849702),(69,549707644132965457223742521478),(72,136904700330008),(74,7674561686727914750087),(79,9298280541413258559540),(80,13909394532861196697679),(81,1080966726785761424),(82,136355549347945),(83,16711999542),(84,98417364869254),(85,1085494519158710445),(86,8560329705974398378119),(87,100067639189659),(88,116010960257179),(89,93394131796240165501386805),(94,10330469431197724491784),(95,1245281),(107,824244503850426503),(115,16711688316),(117,11806208975237504278545),(120,87421443252359),(127,1040453574142976132),(130,968387732626989209),(133,963857191877664901),(140,11363757328498919055401),(141,689133216293068933),(147,9335137992517187461326),(148,4650127344301433155267814181883122387138060292),(150,17531416839961858464342022),(151,1270082716897075218),(154,8302021208909404094606),(155,968380034904727705),(156,999917325045104775),(157,1004404982089474194),(163,37783101322570960462135344),(171,16711983273),(172,549495783079452719),(173,122060220588179),(174,557121078272726585324201902213),(175,118208171548820),(178,932349587141902486),(180,4612109387032487518233),(181,122060220711091),(183,711654512695975969),(186,131947905556497),(188,563017027322028061),(198,1004371444501381182),(199,250091091644622525645348741157),(209,846776247359053957),(213,1121523315909337257),(214,37783101282017120587538480),(217,59485062437019034444343754795411193860),(220,136353804714048),(221,37480722248663321169739820),(223,136904701190168),(224,30829748429675369062522886),(230,114852565058370486577586217),(231,13909408037609878831157),(232,93694038664121072536961028),(233,4612235516959112183837),(235,1035927981531652233),(237,130868618329269356340879401),(254,131951596871792),(255,136904701558808),(259,1013416031312355440),(262,563016481123401788),(263,11363685274753373151252),(264,111225344864159680141066285),(265,1026918033095172228),(267,1139534413736353940),(268,136905372737717),(269,77380587552798587014054061),(270,113260906135695),(271,12819341489),(274,4612194981816908087344),(275,130879428305966674848686121),(276,860288146155643045),(278,13577312604388663361577),(279,11363649242107862130708),(282,539806844012529086471242768537),(285,8855482117502896029894),(287,37783064393032572460245033),(293,90719978160274),(296,89464680084040120937947153),(297,2535581006038903828712371236995137),(301,9445872500154502996125),(302,1139543212245393585),(303,132503634845841),(305,6383334645262242160775),(309,5192920853160968408155732638793927),(310,16711950460),(314,8855301943827497287845),(316,8855301951524279926928),(333,14020912673427523215380),(335,103366241058964),(340,76473782561672966145056988),(354,4612231013362907389981),(355,210015110414430),(356,130870721258093759498174490),(357,9335151503865624060082),(361,76473007717344430653874309),(362,1387144423049437213),(363,9335151512112766689501),(370,13909408048058460839965),(380,123709756727431),(381,36574064795469739094106153),(382,120410952949910),(383,77380587633869974691758132),(386,139100905914525),(389,1121528811319910557),(390,7932924196748847661188),(391,563003284097769503),(393,1031424932129906845),(396,67102467358088673296040078),(397,864795044384989340),(398,1135012671898681519),(399,1135012671898640540),(400,1135011022027219100),(402,3726535069304258691113),(403,34155880939180379420876841),(412,3320765255824324263967),(413,1153027619761234077),(414,106115691282591),(415,1031430430359216309),(417,13208364209916567396422),(420,15089675365617135403014),(421,864796144500588702),(422,860291444891828382),(424,13245325257006199382081),(426,279805581928377254618262143007),(431,139102583488540),(433,1153045213625303197),(435,9335137974922853712058),(442,1153045214095057055),(445,8892375605650314879142),(448,999917328669024391),(452,224306412503116),(458,7707625167041441959622316912918572),(459,113945870734198511432958029),(461,1711436586065436741),(462,59153140828615890176135151920766894116),(465,104465886683271),(466,1153045214095073425),(467,140752589668557),(468,1824005133320118278),(472,130307229204685),(473,9445872513900143747292),(475,123155503849496),(477,309521583959927514208957612092),(480,13577312604388730724423),(483,136902150586420),(485,8302025738899525197974),(489,8302025743297101947025),(492,72846562295392469364818062),(497,76473782561670216627486877),(498,118208171548808),(501,8892371093253319286929),(512,1139547610023682263),(523,1029999361982862476944028876841),(524,14966907031),(525,17181909044),(529,8191322758108935544991),(533,136353804124185),(537,1040453574142926980),(540,105563317608512),(541,126035018123768025208995866),(542,1031444175261311109),(543,2398346975800010866708),(544,1013428127484076185),(545,9003096602489420095684),(546,1139531116677685405),(559,4612077867331848757265),(560,96718677764131257546350633),(561,123709890871453),(562,886458763938104537795170590758),(566,9445872508949925167261),(567,114859759342613973703311405),(568,4612172442924828844057),(570,520010941900190010614502167753844853424204),(571,37783101291024319976538153),(572,106389051208812818512216095),(574,309519165776170312837313724457),(578,29017724957496355706208286),(580,562985691240595485),(583,36876296250373398803701807),(584,122609976574111),(585,63473172402020505893931246749171007532),(586,123160269267102),(587,91819489771652),(592,9445818456959444689053),(594,348491185511909908884719558357915883200662),(597,13577312602188096593959),(600,1098981675117879348),(602,224307217989731),(605,124826092353697939133448229),(608,13134550210374361489413),(612,8892375604549394137252),(615,968358042323263620),(622,1153027620231037085),(623,108202919607636518030991401),(630,1153060607928959133),(631,120410952949913),(643,824253301151490198),(644,229256563433501),(655,1153058406556688550),(660,34156176249234388490338350),(667,1031424932129742981),(668,11806208974137992618001),(671,2031768),(673,77380587593335930254500013),(676,122113314206227216940310560),(677,1139543212379906212),(679,1103508367442895054),(682,34156250045217882449068076),(683,108203030288100962167349295),(688,8117414155484079988869),(691,77380144848956864553672879),(692,9335137992517186986129),(700,549505682375508030),(706,1153045214430601361),(707,1835129),(709,37783433354935644885319712),(715,8762303036978405374244383665332230),(716,9187523502031695700121),(722,139102583455768),(723,563016481257619518),(726,136353804386424),(735,139104932995301),(743,563009331411771440),(745,210013029621791),(746,105563317526592),(749,9003029041897000100018),(750,131402243891334),(755,1711436585126035516),(756,968374536339767428),(760,767548818549701477223274577941),(761,67103315804720627518144646),(762,6678405983748827086872),(763,1387141674538803225),(765,1387141674270367769),(766,1720442134777831503),(770,16712007732),(773,16980582593),(776,11437445226701668032543),(783,5792966772361092284561),(784,213856219611140),(785,855784545185898643),(786,212942311368808125136680042500),(787,218254266122244),(789,213858904293420),(790,9445854494003539263656),(791,3318039),(792,9002835366218543841428),(793,99516339626118),(794,15385147558008749203476),(795,86321931550853),(796,3514653),(797,3547445),(798,118209782161543),(799,1753209),(800,222105711403052),(801,208915598770267),(802,3252503),(803,11437445232199360487465),(804,3320765255823988736044),(806,3449113),(807,3514649),(809,1445724207446810686),(810,968374537145335961),(811,968374535735943318),(813,210014103363639),(814,4169428084750654242847),(815,9445602229194433814629),(816,158883322904620),(818,10268860552),(819,11437445230550093045801),(820,15237519568823499931710),(821,3252519),(824,3449129),(825,563016480854868028),(826,3547433),(828,1121530463808921769),(829,217707194990636),(830,59485184133954048623355364925325557804),(831,886463599641382996314285588558),(832,224854020571180),(833,1121528811319894185),(835,8892267487368790024334),(836,3121473),(840,819741997962616886),(844,3547447),(845,222657145061452),(846,616563055420211386168579899444),(847,1121499673590669445),(853,3547457),(854,1035946125889290377),(856,3252551),(857,279807698175881494110893752361),(858,1720443784716410942),(859,3318087),(860,1896082519909613618),(861,1153060604975915181),(862,217711691669582),(863,8458398706495535807934369781587988),(864,100615582834820),(865,7261652348471514111895649307656295),(866,3416405),(867,15089999637986056552494),(868,3514709),(870,563016481123401820),(871,4464580475936307404829),(874,1134992872366907445),(875,125352446599209),(877,3416421),(878,3449189),(879,3481957),(881,11208433799),(883,3449191),(884,3481959),(886,762601591975086493424551100422),(888,257522057164172478927826354196),(890,1010273924621924170655752355884),(891,8892344049661161619596),(892,762589200042650530363560067078),(893,33854018585804027250196524),(896,3481969),(897,10268885125),(898,1013430876867518609),(899,1860053722890649650),(901,4612194980714644938793),(902,126035128889807458127282244),(906,63145550647121569770728624058783793181),(907,1878069771674361916),(910,4464580475937247166496),(911,4464580475937112719391),(913,4612122897831369687071),(914,9187509969790390550692),(918,257522660409538627833044402184),(919,36574175475913290428973073),(923,14130642861308592652320),(954,4706091024654258292654645325520946),(975,119860794851527),(977,9445872500154704707772),(978,1080962876816883733),(979,945901049773373139048831877175),(1019,11806208974138932191261),(1020,99517413433477),(1021,104465887043734),(1022,100615985488004),(1023,210015110283326),(1024,1720443783440949279),(1025,3383607),(1026,1720443783642275871),(1027,3416445),(1028,945894393044345653132953894950),(1029,1013428126947205273),(1030,115463853249954483406299158),(1031,123710025072799),(1032,1396149973036736534),(1033,3383679),(1034,3137917),(1035,4612100385331260686367),(1036,4612100397426023039007),(1037,6936791010669057196179),(1038,309521886228302930912586989648),(1039,11363757328498918924313),(1040,2398324455052759318560),(1041,134702322122872),(1042,4464621029777121984574),(1043,623988277804270929959699251340),(1044,4501428928088392564768),(1046,111225640025578959729721392),(1048,250093206785087918140614320157),(1049,17181942009),(1050,1013428127752511638),(1051,210015110414398),(1052,1720442134173589559),(1053,1720443783441031223),(1054,3137857),(1055,99516071190662),(1056,4501500985682430394400),(1057,4612194981816908087334),(1058,2629943),(1059,563016481458937918),(1060,1441187618577842208),(1061,13134568226422474448932),(1062,136904701649008),(1063,1396149973036736550),(1064,14130714927699797540944),(1065,13245271212161739063376),(1066,9445872508951536042172),(1067,16712114228),(1068,16442654772),(1069,1098981675319402643),(1070,2535541388632547150648101807783957),(1071,36573843258876828940754973),(1072,9335178538108174377117),(1073,1711436586065551420),(1074,1720437186975481918),(1075,105015844151461),(1076,3416373),(1077,9445872508950931939516),(1078,8855464059666629992472),(1079,76471310414191377426645016),(1080,4058707070319363227680),(1081,1134990675491397656),(1082,1441187618040913952),(1083,3449209),(1084,36573843258874079222161425),(1085,125352446664809),(1086,9335137992517187502287),(1087,36876296250373396186456102),(1088,3383655),(1089,210013231210558),(1091,210013029646387),(1092,1139534415481462938),(1093,9335137992517187403981),(1094,15237519568273140015145),(1095,824242854582960260),(1096,115460976102887664130965566),(1097,37783101291024319976439840),(1099,6288121451133903653367538870837301),(1100,118207768879236),(1101,84122438606985),(1102,127007486173270),(1103,3121461),(1104,9335065910729531097228),(1106,11806353092076122857501),(1107,2398346975800010735636),(1108,169882935853116),(1109,208915598639164),(1110,37783433282875301464260644),(1111,37783101119884784887570452),(1113,37782326356633689086378022),(1114,711652310518341665),(1115,1396151622304153638),(1117,1391648022676783142),(1120,9445872508950931742894),(1122,139100905971886),(1123,1724947384947671100),(1124,1387141674270367780),(1125,1121496924677243028),(1126,8523220018653901873302),(1129,1396151622304178214),(1131,869295345343234214),(1132,11437274089915827929119),(1134,1153027620231053373),(1135,8855464076159572877366),(1137,19647332235247982129446932),(1138,14020088513050473668653),(1139,11806353092076122742801),(1141,67102135271649454511538321),(1142,131956697178221),(1143,93699942342885263777652774),(1144,7785390790851347792020),(1145,1098981675453816996),(1146,9445872508951536099516),(1147,968358042658816132),(1149,106115557081140),(1150,103915996954781),(1151,1616852743728062486),(1152,1098977826827509908),(1154,79172421296209),(1155,140754200355045),(1156,11806208974137992667153),(1157,846776246755074181),(1158,4612100385331260874784),(1159,927853684095951003),(1160,11437445226701668032534),(1161,1080950779504222263),(1162,7674638263315883761806),(1163,7748189990480797316849609201778719),(1164,14020088513050473963612),(1165,14020088513050473570349),(1166,113260906021007),(1167,1085494519158989007),(1168,16712007861),(1169,604172774658078561908974387348),(1170,5829873724570430832665),(1171,19647332212727234408218646),(1172,68009604521225754697244822),(1173,1013430876867518663),(1176,13134568226422339821604),(1179,1121499673590669476),(1181,14020088508101865996339),(1182,1720442135448969310),(1183,1040432131183132807),(1184,34156213156235533949059120),(1185,37783101322570959992520752),(1186,34155954888307702462160927),(1187,1121530463808979169),(1188,1121530463808970977),(1189,1085491219885859022),(1190,1044962122512515238),(1193,136904298733749),(1194,1153054010859290769),(1195,1607853794636169276),(1196,1040455223410835663),(1197,123709756727494),(1198,118210789040275),(1199,968374535333134468),(1200,83572547723273),(1201,37783101291044111051563044),(1203,855784546528075926),(1207,1098977826827346053),(1208,1612350795918647366),(1209,1153027619761291421),(1210,896316943308628117),(1211,11806208975238779445265),(1212,1153045214095081631),(1213,1153054010859249871),(1214,1153054010859167901),(1215,1153045214363574429),(1216,1013430327111262355),(1222,136905372786913),(1223,1139510222534189209),(1224,1153060607929049303),(1227,103366240837765),(1228,126451958226985),(1229,8560329705973995921606),(1230,1044962122310688903),(1231,309521886228293921513503588400),(1232,124807187701924),(1233,1153060607928934588),(1236,2072663),(1237,4612100397426224365599),(1238,1711436586065297437),(1239,1031423832416747653),(1240,140752589668433),(1241,100617462005910),(1242,100617462079638),(1245,945894395627069972385255710814),(1246,1080943079768596521),(1247,136905372770529),(1248,9002875899716178198676),(1249,792725353370058887),(1250,131951059410985),(1251,85772108734599),(1252,104465887043719),(1253,140752588628061),(1255,123709756727446),(1256,9298194926832661831741),(1257,138548934615101),(1258,131949516365865),(1260,1787959290313760772),(1261,138003139313814),(1262,98966516703367),(1263,11806425149670160670752),(1264,8302003220901925413017),(1265,968380035039117471),(1266,968380035039142047),(1267,1117018059497611305),(1268,8523409190181364228249),(1269,210021687181374),(1270,108202698242201285109932073),(1271,9187564039927511089359),(1272,37783101318059662709833774),(1273,1720437186371239983),(1275,1711436585461653564),(1277,1139543211977179281),(1278,1711436585461653596),(1279,118209782145156),(1280,210014908588079),(1281,113945095885355380191453225),(1282,933473892936810283072366239785),(1283,13208337187768711176199),(1284,107598567378292548068548676),(1285,13134590746619634556996),(1287,210013029621815),(1288,1441220604597854240),(1289,126035128867289459990233148),(1290,10920940888539839766533),(1291,7932955736241568268447),(1292,118207567093831),(1293,118203875909655),(1294,11806208975237504294929),(1295,33853944789827131569438764),(1296,179776191578188),(1297,140754200436965),(1298,76473561164703735578198173),(1299,9150553435095270621214),(1301,99516071157893),(1302,886432171444096440866301599782),(1303,36574175475913289959202833),(1304,9445872508951535780027),(1306,15436669071),(1308,11363757329598631878676),(1312,255035295425001063863829135382),(1313,1040453574142902404),(1314,8117490733720443977873),(1315,11437274089915626545177),(1316,37783101291024319842279472),(1318,13208337187768711651407),(1319,936845489248256133),(1320,14020088513050138124341),(1321,67102983763327300746215558),(1322,16980582625),(1323,16644751446),(1324,118209782161556),(1325,1387177408398270493),(1327,1013428127752511641),(1328,13135149190774271000644),(1329,999917328870596761),(1330,118209647943827),(1331,86321931624581),(1332,16980582641),(1333,968382783818088601),(1334,126458266828947),(1335,14093821435703349223455),(1336,84122571825161),(1338,10268868743),(1339,13221699717),(1341,824256600089026713),(1343,707149264204210309),(1344,6457112614357020278920),(1345,8486358058452854882472),(1347,9335137996365679403184),(1348,36876406948852789460844624),(1349,89464975227449398050234376),(1350,1035925232349929606),(1352,1031423832416821381),(1353,616563056637840618469367021703),(1354,13134590746619634556964),(1355,1396151622304153622),(1356,4612194980714980483113),(1358,562985691240456221),(1360,562985691710226461),(1361,1387141674136125469),(1362,76473782561666368001384636),(1363,8117414155484080029829),(1366,237502900961340),(1369,136904768757953),(1370,136905372795105),(1372,999917327729746079),(1373,9335137996365948010660),(1374,1616828004045307942),(1375,36876037950897827520856105),(1376,1387141674270367764),(1377,11363487112521276694548),(1378,869298093988085919),(1379,138003609215111),(1380,1441187618913247257),(1382,968373436022988947),(1383,1013428127551135879),(1384,1819489987679658030),(1385,1441187618913443888),(1386,1396151622304178198),(1387,1135039063399170237),(1388,16712106089),(1391,4464580475936307404817),(1392,1040449725516660871),(1393,100616455241875),(1394,139104932995304),(1396,36573843258872979106553885),(1397,126458267099289),(1398,139104932995303),(1399,1031424932129833108),(1400,16712081637),(1401,5756032705080064180249),(1402,4612149924926826389552),(1405,896316943107244164),(1406,981889732597473426),(1408,118209782268051),(1409,549711270947250233615007760526),(1411,999917328065290393),(1412,136904701288617),(1413,37783396443433098956496925),(1414,4464580475937112711197),(1416,11806208975238309601309),(1417,8892344050210917433480),(1421,9003056068993060470933),(1423,206716307120169),(1424,1441187618913255455),(1425,92919001415813),(1426,562985689696952349),(1427,9445818456958974550161),(1428,13691822245),(1429,1040455223410417817),(1430,1153054010859307153),(1431,1139543210634780829),(1433,139103321989272),(1434,131956697145449),(1435,126034501659974902867107860),(1436,9335115478367811158180),(1437,122060220457095),(1438,122060220211335),(1439,4612231011163213062175),(1440,1040455223410417811),(1442,123709689569425),(1443,707149264137109638),(1444,86321931657350),(1446,2031713),(1447,8781690632659889864870),(1449,28715419661567709145317420),(1451,7896134314484615553175),(1453,563016480854884414),(1454,118209782161544),(1455,1441249191900184631),(1456,1697908740726382630),(1457,1441187618107940889),(1458,14094280846850437333102),(1461,8227792849608137695270),(1462,126457663250599),(1463,139100368904339),(1464,4612194981814492127285),(1465,69521425950597087525003414),(1466,118208708272223),(1467,8781695141208057848015),(1468,84122707042439),(1469,37783101327068509889740844),(1470,4612194981816908169281),(1471,37783101291024319976538160),(1473,1387177408666705956),(1474,210014103412795),(1476,11806425149670295044137),(1477,1711436585126060123),(1478,1711436585125765173),(1479,279807998710060282807547256836),(1480,27203708975711765798461486),(1481,1720443784716410974),(1482,11806425149670295044141),(1483,11806479219254303899693),(1485,13208422760010325221414),(1486,15237519568823500128294),(1487,14020088513049668362285),(1488,1441187618913386543),(1489,1720442135247331383),(1490,93091014645392451370721300),(1491,122105677168612308198793248),(1492,1711436585125814331),(1495,106115691372716),(1496,869295345343234198),(1497,11363487112520941248532),(1498,139103052759068),(1499,9482765964655509372982),(1500,9003096605238333579460),(1502,111225344855152482161532969),(1503,1031427681043259561),(1504,105015642783903),(1506,1157557610485874752),(1507,14094753691269427855407),(1508,115465993126336620609208367),(1509,68623687467059739091981271642453688396),(1510,100615985504404),(1511,824246153117745284),(1512,5192923329041194570895914067009712),(1514,1098978926540275860),(1515,9187491964738669453469),(1516,2031703),(1517,136905372737705),(1520,815247201072816281),(1521,16980582496),(1523,1720442132025958439),(1526,1035927981732978822),(1527,4612104896077579534380),(1529,1153054010859290829),(1531,140754199847012),(1532,139103322218702),(1533,14093821435703147896863),(1534,1835095),(1539,3800484178484351377449),(1540,81917106159640),(1543,8264843959344669401113),(1544,19647295310230786880356356),(1545,702645111263600673),(1549,125355600846953),(1550,126459139006569),(1551,1035911484024463381),(1552,1396198901975277621),(1553,131956831363177),(1554,1387141674538803220),(1555,4169256924874264649748),(1556,131956697014313),(1557,1396146124611772457),(1560,131956831232041),(1561,131956831748201),(1564,9003056068993060839629),(1565,8855473066865884733464),(1566,8855473088856117289024),(1567,8855464081656862548032),(1569,37783433354935644281102361),(1570,8486515702030119624841),(1571,134705074331846),(1572,8817967041336427544608),(1573,309519164374105167747145441300),(1574,1245305),(1575,711647910324084761),(1576,2031641),(1577,16644243480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691951,get4 s2691951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f425f83df031d 0x20e450785290b1e 0x204c36d87011106 0x1a8c353855b0ab2) (w 0x93c1ad88710d42 0x6043b9417f8656 0x12e4614805502fe 0xd40108aed004e)) (q (w 0x1dca0bfc091014e 0x34c3d0827d1062 0x29c0bf84730866 0x93c01380550052) (w 0x20e20bfc0350122 0x1b7c441807d073a 0x11cc342868b1026 0x64c1928327045e))) (q (q (w 0x33c3d0843304fa 0x29c195817f01a2 0x30a402a8029016a 0x8457680270972) (w 0x1e6401a8091049e 0x863ad81ff037e 0x2e3c0e84027885e 0x10a401040298d32)) (q (w 0x15621787c8806b 0xa439540918042 0x7342e7814705de 0xa6127832b035a) (w 0xa4395867500a5 0x8405388ed039a 0xa63e7824f0f96 0x21842d189590f45)))) (q (q (q (w 0x5fe2008609062e 0x12344438a470f11 0x24c20c7c32b08e6 0x2f415781dd0a56) (w 0x129406d892703a2 0x19c43268053031e 0x1a9440188130db6 0x5ec42486a10d46)) (q (w 0x29c195817f0ee6 0x93c3e585b30042 0x1f4c20086090f9e 0xe42014c7c70052) (w 0x14e2c2897f074a 0x1edc28684f10051 0x1e6404887a1006a 0x1f1a014c7a11612))) (q (q (w 0x1bc1fa417f8852 0x24820a5c90f0296 0x242014c7a10052 0xa42d985c30c2e) (w 0x26343e440298f42 0xa60148021085e 0x27c2048c1750e99 0xb6c47141758ab2)) (q (w 0x704111806c831f 0x2f8a036c4d1035e 0x2b543db41ad804e 0x207c34288030356) (w 0x84053802904fa 0x1e644ef884c837f 0x30a40c98714839b 0x44483856f0f96))))) (q (q (q (q (w 0x7343db81dd8c2e 0x11743e481bf0f32 0x1b7c17b81150226 0x1cac43486a30d16) (w 0x9c3e9881f0c76 0x29c014827d035a 0x7743cc41138042 0x1b7c05e81bf0f6e)) (q (w 0x1cac346864f0d16 0xa413e881f0c76 0x2f622e8021014e 0x4bc1b8852703a5) (w 0x194435787cf073e 0x276431089490822 0x20d4007859d07ee 0x5040a1848d01fe))) (q (q (w 0x37407081110f12 0x1f2405e80db01be 0xbdc05d845d0f8e 0x207c34686c90c72) (w 0x9f40d680270fa6 0x44c01080a70052 0xe9423180528177 0x2cdc33782510e8a)) (q (w 0x30a447687cb0326 0x6ac2b789070f32 0x1f243b980110c2e 0x6b43e980210052) (w 0x14e01080290182 0x1dd405ec4470951 0x3763db827d05d6 0x11cc24681690f11)))) (q (q (q (w 0x2524309859b01ba 0xa401080a70a22 0x30462587ce81bb 0x3743db832b05d6) (w 0x6b43e98021014e 0x22ba010c0530052 0x843e4402985d6 0x863e380bb004e)) (q (w 0x9e2f1889f1581 0x1f2a010c0350041 0x11744fe403582ae 0x201c0ab87cf0f96) (w 0x1dcc2e5893d0e62 0x11cc01087cd0f9e 0x29e17b89ac80a7 0x2e4c05dc81513ed))) (q (q (w 0x14e02987d281bb 0x55c39887170f95 0x11cc01087cd1726 0x212a06fc7cf0fa6) (w 0x23b4278818b0db6 0x171449b87310f96 0x1f343d48b9302ae 0xb642d984730042)) (q (w 0x1f4c06f82eb0f42 0x2f5c3db40df8f9e 0x14e02980df0f52 0x282c5c683c10729) (w 0x149c4b8848f1512 0x1ccc37386db0aa6 0x172c48d87350e02 0x13cc5c98731100e)))))) (q (q (q (q (q (w 0xa5c20785e681bf 0x38643488071426 0x2fbc2aa83c10685 0x179c5d4864308b6) (w 0x1f2a088c4f30a4e 0xe4428d839304a6 0x1f1c243848b0b8a 0x16ec5b888590852)) (q (w 0x843e680530932 0x44e3e784730fa6 0x1edc30b865f17ed 0x843e68113022b) (w 0x452089c7cf0fa6 0x44c3ad805716e2 0x1f4c3e780530f9a 0x14e5ed8a550042))) (q (q (w 0x15dc35b82090c81 0x1c0433f86b5152a 0x1ca452688130dba 0x27f440e87210e4e) (w 0x149c2a983510966 0x1af2089c5cb09e6 0x94c1df867f0d62 0x154c279811308b6)) (q (w 0x1f3c3e9835116fa 0x185c30986090f6e 0x843e684b30932 0x3741df8484822b) (w 0xbac621844b08b6 0x172c476811316fa 0x1f4a097c7cf0972 0x1f3424c812f1066)))) (q (q (q (w 0x4be08a841b0042 0x1edc305865f0fa5 0x843e687cf025e 0x9aa097c429022a) (w 0x311c2a7838b07ce 0x4bc28e867915ca 0x8421487c7022a 0x12b2097c4b900a6)) (q (w 0x170c623854f078a 0x45601087c7022a 0x172c2a980bd1039 0x105406e40bd9362) (w 0x185c3db8b7d05d6 0x13cc4768115017a 0x2f6c52a87cf0fa6 0x12e4097875b00ae))) (q (q (w 0xd401087cd00a6 0x201c49d80e0806b 0x194c56440538a4e 0x5ec57940bd865e) (w 0x1c841ef8bca81bb 0x149c2798919103a 0x3862e584b30aa6 0x115c24e885308e9)) (q (w 0x12cc5c985fd01c2 0x154c29385cb09e6 0x8431685c681c3 0x4be18487a0822b) (w 0x5060d283070541 0x386070881513f9 0x50e1b781990de1 0x1a604c8a4f00d1))))) (q (q (q (q (w 0x1c4434c88131019 0x27ba0b4c32b0e36 0xfb444541998916 0x34606887a0834b) (w 0x1e820d5c7fb0f41 0x1a7c3d041ad8516 0x156c500857a837f 0x6760ce87a0839b)) (q (w 0x1e820e9c2a10f41 0x1fe43d041dd854a 0x7e615187a083c7 0x1e820ffc3070f41) (w 0xa7c3d04221854e 0x35606a87a08447 0x1e8206cc29301b1 0x32c3d040cd819a))) (q (q (w 0x34e06987a08197 0x1e82117c5b70f41 0x67c3d042418b72 0x94614387a0833f) (w 0x1e82129c29d0f41 0xc043d042558512 0x9ae18187a084d3 0x1e820d0c1a10f41)) (q (w 0xa4c0d441a7834e 0x9de18b87a08353 0x1e82140c3150f41 0x23cc3d042879046) (w 0xa2e49b87a08513 0x1e82148c6310f41 0x232c3d0429d91fa 0x2be14980ae853f)))) (q (q (q (w 0x1e82150c9530f41 0x1aec3d042a3932e 0xa9e48087a0854b 0x1e8215ac8c50f41) (w 0x26d43d042cd9382 0xc0e4b787a08603 0x1e82183c9af0f41 0xa4c19043099342)) (q (w 0xc5e4f287a0862b 0x1e82190c9c90f41 0xc4c3d043259526 0xc9e56687a08627) (w 0xc721a1ca910f41 0x2bbc3d0431d8526 0xd8653287a086b3 0x27721b8ca2b0f41))) (q (q (w 0x14dc3d043738526 0xc6e149831a870b 0x1e821c6cbd50f41 0x248c3d043958bea) (w 0xe7e14987a4873b 0x1e821dec81b0f41 0x85c3d043bf977e 0x1ee03d87a0842f)) (q (w 0x1e821e0cbe10f41 0x216c3d043c5931e 0xf5e5b787a087ab 0x1e821efc86f0f41) (w 0x8643d043e19182 0xa4e14988268433 0x1e8219fc33f0f41 0xb4c3d043f78d06))))))) (q (q (q (q (q (q (w 0xfe631987a085a7 0x1e82004c0090f41 0x22843d0404f809e 0x103e4d987a0881b) (w 0x1e8220ec90b0f41 0x20fc3d0443792ea 0x11d647887a088af 0x1e820d1c1a30f41)) (q (w 0x8d43d040ab8156 0x4de09b87a0846b 0x26a0a0c1410f41 0x9f455143f187e2) (w 0x12961b98a74893b 0xce6241847f0671 0x17fc3ff83c30909 0x28045c844858b96))) (q (q (w 0x2842bb8b8b0586 0x1c043898807041a 0x204c16385a70e32 0x172c2de83970e22) (w 0x1b8c0f481d48587 0x1c3225ec123057a 0x190c5f7864906da 0x442270c527100e)) (q (w 0x65c2c88297113e 0x14c37f86e512c6 0xca088c2eb09e6 0x281c33581170062) (w 0x18ec2fb86ed0cf6 0x4440138a510e56 0x304293835d048e 0x1a8c4b181970966)))) (q (q (q (w 0x13cc02986e50c96 0x9a4110403185d6 0xb7c363403384aa 0xbd40cb896280a7) (w 0x45e17885e48223 0x27b21aec5cb122d 0x1a6444082ad0b26 0x1f4a271c71b0e22)) (q (w 0x10c43e144e59352 0x298c07d847489cf 0xddc26b88ee88eb 0x138e0db84e289af) (w 0xac60da80e50561 0x14064bd8bf9095d 0x2e6a05dc0bb0d69 0xcac43f8591157a))) (q (q (w 0x21fc3748b9a8a1b 0x234c2a985118d2e 0x211446c45158656 0xcac43f45238fee) (w 0x22a414b4529836e 0x114c13e82eb10ba 0x6dc28886668a57 0x14d60d681f88a23)) (q (w 0x3a229bc0d10249 0x22dc1598039050a 0x19140db84fd09c6 0x1c6c34c867b0df6) (w 0x159c15a45478656 0x1cdc5fd45558bda 0xee01d812c8acf 0x45a096c2db1849))))) (q (q (q (q (w 0xcb44f9411788ba 0x82610488c88ad7 0xe1a2b8c0c10be1 0x2e6a17cc95b05f2) (w 0x22042a981cd0956 0x1c6438087111026 0x11fc2418388839b 0x841c782f88957)) (q (w 0x213c01b881085f3 0x163c53085f8871f 0x119c43545778b92 0x15f6035863e88cf) (w 0xd43cc80190f99 0x2bc16540198042 0x121c1c840af9112 0x15fe52a87d08597))) (q (q (w 0x15f62bf857d1665 0x213a1e4c3c916ed 0xcd4401881317ce 0x18402d800c866b) (w 0x90c12780930f32 0x30ec004886c80b7 0x2204409880880c3 0xefc3cc457f8aa6)) (q (w 0x16062e68862877f 0x184c1f983a506c5 0x1d7400a881886c7 0x563b3875f06c6) (w 0x1e020e7c32b039d 0x13221b1c45308aa 0x19b21d2c391087a 0x43c47f44c98afe)))) (q (q (q (w 0x16160d08724821f 0x15e22cdc8510bfd 0x16342c484f10aa2 0x7de0fb87988af3) (w 0x16f413d83071835 0x1c9c34c8877055e 0x11742e585e50e56 0x1f443c48773066e)) (q (w 0x4bc16c82a10f52 0x1f4c0af80db0546 0x85c52c811f024a 0x1f1c06987c91646) (w 0x4bc1b0800c825f 0x62c0e9412f8f8e 0x2b840f3859d0b56 0x3e4028805d0f32))) (q (q (w 0x6860d08798842f 0xc1e3b58b3f0edd 0x11742e588c71001 0xb643c48c090f52) (w 0x16ce15087d08b1b 0x2d6c36b80811331 0x1b8c30c83650646 0x12342c687990086)) (q (w 0x18f402e8b3d08e6 0x1f4c53a80f90246 0x2062d9810d00d6 0x2d6c54583370f21) (w 0x1743cc8051042e 0x1c6c33a87a9138a 0x16cc04080a50b7a 0x11cc24687990b1a)))))) (q (q (q (q (q (w 0x18f459e805900ba 0x1ac3e98a750246 0x4bc07c87c90542 0x7e2040c7c7021a) (w 0x772052c59d0b56 0x68a097c0cb035a 0x241404841a383fe 0x6b621680808123)) (q (w 0x6aa10bc1a70839 0x34403d441d867e 0x163622a877280f7 0x1f2c01080e10f99) (w 0x2040d680e18fa2 0x16cc1e387f08b67 0x55c3e843c7835a 0x1f421e3c1ad078e))) (q (q (w 0x6b41e387d30c16 0x115403d877e878f 0xd8a03dc4470c16 0x1f1c1e3807b026e) (w 0x1f4203dc081035a 0x1ee0d6807b07ee 0x10720d6c1ad0fa1 0x32c29a43c781f6)) (q (w 0x10761b8874e87ef 0x133a29ac0fb0601 0x1e22267c36106e2 0x1b4440987a9100a) (w 0x2441b1816f0946 0x2b1405180b082df 0x5bc19e823502c2 0x16ac1ff84730282)))) (q (q (q (w 0x48c01e86ad167a 0x148400683c701f2 0x182c09b87d306c2 0x185401088570c0a) (w 0x1482051c4cf0836 0x18540108605042e 0xe1c0b541378836 0x13342a6838b092a)) (q (w 0xc0c29085a904a6 0x68c53b815f026e 0x1854051800701a6 0x182c20d860510ae) (w 0x1f1c03d81ad0042 0x107a03dc0810932 0x3e40908043014a 0x28e0ab87988103))) (q (q (w 0x2ff402b8bd900f5 0x1743cc407b80f6 0x29601087cc80bb 0x1ea4185833b0229) (w 0x185c5fe41378ee6 0x2a3209bc1370283 0x5041b4851f17ee 0x25c425287a90042)) (q (w 0x2e4c35a84150646 0x1c844098881027a 0x4dc03d85cb014e 0x4de03f80210f9a) (w 0x179423e837917dd 0xda408c82d90486 0xcc4434880706ca 0x1e6428884170646))))) (q (q (q (q (w 0x2acc30b803509e2 0x172c0ac855304fa 0x29409b807b00fe 0x114c070413797fa) (w 0x55c01a85bb0f92 0x250a070c07f026e 0x2cf404889c508e6 0x29b4381800d16f2)) (q (w 0x1c8c3c480f507ca 0x1f346198553036e 0x15bc010807b0f92 0x1f1c070879900fe) (w 0x172c0534091826e 0x185c01a8114814f 0x1fe03f856f0122 0x1f1c0108aeb0f51))) (q (q (w 0x29b203fc07f026e 0x39a048c02101de 0x1c2c3cc407f80fe 0x7cc3cc40e1806a) (w 0xbac0ce828881cf 0xf0c37d411585b2 0x221c0a0cba3026f 0xe640dd415f8b22)) (q (w 0x5be409848482c3 0x944258831f1505 0x6b620e800c8347 0x7ce0bd816d0ea9) (w 0x7ce0f989250ea5 0x22d43c681710ebd 0x304c607875e842f 0x94e213878a846b)))) (q (q (q (w 0x340be805f0e7d 0x17c39e417d8ed6 0x5f40b68173001a 0x47c53a812501da) (w 0x35c37182bc82fb 0x35e128817d08ae 0x5f63a384270e9d 0x3cc12880410579)) (q (w 0x35c079812301ae 0xc2c22b8bcc8617 0x3445e640d781ae 0x34408f430b81ae) (w 0x5cc0d6433b81ae 0xc0c00641ad8f2a 0x94a181c25110ae 0x1b0402f817d02e6))) (q (q (w 0x3dc0768303035a 0x494185833b01f6 0xe3202fc0d701a2 0x17c62640d790ae) (w 0xa8c0ae814881ef 0x10404a414980de 0x1cec0c2874882bb 0x60c0c3875e82fb)) (q (w 0xa2c43389c2835b 0x33414e8073001a 0xc045e0834501aa 0x1f7c0d580d7057a) (w 0x84c145425384a2 0xc4c03982631386 0x2f0406a8395053a 0x6ac06b82bd0602)))))))) (q (q (q (q (q (q (q (w 0x94412981850ece 0x5f410b80f7027a 0xae2129c05f035a 0x2f0414e801f1502) (w 0xa9c0fc81dd00de 0xe5400688570547 0xa9e09e82510ece 0x1ff442b80d50545)) (q (w 0x3f415381850fbe 0x6b40be82530206 0x3dc02f8251042e 0xfbc231814a82fb) (w 0x1bc52786f707d2 0x8c4006808501aa 0xd1c15c80fd0206 0x3540a4406f84a2))) (q (q (w 0x1be037829d0ffa 0x424042c4290f15 0x215c07ec3d5001a 0xa7407b81710f2a) (w 0x17c0be806f0eb6 0x1e540b887668293 0x215c0df80fc8297 0x5f4037814b02e2)) (q (w 0x1e3a07ec05f01ee 0x19e43c980bb0b0a 0x616010879110ae 0xfcc04c803f00d1) (w 0x6143cc84770f26 0xc8c11b823d0466 0x1a6010879100be 0x21600681010109)))) (q (q (q (w 0x293c08582f91689 0xae41188239010a 0x9dc3e980690642 0x5c407e82d9053a) (w 0x5f4037814b04a2 0x1d92034c05f01ee 0x1f4c16c8477002a 0x9441ca83df03f2)) (q (w 0x1d8c42b8499027a 0x563cc832f0042 0x1d9461985530d65 0x1e643b183db07e6) (w 0x2141198098810b 0xc840a4875d0902 0x1c0848045007e 0xcbc0a58021002a))) (q (q (w 0x5f403780690eaa 0x52c01a805f01ee 0x5f407b805f00de 0xfe02f875a802b) (w 0x5401f81830e89 0xc942148746802b 0x334189800d0392 0x35c15e8bc101aa)) (q (w 0x60c627874f0356 0x540be80f704a2 0x84a022c05f0eb6 0xfcc30980991446) (w 0x15fc33681e080d3 0x1a43b284fb049e 0x72414587990316 0x6bc14e8041008e))))) (q (q (q (q (w 0xc0419180d5072a 0x6ac06b8763057a 0x17c12887670042 0x540be80f7027a) (w 0x2f043c44069808a 0x72413a809300e6 0xd3c0068041008e 0xa7414580cd01aa)) (q (w 0x1a74012815c80df 0x184c33c8a2303aa 0xa74145806f07e6 0x6ac06b82bd0602) (w 0xd3c128802110ae 0x5c4022801502fa 0x1d404a402580d2 0x2f0447583a3101e))) (q (q (w 0x1be1f980830d0e 0xa740f183bd0019 0x2160d583471782 0xa1c0e9406f80de) (w 0x1e6410984f7028e 0x98c48a87e700b6 0x2f0414e831300e6 0x2d140d58323068e)) (q (w 0x20c3f681350aa6 0x2140058007127e 0x943ca806f0fe2 0x54022806902e2) (w 0x1e12880f702fa 0x563bf817b0ecd 0x3dc00a89c701ad 0x17c00381f30206)))) (q (q (q (w 0x26c1f9877c804b 0x87c23b8071003a 0xc7c1918bc1073a 0x94425881a305b2) (w 0x1163cc877b069e 0x94415e830103a9 0x8402287d280b7 0x8402d8bcf10ae)) (q (w 0x1df201ac35f006a 0x6bc08a87791086 0x141c3e9815717b6 0x41c52a840f00b6) (w 0x5ec06e877b006a 0x540108857007e 0x7cc11a802501ee 0x1d9a003c05f000e))) (q (q (w 0x122c1c84015876e 0x18342368025890e 0x119a01ac2770ad2 0x14942bc403f8c1a) (w 0x16e2da82d6808b 0x11d202fc25111ad 0x157c247406980f6 0x1c6063814280df)) (q (w 0x5d2041c16d15d1 0x13f417d40858ab6 0x2562e58bc68127 0x1e6204cc5ef0aa9) (w 0x9843cc40c78a3a 0x35e132879881ab 0x1e6206ec19d0f31 0x9bc3cc40f784ae)))))) (q (q (q (q (q (w 0x40e28d879881fb 0x1e62085c5190f31 0x144c3cc41158a1e 0x50e1388798826b) (w 0x1e620a3c2590f31 0x18c3cc406580ca 0x5260cf879880c7 0x1e620a5c1e90f31)) (q (w 0x7143cc41578386 0x5d60e3879882bb 0x1e620bdc1cb0f31 0x7243cc417d83d6) (w 0x6160f787988307 0x1e620cec1ed0f31 0x7c43cc419f83ea 0x6b60ec81d48347))) (q (q (w 0x9ca0d4c1d90351 0x76429041bf83b2 0x19e0ec80668387 0x170a0e2c0c71569) (w 0x8ac0af41c78c26 0x2e7c15782b30506 0x57e2e5832b1746 0xfc20e4c0630bd1)) (q (w 0x51c10241438286 0xc0cd40d781ae 0x18bc31580e90cc6 0xa6456882db05ce) (w 0x15c415781bd052e 0x18ec34c827d055a 0x3a61ee84788007 0x320cdc2eb1581)))) (q (q (q (w 0x18c02e814b15c6 0x25ec17c83908297 0x1e520e5c613074e 0x6743fe824306aa) (w 0x7560c183a3057e 0xf604d803d012d 0x26e332888f0245 0x26e04d83a30019)) (q (w 0x195a0ecc05d0019 0xb9c5ca41e381f6 0x7ae032812283d3 0x129a0f6c0fb0619) (w 0x2cec0d641ef9336 0x2364422846083e3 0x2a6401841f38652 0x1b9434c81288063))) (q (q (w 0x311c1bb89710dd6 0x444038847305c6 0x9f406f806f004e 0x12cc29385cb0182) (w 0xccc01d402789e6 0x136426d86b51792 0x154c37286ff0e62 0x6bc516406f8b96)) (q (w 0x204c4dd8b6508e6 0x59a038c5531102 0x35a06fc421146a 0x44632a819f051a) (w 0x204c4328a190cd1 0x7d60718c108253 0x6dc502847316c1 0x201c409815e83f3))))) (q (q (q (q (w 0x1c6c38987110d32 0x181c06385c682bf 0x16641e68b6c8427 0x85e0108a630caa) (w 0x8ae06981490445 0x62e0d7818b0345 0x6b20d1c17b0391 0x40458082bb046e)) (q (w 0x13240f241c9851e 0x2d22118c24f09f6 0x8ce08f812300ba 0x8d60fb8bed01cd) (w 0xafc15e8229033d 0x8a60d08358833f 0x14b45c183490711 0x4bc006423793e2))) (q (q (w 0x5f602e806302fa 0x253211ec1550e39 0x622129c17b022a 0x62617882df0cc2) (w 0x20da0cfc19f01cd 0x145212bc32d0abe 0x12fa12cc4fb036e 0x14cc4ab8533032e)) (q (w 0x55c02f419785ea 0x7da02fc1ff11f6 0x574020820501ba 0x2f4402d88548083) (w 0x7fe12e850b0a76 0x98609a817506f5 0x1c6c34c81b708c9 0x2ca2131c7111102)))) (q (q (q (w 0x35c2628abb150e 0x21541d982cf0b42 0x35e08585b50a76 0x202c5a782390111) (w 0xdfc1ec8b2d0702 0x6fc2c440898916 0x98a0dfc56d0a86 0x1a6419b84e309ae)) (q (w 0x23d455d42638e36 0x26608581a10132 0xae10d802b0351 0x6a629d8009009d) (w 0x1622020c0410309 0x1e5a10dc3ed0a8a 0x9963f787b50c22 0xe42137c97b0721))) (q (q (w 0x9c64bd897f12fa 0x174139c0630019 0x52e0a5812284eb 0xa22143c28f04e9) (w 0x32c166428981ba 0x42420740ed81da 0xa0414441098306 0x9cc0fb4281845e)) (q (w 0xf0401981470082 0x904097810b01a2 0xdb450440338342 0xa260a381f68083) (w 0xadc145c21f0339 0xda407b84dc851b 0x13ac1c185dc81ef 0x67a14cc21d09d2))))))) (q (q (q (q (q (q (w 0x2b40bd80fb0346 0x88a14ec115096e 0x132c58d83ad15ae 0x4540d08241098e) (w 0x9540ee42a3896e 0x9041308b1b040a 0x4d425b80ab0342 0x74e12a81d283bb)) (q (w 0x76a153c2390359 0xca40d8881103ea 0x9f434c82b111b2 0x1dbc533874283eb) (w 0xade1848b1a855b 0x46a12ac2550bb5 0xff4383411b81ea 0x1c0c04d4285850a))) (q (q (w 0x11e02382a68137 0x462153c0fb0355 0xbac456411984fa 0xb3e17581da859b) (w 0x13651a804d070d 0x2e320a1c0750285 0x9d20fdc1fb143e 0x4d40bd81111602)) (q (w 0xb5e08387548223 0x8e451a816b0581 0x5ae07d834702ce 0xd9c1c8813302c9) (w 0x4ce1888445165e 0xb5a0b2c27f031d 0x52c2e2418f81f6 0x1d6c2d7814b81f6)))) (q (q (q (w 0xf9211cc42f0fa2 0x15dc35c42d780ca 0xdc0dd81c10966 0x91c54b88d30aea) (w 0x250434c86db0e02 0x1ce439887330e6a 0xb6434d807d0ab2 0x309c4538165174e)) (q (w 0x1024201849f0936 0x11242ef84470816 0xcac13e85af08a2 0x1d1416b8788806f) (w 0xdc0c381770eb6 0x8e421787d10f52 0x84c3e840378f9e 0x10bc3b34037806e))) (q (q (w 0x1f442d78ad880fb 0x40c2e04037806e 0x114c3e941bb8b62 0x2943e84037806e) (w 0x2fc0f187a8814b 0x11543b987cf04b2 0x1ed211cc0a5006e 0x2bc43f48c0703c6)) (q (w 0xd8a16bc0bf14d2 0x29411c82d714d2 0xde01b84530fa2 0x184c25782f91295) (w 0x13421042398332 0x3084094404d8796 0x1f2216bc32b1006 0xbee52a82db806e))))) (q (q (q (q (w 0xe420b7c16f0d09 0x111c11c430397e6 0x10844958b728617 0xc362468021020e) (w 0x1ea457a8c1f087d 0xc3417c8b45137a 0x123425382eb0042 0xc4654c87ce85f3)) (q (w 0x1d943aa832f08ed 0x1f3c05e87888643 0xc9617c82eb0642 0x1a8429788130925) (w 0x2d8c2388165065b 0x3041278171065e 0xc943b187eb0f22 0x172c17c80210972))) (q (q (w 0x1e3c05e87e4864b 0xc4617583210622 0xc443f18a990fd5 0xc2c17c8021064a) (w 0x1f4c22d844b088e 0x110217cc2db05f6 0x2afa188c80b1256 0x1ec43c9827d0652)) (q (w 0x11dc52486908643 0x301c0fd4325849e 0x120c124872b0c92 0xca457a815903b6) (w 0xc943d887930642 0x165a0fdc5cb05d6 0x76c21f81b5080e 0x93c197827d03e6)))) (q (q (q (w 0x1fac3c887af1532 0x842e5831103f6 0x78c22d844b05d6 0x1f4c17c84470472) (w 0x17ea0dac2db05f6 0x1d943d8832b02de 0x2dc43d4416f85d6 0x5440e2841302de)) (q (w 0x3040144151861a 0x5443b187eb0f5e 0x5460e28021061a 0x204c434820f06b9) (w 0x2b240b286a10d46 0x1e4c0b8832f08e2 0x5be175839f0eca 0x2ec11283530061))) (q (q (w 0xc617580bd0f1e 0x1d543b0832f0175 0xbac0b780a30062 0x594293832c8063) (w 0x5c419784711592 0x1d8c3f587910182 0x842e581510062 0x2d1a018c1c505d6)) (q (w 0x9d4091812501f2 0xb6c0da80310122 0xbec3e9844b08b6 0x86a018c037088e) (w 0x1764102856d04be 0xfc154831b037e 0x6641c8854107da 0x100430485af0042)))))) (q (q (q (q (q (w 0x54613687c8817b 0x5440b2c45d0ee5 0xe42018c031006e 0x183424684a110fa) (w 0xc601887d0806f 0x5aa0a8c813106d 0x186c2fc8305119a 0x298c2d1859d0b56)) (q (w 0xfb4012416b81ea 0x1834012c5010952 0x50e032814282df 0x166a0b8c4390f75) (w 0x182c0b841998aa6 0x10bc43941718062 0x70a0b8c1710f92 0x1f43ef41b58b62))) (q (q (w 0x156c5bd407d82e2 0x25cc06a8bae82e3 0x1d9432f876081ab 0x9c3e641bf8ec6) (w 0x6fc3e787a90f96 0x1f4c0b280f701aa 0x185c30585c30376 0x1edc03e87d10042)) (q (w 0x6d42e340278062 0x35630b80210b86 0x1edc03e80270fa2 0x1f43e8830b0062) (w 0x47c0778274804f 0x3de02e812280fb 0x1eda0b2c61904e1 0x9c3e8807f0062)))) (q (q (q (w 0xc603f87b6804f 0x19ea0dac5570cf9 0xb020ddc2e305ea 0x28d421185ab008e) (w 0x6fe2468ab8808f 0x11ac0edc60d01ad 0x11e023816683c7 0x2292038c0710df9)) (q (w 0x7ce17482d70d42 0x7ee351886905a9 0x1c62a980710af5 0xe0c09080a90339) (w 0xaf4535827504f2 0x2cac0f58b01057e 0x1fda054c0fb02f6 0x2c0c023412183f6))) (q (q (w 0x28d40ad80fb139e 0x30c0024047960e 0x2fe2002c27d016e 0x158c04440b792f6) (w 0x5dc23d85668113 0x226413a86368187 0x189a0cec23301de 0x5ba0fdc0e501c6)) (q (w 0x122c0f7420f88d6 0x39415741ef86fe 0x22ac3958699002e 0x5e175832904fa) (w 0xcbc455868908c1 0x6fc3c440e585d6 0x65c40387a900de 0x12cc4fe80190f6e))))) (q (q (q (q (w 0x1f2c476811309e6 0x29543e985cb0146 0x843e6875b0826 0x1f4401387c90f9e) (w 0xc8c06f4019817e 0x2fc5f1406f891a 0x123436141978fa2 0x2dfc3c486e50646)) (q (w 0x1f4c17580e50c6a 0x96412787a9032e 0x154c06080d50f6e 0x1d6c3e487cd0f9e) (w 0x6461880bf004e 0x1daa00cc7d10042 0x48c07a8899019e 0xea206ac1f3024a))) (q (q (w 0x5dc2a4894507ba 0x1a840de847b0186 0xcac16b851501aa 0x1ea2061c4f30826) (w 0x29543e480c316ba 0x9d420981130fa6 0x1f2c03f87b70122 0x843e687cf0146)) (q (w 0x30e00c87d1004e 0x202c4bc83750f3d 0xbac1678aac81ab 0x195c02341138656) (w 0x5de07d8021091a 0x3c607887030019 0x65e32e89050f12 0x5dc3e980e50f11)))) (q (q (q (w 0x1c40cb87c914aa 0x24412c87a901f6 0x93c01087cd1862 0x30c3e7807f0f6e) (w 0x663e880270032 0x1c6053889f14b5 0x29e0c281d703ed 0x643e8856f0021)) (q (w 0x2fc3e440c38f6e 0x2ad43e440e5937e 0x65e05f8177818e 0xfcc27680b70179) (w 0x2ed205bc607069e 0x19bc43486bf174a 0x25843a2824d03ce 0x64c27b80c1016e))) (q (q (w 0x843e687c90f96 0x2de303819701ca 0x1d143c48613164d 0x1aac29c8ac90f92) (w 0x1f4c17588ab0e56 0x640cb80bf016e 0x1d6c06180270fa2 0xc3c2958784816f)) (q (w 0x167c10b83e50fa6 0x84c13a85c50b3a 0x2440868413018e 0x8fc3f740bd8062) (w 0x239c07887448183 0xbac455872b0d56 0x29a407a80910fa6 0x1e2205ec031017a))))))))) (q (q (q (q (q (q (q (q (w 0x2f401887d3061e 0x184c06a40bd94d2 0x30e05e87c909de 0x1dda072c0bd02ed) (w 0x1ffc23986570396 0x3ec3c4832f1622 0x44c35588130f52 0xbac455872b0e42)) (q (w 0x30c0188a690fa6 0x6405b80e5017a 0x13a200cc0270fa2 0x9e25b817b022a) (w 0x5ec15e8287033d 0xf40464031826a 0xc7410a8073122a 0x20da01ec14f0526))) (q (q (w 0x1f1a039c357107a 0x1f1a046c01917fa 0x2f621480b78032 0x1d92061c07f0eb5) (w 0x1eda03fc7c100fe 0x1f4405e80c38186 0x2de27280b681cb 0x26a078c0a30f95)) (q (w 0x26e3c4862301e6 0x39417580e101e1 0x2363e880b7011a 0xcbc3d4809b0eb5) (w 0x2945b88b7f0646 0x39412780b705d6 0x66a046c0bd011a 0x26e13e81b71176)))) (q (q (q (w 0x1be2046c08d0f9d 0x840604095812a 0x296046856f0fa2 0x2ff205bc0bd0eb5) (w 0x643e3808d038a 0x102c04d40bd8fa2 0x26a405284e50226 0x2f407280190f8e)) (q (w 0x3cc53d84bc8137 0x25543a240a58042 0x1e244d5845f088e 0x170c2e3859f014a) (w 0x2dc05e86130f52 0x1f2407284e505d6 0x1f4400c87c7084a 0x70200cc09b011a))) (q (q (w 0x82c108408d871e 0x29621680188137 0x2bc61c83c90721 0x2be2da84b7022a) (w 0x174c19981530591 0x204c38d82e304fe 0x1da205bc5cb0e22 0x10b43ed40bd8afa)) (q (w 0x111401b40c18032 0x183402d80d6806f 0xf603a803c80b7 0x15c206bc60f03fd) (w 0xcac56a8839047a 0x1c44409871b0d32 0x2b4a070c0190b7a 0x1bd2072c2e70412))))) (q (q (q (q (w 0x3840cd40f18aba 0x2ec2070c2eb0b96 0xaa079c101051e 0x14ec2da8bb917f2) (w 0x247c25b850b0a96 0x234469402b8c1a 0x12dc59c408d8656 0x15f43e44101822a)) (q (w 0x11cc44841138f6e 0xcac4698897035e 0x1c44409871b0d32 0x5de218801882a7) (w 0x1dcc3e581e30f9d 0x1edc10387a882f7 0x13fc16241938f92 0x2520cbc0190a4e))) (q (q (w 0xa6c50f409585d6 0x102c2418869100e 0x20a435183a10896 0x172c590858b102e) (w 0x5dc3ad419f865e 0x244450d84de82ef 0x4443e341bd911a 0x30740bb8019166a)) (q (w 0x2d5c01841bf8032 0x94c14e83cf0faa 0x6fc3e68177004e 0xc643d8018804f) (w 0x308c0bb829d0f8d 0x64013856f0062 0x5c25d8720804f 0x101420580b90bca)))) (q (q (q (w 0x2cc175819b052a 0x2cac3db87890656 0x172c0bc877302ca 0x1ea413e8b3502ee) (w 0x5cc624419b8032 0x11cc3a285830486 0x25541f68541150e 0x26445fc8391024e)) (q (w 0x2fe418141278c1a 0x18344c881bf8112 0x2cd40bb819b0fa6 0x1f2400c87c7004e) (w 0x620cdc019183a 0xd341b541c18c7e 0x2cac07e861906d2 0x2d0413a811c838b))) (q (q (w 0x1e220e5c17701ea 0x72c20580b9002e 0xcac0598297016a 0x1edc00c827d05d6) (w 0x1ea40bb8261038a 0x1f243e784b70972 0x2ce01381c10336 0x196a02dc05b0fa5)) (q (w 0x6bc03684e90aa2 0x72e07288d3071e 0x2cc3e4805b0f9d 0x23202dc7cd0336) (w 0x204c12385730cb6 0x1a14613843f1006 0x2ce16a80c505d2 0xa420580b9002d)))))) (q (q (q (q (q (w 0x8ec20c8232802f 0x2bc5da84a703de 0x2cac3c480170fa6 0x13fc27880b30ee6) (w 0x15bc3e487a9096e 0x1dca00bc01902ee 0x44c3e98071033a 0xc43e387a9002e)) (q (w 0x308c0bb805b004e 0x5e00c805b0ade 0x5dc08881cf0f51 0x5dc08887a8804f) (w 0x20c0028ac28053 0x9f431d8177021a 0x1c6c34c832b071e 0x2d7a002c0190b7a))) (q (q (w 0x1f4c01f8a8705b2 0x36c1bf89cf0722 0x9c0148ad502a6 0x1c6c34c86ab026a) (w 0x9e00b80190b7a 0x18640e2831506d5 0x5dc088816501fa 0xc62ef87b70053)) (q (w 0xc408980290f89 0x68c5ae4027804e 0x9c3e740298c7a 0x1f24013c7cd0f8e) (w 0x1ea405481768063 0x1f34018856f069e 0x143b9405b8382 0x15ac04640a9802e)))) (q (q (q (w 0x10cc05a8473025a 0x36c0bb8a7f023e 0x1e24517874515aa 0x16c07280a91656) (w 0x1aac34c863b1026 0x1f342de871b0e22 0x7040bb8031002e 0xa40bb405b8032)) (q (w 0x2e345e484e0811b 0x2343d688df0142 0x1c0438888130ade 0x201c2e5891b0e32) (w 0x2a600c85bd0e26 0xcdc22782c90925 0x1e3c2f2813f0a5a 0x65c17b8a39058a))) (q (q (w 0x1c44409871b0c76 0x1c4c40385cb1236 0x2be13e80190b7a 0x6ec408800f03f5) (w 0x11cc4fb83370866 0x2bc18387790ed6 0x1a6404681771656 0xcd438988070e36)) (q (w 0x642de87110b96 0x2a60bb80a9033a 0x1edc057c06b0fa5 0x5dc02d80170152) (w 0x1382054c0310382 0x28417182f50ab6 0x16f410682c30e26 0x1fbc29385cb0032))))) (q (q (q (q (w 0x1f8c3df817700d6 0xc400b805b0152 0x1ea2018c7c90382 0xcac0e5405b811a) (w 0x1a6431d881300b6 0x16f438d87110d56 0x16e25b81150032 0x1dcc050c19d02ed)) (q (w 0x1c604687a900e2 0x15bc0e0805b0f6d 0x16e00b8031004e 0xbcc1c7806d109d) (w 0x1e5c24e833705c2 0x1ac0508b2b0f02 0x1a6431d807100b6 0x12dc3d485bd0e36))) (q (q (w 0xc400b8115011a 0x5dc0e080270ade 0x5e3e487cd0032 0x13442168019084e) (w 0x62c45940278032 0xbac13e85cb059a 0x2dc23786808063 0x172c197871f0956)) (q (w 0x1c6c35582eb0032 0xcbc5ad8713100e 0x294417585e50742 0x1c4c40380190b96) (w 0x11ac0b787ce80b7 0x1f2416b87730fa6 0x1405280170e22 0x640e085bd0826)))) (q (q (q (w 0x1ec45db802480db 0xf6c0e640258f56 0x2e14239803b094e 0x2fec334857f03d2) (w 0x1dbc23580250aa6 0x1c6c3558083065e 0x16f43888813002e 0x7043d580190826)) (q (w 0xee4c880d4804b 0x37c1918129176e 0x943c280f5091a 0x5dc03687b50f56) (w 0x6401385bd0e22 0x70420980a5002e 0xc8c02640258f6e 0x1e1424280f5091a))) (q (q (w 0x160402d83a1088e 0x95c52887ab0ce6 0x18ec0bb80e105d6 0x204c38988070e36) (w 0x6401385bd0e22 0x172c0e08413002e 0x9601280a50f6e 0x13d43e9817b0f91)) (q (w 0x104c052801709f2 0x13600c80250382 0x13602682e90241 0xee3c4860d0075) (w 0x1343e98c230f92 0x9c0bb8019014a 0x1edc3d480250382 0x5dc086852a809b))))))) (q (q (q (q (q (q (w 0x1b602681c10826 0x111c38282cb094d 0x1941f981430062 0x90c0cf81730e8a) (w 0x1dcc61187c915ea 0x13d417584f1004e 0x104c00c801709f2 0x542032c1770382)) (q (w 0x2c4429186a109a6 0x5c19582eb00ca 0x1212032c1c10826 0xc439c845b0896) (w 0x43409882750006 0x58c20980170656 0x1234013880b146a 0x5dc3c480f50f92))) (q (q (w 0x5e43b940038382 0x28d418c80030063 0x1e2440580f5091a 0x13d40ac80650f92) (w 0x9c0bb806d002e 0x13c400c81c10826 0x1ea402685cb004a 0x2840e040038f6e)) (q (w 0x1ddc0358780802f 0x13608987d2804b 0x5c0184065869e 0xc05280650b96) (w 0x20c00c40038f52 0x311413a40178ee6 0x5dc00180fb004e 0x1f22013cb5d0382)))) (q (q (q (w 0xc0138031814a 0x1f4a001c1c102ee 0xcbc0b68127033e 0x191c3bd402785d2) (w 0x196001876f0ee2 0x1b600182451741 0x1c60018bb30df2 0xab43c2824d15bd)) (q (w 0x64001817715aa 0x3bc07a8699001a 0x47c53a871b01b6 0x5dc09e80190b7a) (w 0x1c1452283908107 0xed42ce8a24811b 0xe4420f82010406 0x2b3c09c80430276))) (q (q (w 0x53404680670016 0x1f4c2358aa7029e 0x273c00182d905d6 0x1f3a005c177023a) (w 0x1f4c235874513f6 0xcbc484805b1712 0x1aac005878900da 0x6400185bd0e36)) (q (w 0xc4041817701f6 0x2a9c23587d28017 0x16e0bb82d905d6 0x129c1c883ed0c35) (w 0x642dd892b0952 0x1b624681771016 0x24a43a8832312ed 0x1b422384691156))))) (q (q (q (q (w 0x202c07d89cf0006 0x17ac0b5408d82ee 0x11ac01b825b154e 0x3430f805b011a) (w 0x202c246804302b6 0x1c4c35588070016 0x642dd85bd0e36 0xc404180fb023a)) (q (w 0x21e43a8400b82ee 0xc00c87b50f2e 0x7d456f8742806f 0x6400185bd0e36) (w 0x26f40f381910f12 0xe4401b89a30c1a 0x14402c8b3d090e 0x19d407c8acf0246))) (q (q (w 0xb404a807105b2 0x204c3558bb3001a 0x16f438d863b0e22 0x32406780190006) (w 0xc400580b502ee 0x5dc00580cf03da 0x5141f1806c806f 0xe440b184690762)) (q (w 0xe0c0248ac70a9e 0xdc405848d139e 0x33c0068acf01f2 0x5dc018800b0192) (w 0x5e3c480170017 0x1b422388ab0fa5 0x3d400586d5139e 0x201c0bb8031002e)))) (q (q (q (w 0xde00c85bd0e26 0x27400085930365 0x4b45d98ac30f5e 0xba4002800d00e2) (w 0x1c0c0328043016a 0x2c5958123023e 0x5c405837701ea 0x1a64355803102ee)) (q (w 0x1c44440871b0c76 0x6420980030b7a 0x27a4466808a8003 0x226c2f9804715fa) (w 0x56c001811d0272 0x298c2d580f5139e 0x2472002c177091a 0x2bf40b38a1707a2))) (q (q (w 0x2fe2021c15b0be6 0xf4c5a28023010e 0xdcc06c801d0086 0x298c4e785ab000a) (w 0x2c01b800102b6 0x12340bb80f51016 0x63db8031002e 0x3ec08e80670005)) (q (w 0x8fc3e9400582ee 0x266436b87a90056 0x13f4282803113aa 0x2e00080030032) (w 0x11a45a4803d0009 0xfb4013877300f2 0x1f244e7802b0722 0x140c2828789014a)))))) (q (q (q (q (q (w 0x275448f817701f6 0x13c436b84b7015a 0x400180191332 0x10f422140058016) (w 0x123452f8a430b3a 0xbf41c880a50f92 0x266436b891f000a 0x64001800113aa)) (q (w 0x1edc0bb800b01f6 0x1eac308878c8003 0x6f2002c0030fb6 0x1c44440871b0d32) (w 0x154c00c80030b7a 0x5e05280048017 0x8e3f785090ef5 0x5dc132806b002d))) (q (q (w 0x16f438d86990002 0x199a00bc0190006 0x2943f787e100de 0x9e0bb80f50006) (w 0x9412e88dd0939 0xc8c09980a50fb2 0x220431d8667044e 0x5dc03580f50e22)) (q (w 0x1c6c34c80270c1e 0x400c80030b7a 0x5dc013806b0182 0x16f438d86990002) (w 0x1e2200bc0170032 0x5940118667066e 0x1c4c00080a5000a 0xc2de871b0d32)))) (q (q (q (w 0x1600b85df0032 0x1244163839301e1 0xcc406f868108e6 0x201c33382270646) (w 0x1c4440988810e26 0xc615863b0232 0x5dc07a871b0d32 0x1f6c0b28022804b)) (q (w 0x1c4c00080a5004a 0x5c00285df0ade 0x244a002c0190b7a 0x1c6c34c86670016) (w 0x5e00c80030b7a 0x1fcc03580a50fb9 0x1f3400081770016 0x2e345f74023800a))) (q (q (w 0x11fc07182370d9a 0x200415888110906 0x5c3c887eb066e 0x1c444098713100e) (w 0x1a64615800504fa 0x16f438d863b0232 0x1601180190006 0x642de800b0049)) (q (w 0x1ea401180050f9a 0x2e1bf8104800b 0x40bb80af0f91 0x22741c84017814a) (w 0x10cc5a789cf00f2 0x11cc0d780db0aa2 0x2cfc4278811106e 0x104c3c48773066e))))) (q (q (q (q (w 0x1c44409871b0d32 0x5dc05287c9000a 0x16f438980170a12 0x2cac01840178032) (w 0x160bb8017000a 0x1ea200bc2cb0865 0x259c4f14005800a 0x1dc04b40238682)) (q (w 0xdfc133821d0722 0x25740e480f31602 0x18f4033800d168a 0xc44e787030246) (w 0x1407d80010006 0x1407d802302ee 0x161a002c00102ee 0x172c0bc877302ca))) (q (q (w 0x266436b80d70fa6 0xc002800113aa 0x10b40c940238032 0xd3c00285050046) (w 0x1f1c00c80030002 0x2812000c019084e 0x412a400388e6 0x5a406d8128800b)) (q (w 0x662a9832b0e22 0x8e000826b1461 0x9617881811219 0x20ea013c5530a51) (w 0x172c43a8a110282 0x9622c80248057 0x614073821f0745 0x18c11a40318306)))) (q (q (q (w 0x74c1024037801a 0x39c152815d056a 0xf6000805d03ee 0x8ac07381750569) (w 0xf4006803700c6 0x2d6a01ec001025e 0xcac27e85bd0006 0x10e19581f88007)) (q (w 0xad2013c4fb004d 0xdc184805d0512 0x4bc085854b1576 0x11e00081a10482) (w 0x2d343e985bf0f9d 0x2d3428b86048093 0xdc400640518002 0x16600080d114ea))) (q (q (w 0x14403f834f013d 0x2d3424c80490bbe 0x88a024c42f0002 0x1460008241056e) (w 0x16e19581b70afd 0x1f32031c0d10495 0x93c1ad86a100b6 0x8419580a31862)) (q (w 0x16e5a680490ade 0x18e00080630789 0x6045a680910ee6 0x1f4c27287c70eb6) (w 0x18742e1405b80b6 0x9041a7856f0932 0x16c2ef8049169a 0x30c5a640498002)))))))) (q (q (q (q (q (q (w 0x2082024c7a90092 0x6dc12780270b22 0x126217804880b7 0x8c10285650351) (w 0x405587d30c1a 0x2fe41f3809880cb 0x11c3af860d03b6 0x882023c0010092)) (q (w 0x411140678002 0x1b600080ca80d7 0x215a037c00101a5 0x411740718002) (w 0x1e6000824080ef 0x9a203fc00104a1 0x413540838002 0x22e00081a6810f))) (q (q (w 0x6aa046c00104ed 0x414840958002 0x276000829e8133 0xa8204fc0010c09) (w 0x415a40a18002 0x2a60008300814b 0xc4a056c00105fd 0x419340af8002)) (q (w 0x2d600083428167 0xd8205bc0010835 0x41c240b98002 0x30e000838c8183) (w 0xf82062c00107ad 0x419f40c98002 0x33e0008c088197 0x22069c00105a5)))) (q (q (q (w 0x402b40098002 0x13e000804e80af 0x103a06bc0010819 0x421b40d98002) (w 0x2ae00080aa81bf 0xc5a066c0010199 0x406840e18002 0x38e00083f881a3)) (q (w 0x862072c00106e1 0x403440ef8002 0x3c600081a080d3 0x18203dc00100f5) (w 0x41fb40618002 0xd6000803481e7 0x522040c0010101 0x400340fd8002))) (q (q (w 0x37600080dc800f 0x4ba082c0010a69 0x401941118002 0x44e000817c8067) (w 0x8a208cc001077d 0x4115411d8002 0x49e00085368243 0xa02076c00101d9)) (q (w 0x4084412d8002 0x17e000805e8213 0x772097c0010545 0x415341318002) (w 0x1f4c02387ce8003 0x13f402185bc808f 0x1f1c53487d10267 0x4d602387d309ca))))) (q (q (q (q (w 0x1e1c19b8b6b04c5 0x13f44c885bd01aa 0x4d43e187bb178a 0x12403d87c714d2) (w 0x11c0db84e50fa6 0x1d640998766826b 0x1d7c2d280bd137e 0x11c3e98049026a)) (q (w 0x4cc52a87f0826b 0x1f743ea857d0f82 0x1f4c0248047026a 0x12c091404789ca) (w 0x44401b805d01ce 0x42c07884d100f2 0x1e44a38c52806f 0xdc08580490ebe))) (q (q (w 0x12e02487c8806f 0x1f4403d81330f6d 0x285420840e781de 0x19ec1ae86270736) (w 0xa0c01c854717de 0xacc23782850b2a 0x201c40984d5116e 0x1aac34c86750d8a)) (q (w 0x1c44501855f0aba 0xcac049871b0e26 0x109c0dc85bd0b96 0xe60db85bb09fa) (w 0xe4049c9bf0fa1 0xdc02580e700f6 0x26fc6294037808e 0x1f3c02480370ebe)))) (q (q (q (w 0xe603287cc806f 0x1dec05382430911 0xcc0288131063e 0x1ec2ef80f10216) (w 0xb7c17781368067 0x11e1dd8b5b0b4e 0x1dcc06782d9029d 0x1cc22183ab075e)) (q (w 0x140ef83910912 0xdec2a882050b4e 0xcac03c81af09d2 0x247c28580ab096e) (w 0x344c0839080cb 0x25c527899d00ea 0x3fa039c3f31626 0x1cc14c848d0236))) (q (q (w 0x344121824d0e8a 0x13c29e839080eb 0x210406d8551139e 0x13e48f832b124e) (w 0xe4422183ab1489 0x1cc12f80050106 0xa643c481730e8a 0x247c28584b700f2)) (q (w 0x22c1d2400581a2 0x3d424682fd01fe 0x13a039c91f0a16 0x142c25b8075000a) (w 0x2432002c073123e 0x274c3b9845d02da 0x1940398789000a 0xcc2ef85cb0f9a)))))) (q (q (q (q (q (w 0x1edc01b804b0072 0x1621387c700f6 0x1600280930095 0x143b1802118a5) (w 0x17ac0284005806e 0x3c40808115007a 0x291400b403380f2 0x10ca00bc0d10ac2)) (q (w 0xde07a848d154e 0x1d3400bc705002d 0x23401b8793143a 0xde03d87c108d6) (w 0x18041c885c91549 0x2fe403c8473090e 0xf60fd81d08073 0x26fc62880050f9d))) (q (q (w 0x43462640058096 0x1460458066809f 0x163d480050f9d 0x12c2be80190f6d) (w 0x15bc3e98c230b7a 0x14fa00cc7cd000a 0x16ec3e980190066 0x19605187d08067)) (q (w 0xcac42340338066 0xb64068806a80e7 0x204c08b87a70ef6 0x1c4c38886ab100e) (w 0x1403985bd0e36 0x1ec3db85cb01e2 0x3134002856f1846 0x177c09780650066)))) (q (q (q (w 0xce002856f0066 0x15e3ad80570fa1 0x2e6a00cc0190096 0x16c0138231021e) (w 0xcac0db855309f6 0x6401980050f9a 0x16e2be87b68033 0x6602580190fa6)) (q (w 0x2c07f82fd01a5 0x1d625b80f5091a 0x1dcc5da80170e89 0x1d43c486cf145e) (w 0x1c6c3558b8905b2 0x12c024875b0b7a 0x14282824f0656 0x1f4400c87d30066))) (q (q (w 0x1f4402780190042 0x10ea00bc0190042 0x11fc22683fb0256 0x5c02640198ba2) (w 0x14421940178092 0x314403c875b019e 0x9ec16c84730f9a 0x2ef404284350e0e)) (q (w 0xb7c02989b1096a 0x1aac3808b8905e2 0x1c4438c855b08e6 0x169c30d8b5b0e36) (w 0x12e42dd8505163e 0xd3c2ef804b0ade 0x172c01980270656 0x1f32024c005002e))))) (q (q (q (q (w 0x1400b85cb004e 0x843e840058066 0x267a002c049000a 0x12a404283db088e) (w 0x20ec239847f095a 0x5e19585cb106e 0x14fa013c4310ec5 0xce00287b700f6)) (q (w 0x1401980a10f6d 0x15c31f80058096 0x16002817f0096 0x46a019c2d910bd) (w 0x1ea2024c0ff00de 0x42c0184005800a 0x304088800c8097 0x13600280f100f2))) (q (q (w 0x13e002810918a6 0x1343b2810b013e 0x132028c0050212 0x3c43b387f10096) (w 0x18fc05180050232 0x12e032843100a2 0x1fc05a80cd0019 0x139a028c005023a)) (q (w 0x17c02687590146 0x14e00281190212 0x1f4c0c780a90149 0xb6421880610e3e) (w 0x1c025856f0232 0x1860028109009a 0xae44ff801d0519 0x1fd405281570152)))) (q (q (w 0x464078807f00c2 0x289a00ec005023a 0x18619182bb065e 0x22ac39088130d6a) (w 0x1fb43bf845d00fe 0x28c00e804f0862 0xb64004810900a2 0x76002804b0232)) (w 0x4f8c7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118210252169369),(1,64984375035296929651548201),(2,1876150),(3,12281454625),(4,15504023735),(5,1040449725315408025),(8,16711688304),(10,136354475474968),(11,519993996514910769467408132084998198394911),(12,229254281551901),(14,125908510318632),(16,2040039),(17,1153060609002873019),(18,563003284097785885),(19,126454038732902),(20,1040449723704746024),(21,63477127479321764973415283842521309216),(24,8560140531147125874728),(25,57126209557267165282033693),(26,9335137992516717224081),(27,435603471362518232382160988269136218406953),(28,7748506935474121716558566727843902),(29,9335137992516717191198),(30,983018085231256059342441668612),(31,1139543211977056444),(32,13134590744420477059149),(33,113949191143622678946439209),(34,633898145569384717432048689214),(35,309521583959927514208957612078),(36,8523395679379260645521),(37,15368847400),(38,125904350134312),(39,125902202085416),(41,125908510310440),(42,1835033),(43,15100477464),(44,86321931632785),(45,16980385856),(46,84121834545192),(47,106115557154856),(48,74961333740315300336246847),(49,139098758258834),(51,1098981675118133396),(52,999917327058411668),(53,12617810068),(54,10268876947),(55,10268876933),(56,2040053),(57,4612231016111619448887),(59,2072821),(60,2007269),(61,1581209),(62,968358042457415720),(63,1499315),(64,968377284246536327),(67,16980091067),(68,77380144826435018595885209),(70,16980091037),(72,136903627317395),(74,12752183446),(76,1098978925063880852),(77,13577312605488242204717),(78,136901479923860),(79,2040040),(80,16711950529),(81,16711983144),(82,16980091054),(84,12282355862),(86,9445872513900143394990),(87,125906363719837),(88,116010960257179),(89,118207836004499),(91,2097401),(92,14429659283),(93,4612194981816908103740),(94,1013416029232005144),(95,1245281),(96,125906363555973),(97,134152700739732),(98,16979828883),(99,136905372803112),(100,1153060609002799278),(101,125907034955959),(103,9999450136),(104,10537345173),(106,9445746395516645925017),(107,1139534411320164492),(108,12282282134),(110,11611185192),(111,109413689139349),(112,118210453495967),(113,10537312390),(114,10268844165),(116,106389641527147772424486943),(117,11806208975237504278545),(118,1098983874476843155),(119,16712081633),(120,15369281576),(121,134153036308627),(123,84122706960424),(126,11074052136),(127,1040453574142976132),(129,136904835899432),(130,118209782341785),(132,118209782013992),(137,1099006412451815464),(140,125906699345960),(141,7932816108158431928453),(144,103364361756712),(147,10537345160),(148,124829523650764230888316990),(150,139100503253032),(156,999917325045104775),(163,132503030849576),(165,9187577545226217267240),(175,933444572685569779638280314902),(176,37480722248666069948809260),(184,4612194986214417711148),(193,100616522227752),(196,20771134706411903997629874393642631184),(198,1004371444501381182),(204,36876406948852789460729918),(206,118208037330984),(210,1139543211977195725),(214,1035923583015108649),(218,487303127007546920679568114115996318883884),(220,136353804714048),(223,633901773564576424795267850393),(225,1080992019110461481),(227,136905574195425),(234,185592989274413466745636911236824213318702941799252000),(236,689131016531509288),(245,84122707042344),(248,8486502191232848289833),(254,131951596871792),(259,1013416031312355440),(262,563016481123401788),(263,1139543211977138333),(265,139104932995112),(278,13577312604388663361577),(293,90719978160274),(301,9445872500154502996125),(310,16711950460),(311,9445818456959176335564),(313,689131016531525672),(325,7047507507757093814312),(353,4612231016112089563240),(370,13909408048058460839965),(412,427883750270271519),(421,864796144500588702),(424,13245325257006199382081),(459,113945870734198511432958029),(467,140752589668557),(498,118208171548808),(501,8892371093253319286929),(533,136353804124185),(537,1040453574142926980),(587,91819489771652),(606,70428415319082655842246806),(608,13134550210374361489413),(624,8458074323888559693641781550104620),(646,4058752127206559244326),(671,2031768),(707,1835129),(709,37783433354935644885319712),(710,10469777501),(723,563016481257619518),(726,136353804386424),(746,105563317526592),(786,212942311368808125136680042500),(799,1753209),(825,563016480854868028),(826,3547433),(829,217707194990636),(844,3547447),(853,3547457),(864,100615582834820),(870,563016481123401820),(871,4464580475936307404829),(877,3416421),(896,3481969),(897,10268885125),(910,4464580475937247166496),(911,4464580475937112719391),(918,257522660409538627833044402184),(919,36574175475913290428973073),(1019,11806208974138932191261),(1023,210015110283326),(1027,3416445),(1029,1013428126947205273),(1033,3383679),(1042,4464621029777121984574),(1046,111225640025578959729721392),(1051,210015110414398),(1053,1720443783441031223),(1059,563016481458937918),(1071,36573843258876828940754973),(1082,1441187618040913952),(1083,3449209),(1085,125352446664809),(1097,37783101291024319976439840),(1115,1396151622304153638),(1138,14020088513050473668653),(1147,968358042658816132),(1186,34155954888307702462160927),(1194,1153054010859290769),(1199,968374535333134468),(1213,1153054010859249871),(1224,1153060607929049303),(1228,126451958226985),(1240,140752589668433),(1251,85772108734599),(1253,140752588628061),(1256,9298194926832661831741),(1257,138548934615101),(1261,138003139313814),(1263,11806425149670160670752),(1264,8302003220901925413017),(1267,1117018059497611305),(1269,210021687181374),(1277,1139543211977179281),(1278,1711436585461653596),(1294,11806208975237504294929),(1296,179776191578188),(1312,255035295425001063863829135382),(1321,67102983763327300746215558),(1322,16980582625),(1323,16644751446),(1327,1013428127752511641),(1332,16980582641),(1335,14093821435703349223455),(1336,84122571825161),(1347,9335137996365679403184),(1358,562985691240456221),(1360,562985691710226461),(1383,1013428127551135879),(1405,896316943107244164),(1411,999917328065290393),(1413,37783396443433098956496925),(1414,4464580475937112711197),(1426,562985689696952349),(1434,131956697145449),(1449,28715419661567709145317420),(1453,563016480854884414),(1466,118208708272223),(1470,4612194981816908169281),(1474,210014103412795),(1483,11806479219254303899693),(1486,15237519568823500128294),(1487,14020088513049668362285),(1492,1711436585125814331),(1502,111225344855152482161532969),(1504,105015642783903),(1516,2031703),(1532,139103322218702),(1550,126459139006569),(1566,8855473088856117289024),(1567,8855464081656862548032),(1574,1245305),(1576,2031641),(1577,16644243480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1740c1828b03a9 0xb6407880c1009a 0x1fb4003804b0232 0x13c3eb80050012) (w 0x74215404b803a 0x28c027804b0ece 0x16b2025c053003b 0x740dc863f00f6)) (q (w 0x1342ea404f8096 0x40c02f80310f72 0x46400e804b009e 0x2b200ec00501e2) (w 0x3b40828afb13b6 0x1fc03c80c10d82 0x8e3068023000a 0x20b4116809b02c1))) (q (q (w 0x1c044ef8875170a 0x1c4438c86ab1026 0x93c00384b90e36 0x154c00e800509f6) (w 0x12e2c387d08063 0xd3c3e980230a7d 0x2c1c5678038809b 0x2bec191800d014a)) (q (w 0x30400080ed020a 0x141a7807f00f2 0x16f4388881303fa 0x1343f587f309fa) (w 0x7402580050012 0x401340398fa2 0xc4355835b0646 0x2428285bd0e36)))) (q (q (q (w 0x741278005000e 0x2c1a013c0390fa2 0x1403f80c115f6 0x7400489988063) (w 0x6340184039800a 0x1e400080ed0646 0xe4626804d800a 0x1dfa013c027069e)) (q (w 0x9c3e840399542 0x13e08284bc804f 0x14604f85170f9d 0x2f040d680af138d) (w 0x26404a80d90152 0x740048079020e 0x1440134053800a 0x304360804e80a3))) (q (q (w 0x14004807f009f 0x27c02780be80bb 0x14004807f0f92 0x224c3e6404f804e) (w 0x13c52a87d3065e 0x14400e824f004e 0x1e240028009000e 0x9c04f805d00a6)) (q (w 0x1d9a027ca57004f 0x15c3e44051884e 0x13c213842500a7 0x1f1a027c04f0852) (w 0x16ec0294027804e 0x10a4013804f084a 0x10b43dd4027804e 0x54013807b0f86))))) (q (q (q (q (w 0x13f402687c4802b 0x1f043df87c30046 0x9c002800900f6 0x81c3b34023803a) (w 0x9c00a80230eb2 0x11cc4124023800a 0x1f0c61e83230062 0x1ec00080ed0f7e)) (q (w 0x14013800900f2 0xce45ce40318ade 0x1c440d783970a5e 0xae442385cb0586) (w 0x2f427d85530b7a 0x1d8c3aa87670196 0x8c00a80310eb2 0x14004807f0f8e))) (q (q (w 0x6e2004c027003a 0x9c209805100f6 0x2bec4058586802b 0x1f0c3ac80c101da) (w 0x543e3800901c2 0x9c002807f00f2 0x9c3db400598a2 0x2403d875a8013)) (q (w 0x1400480a100aa 0xb4406e8204800b 0x3403680b300d6 0x1fc03040098242) (w 0x3407e806a802b 0x3f44af401d81c6 0x424071809d0186 0x31c04f402380e2)))) (q (q (q (w 0x187405b40278096 0x202013c04b004e 0x143e5403181a2 0x7401880be809b) (w 0x9c3e380c5011a 0xdf400c8a20803b 0x3a453789450e62 0x1041f2878908f6)) (q (w 0x3e409486d10db2 0x60427984b3005a 0x3403781248033 0x1634026832b0032) (w 0x44c048801d0ee6 0x12c03887c7013e 0x245e0834a8033 0x4240968001020a))) (q (q (w 0x1f3c3ad80190f52 0x12c01387c70426 0x10bc02580210f9a 0x29400440198f6e) (w 0x260848001020a 0x2fa00cc0190f91 0x663e4801900f6 0xcac5208a710e59)) (q (w 0x9e07d80c2803b 0x9340c3801d0f52 0x13dc06880590e8a 0x6b200ec0050f96) (w 0x36419187ff16ea 0x3ec00081051026 0x942f287a90e42 0x114c00e877313a6)))))) (q (q (q (q (q (w 0x29a404887d30b96 0x1f343e7842f0eb6 0x6403880210f6e 0x1f2402580110096) (w 0x840e1809e8023 0x15bc0258019003b 0x1432008c0050022 0x443e34019836e)) (q (w 0x2fe2008c7c9084a 0x9c06480df13c2 0x443068077020a 0xb603e8126804b) (w 0x32018c0c500c5 0x4840798391159e 0x18344c88077007e 0x1cf45fc89fa8083))) (q (q (w 0x1fdc38e817312f6 0x1aac306804105b2 0x12e01885bd0e36 0x76201dc03b0021) (w 0x3d405c81230e06 0xcac02587ce809f 0xec3c9404b8022 0x9ba01dc04f0096)) (q (w 0x3132025c60d1322 0xe4201dc7d30076 0x51c5438c1d0112 0x18340208991014a) (w 0x2cd4028c00509e2 0x4401d875b000a 0xcc39e403b8fa6 0x2fe41c88955007e)))) (q (q (q (w 0x264450e87cd0112 0x1e42019c20f0c1a 0x264401981bf01aa 0x16f438d86ab0c1a) (w 0x10cc2c789ea8067 0x3e281800f0982 0xb74122803d0cf5 0xcac42f86cf05da)) (q (w 0xf62de871b0d32 0xf43c9848d0091 0x1df4075874d001e 0x10c01987eb006e) (w 0x1c6c355832b0022 0x1c4440987130db6 0x3e02685030b7a 0x654261858f0089))) (q (q (w 0xf4121836f0982 0xd41f987530d9e 0x1aac1958a1d0e76 0x16f438986db0e36) (w 0xce008860d0a06 0x1d4c1f580eb0e75 0x96c0d287630722 0x1aac19580431322)) (q (w 0x44246860d0e36 0x3c3b280330eaa 0x13401d85030b7a 0x2c32007c7c70fa6) (w 0x1443b7878505b2 0x13c01880250082 0x243d840338022 0x12a004cc4d0066))))) (q (q (q (q (w 0x5b438e82d9007e 0x83c012876f065e 0x69402540338022 0x940198785091a) (w 0x1bc24b40258022 0x3ec01380ed01b2 0xd3c01287b1004f 0x3134026850300ee)) (q (w 0x1f4c3e3800f0012 0x4e405c82728013 0x1dca007c0d1024e 0x1e2454e80cf005a) (w 0x37c0344025809e 0x11cc007876f160e 0x1e241978b0b16b6 0xa460e402d809e))) (q (q (w 0x9401680050f52 0x1892012c63f0012 0x78445b8013005e 0x9140d8815503ca) (w 0x20ec023802b02be 0x1a64355832b0006 0x201c5cf871b0cea 0x204c00485cb0e26)) (q (w 0x13428185bd0e22 0x11cc26881f08007 0xaf41918b5b008e 0x3ec43a8001020a) (w 0x1c6c355807f000e 0x1ea402685030b7a 0x18fc01280090006 0x3bc3e84003989a)))) (q (q (q (w 0x29543f880098022 0x1dfa009c0110fa6 0x13c0ce8795153a 0x49c54e877c804b) (w 0x71c04f87930226 0x44027802500e2 0x1dfc0038b24804b 0x13c0ce87950f66)) (q (w 0x71c0a587b08053 0x44012802900e2 0x743f840138026 0x2600280130012) (w 0xe4009c0d1023d 0x1ecc00380fb002a 0x1d940778766802b 0x4400187c70012))) (q (q (w 0xc03d87b68007 0x14c422d86cc8007 0x10c4001875a8013 0x1f3c00880ef0fa2) (w 0xa00ecbd90007 0x15c00840038852 0xc00e85bb004b 0xc2a980188007)) (q (w 0x14fc01887728033 0x3cc47b401d8fa6 0x1d2c16c80e503d6 0x1f9c43d872f0e3e) (w 0xa6002832f0006 0x48400680f901ed 0x1dc38f82d901e6 0x5b400887c700ae))))))) (q (q (q (q (q (w 0x3427f8056801b 0x5b403b80030052 0x3629f80110f8e 0x21dc00885bd00ad) (w 0x93c1ad89e70d4a 0x140b68003065e 0x1e243e9801d001a 0x19c04380b0801b)) (q (w 0x16ac00d801f01ae 0x1bc08d812314a6 0x2c07f838314be 0x202c4f380190f9a) (w 0x1dc001804f01ea 0x14fc0028011091a 0x1ea400687d30f8e 0x2d6c4e58672801b))) (q (q (w 0xbbc27040198022 0x156c2ac871305be 0x13fc16185bd041a 0x48421989d08037) (w 0xfd2007c2d9001e 0x23c3c787e30016 0x5c5de81890a4e 0xd6c4d884ad074e)) (q (w 0x204c380800f049e 0xb7c17784730d56 0x156c38d87110e32 0x169c2de801916b6) (w 0x15bc24c807310f6 0x4419585df0006 0x186c0088057000a 0xd3c001856f0bbe)))) (q (q (q (w 0x2d4a005c00d0f8e 0x156c2ac82df05de 0xb0c106800916b6 0x1d9c29384ff0d9a) (w 0x1ea4195800b0ec2 0x260028003001a 0xd3c3e38077004d 0x1de2005cc530012)) (q (w 0x156c2ac871309c2 0x16f417882df05de 0x5459a80190b4e 0x3ec00080130646) (w 0x1415580030ade 0x1d9c293801a8003 0x1f4c3e380010ec2 0x15bc004800b0c36))) (q (q (w 0x6002834f0006 0x4400085bb00ad 0x5c2000c7d10862 0x20dc47289fd1752) (w 0x1a843518813100e 0x2600185270b96 0x6d2005c26d0021 0x2df41a881990772)) (q (w 0x149c2e585530966 0xc05d82df0006 0x245cb87cd0656 0x13c401080030656) (w 0x400580710b8a 0x162a004c04d0f52 0x149c2e585df13a6 0x41c3c4400d8006))))) (q (q (q (w 0x34191832f012a 0x1c0058023009a 0x84004809f0386 0x14001856f0002) (w 0x16c00840018f8e 0x1aa003c0010fa6 0x1d6406880b90496 0xb9416c84310ee2)) (q (w 0x30fc29385bd041a 0xc000856f0f7a 0x3132001c005000e 0x1eda001c00300f6) (w 0x2843e840018002 0x1f1c00880030002 0xe01284270003 0x184290001))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2691951 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u121 Z2106 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z309,(R u57 Z1245 57),(R u63 Z2401 63),Z3525⟩,⟨Z554,Z1532,Z2660,Z3829⟩,⟨Z793,Z1809,Z2894,Z3959⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),(R (R Z2221 u108 108) u123 123),Z3317⟩,⟨(R u1 Z411 1),(R Z1336 u92 92),(R u44 Z2448 44),Z3614⟩,⟨(R (R Z615 u92 92) u108 108),Z1551,(R Z2696 u100 100),Z3873⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z2939 121),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u101 Z2320 101),Z3410⟩,⟨(R u42 Z475 42),(R Z1393 u123 123),(R Z2565 u58 58),Z3670⟩,⟨Z694,Z1585,Z2793,Z3900⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R (R Z3100 u92 92) u123 123),Z4075⟩⟩,⟨⟨Z179,Z1219,Z2358,Z3473⟩,⟨Z520,Z1506,Z2627,Z3783⟩,⟨(R Z771 u80 80),(R (R Z1653 u80 80) u92 92),(R Z2829 u53 53),Z3932⟩,⟨(R Z1011 u28 28),Z2026,(R (R Z3179 u58 58) u64 64),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R u44 (R u42 Z2128 42) 44),Z3302⟩,⟨(R Z347 u69 69),(R u121 Z1268 121),Z2412,Z3566⟩,⟨Z558,Z1538,(R Z2672 u36 36),Z3835⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,(R (R Z3969 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),(R u44 (R u42 Z2227 42) 44),Z3322⟩,⟨(R u65 Z440 65),(R Z1340 u92 92),(R (R Z2484 u80 80) u108 108),Z3618⟩,⟨Z621,Z1559,Z2765,Z3877⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),(R u121 Z2943 121),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z127 65),Z1193,(R u42 Z2330 42),Z3428⟩,⟨Z486,Z1470,Z2590,Z3713⟩,⟨(R Z718 u80 80),(R Z1601 u127 127),Z2797,Z3909⟩,⟨Z970,(R u101 Z1987 101),Z3105,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z1223,Z2370,Z3500⟩,⟨Z534,Z1512,(R Z2642 u123 123),Z3789⟩,⟨Z778,(R (R Z1657 u80 80) u92 92),Z2851,Z3938⟩,⟨Z1025,Z2046,(R Z3183 u58 58),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R (R u42 Z2142 42) u58 58),Z3306⟩,⟨Z385,(R Z1282 u81 81),Z2421,Z3572⟩,⟨(R u44 Z572 44),Z1542,Z2678,Z3858⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),Z3974⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R u44 (R u42 Z2239 42) 44),Z3327⟩,⟨(R u65 Z450 65),(R (R Z1365 u28 28) u59 59),Z2488,Z3642⟩,⟨Z645,(R u63 Z1566 63),Z2770,Z3882⟩,⟨Z941,(R u101 Z1939 101),(R u121 Z2974 121),Z4061⟩⟩,⟨⟨Z141,Z1201,(R u42 Z2340 42),Z3445⟩,⟨Z497,(R u85 Z1487 85),Z2594,Z3758⟩,⟨Z724,Z1608,Z2806,Z3916⟩,⟨Z982,(R u101 Z1997 101),(R u63 (R u57 Z3117 57) 63),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z285,Z1227,(R Z2380 u106 106),Z3510⟩,⟨Z543,Z1516,Z2647,Z3810⟩,⟨Z783,(R (R Z1735 u33 33) u36 36),Z2863,Z3946⟩,⟨Z1038,Z2053,Z3205,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1106 85),Z2214,Z3310⟩,⟨(R Z404 u80 80),(R (R Z1312 u28 28) u58 58),Z2435,Z3579⟩,⟨Z593,Z1546,Z2686,Z3862⟩,⟨Z903,(R u37 Z1908 37),(R u121 Z2931 121),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R u37 Z2296 37),Z3337⟩,⟨(R u42 Z469 42),(R (R Z1389 u92 92) u123 123),Z2541,Z3661⟩,⟨(R Z669 u69 69),(R u63 Z1573 63),(R Z2778 u53 53),Z3886⟩,⟨Z946,(R u37 Z1959 37),(R u121 Z2981 121),Z4069⟩⟩,⟨⟨Z172,Z1215,Z2345,Z3456⟩,⟨(R Z510 u106 106),Z1500,(R Z2615 u59 59),Z3775⟩,⟨Z748,(R (R Z1629 u28 28) u64 64),(R u63 Z2814 63),Z3925⟩,⟨Z989,Z2009,(R u121 Z3138 121),Z4133⟩⟩,⟨⟨Z291,Z1232,Z2391,Z3519⟩,⟨Z547,Z1520,Z2652,Z3823⟩,⟨Z788,Z1782,Z2882,Z3953⟩,⟨(R u21 Z1044 21),(R u57 (R u42 Z2067 42) 57),Z3209,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1066 85),(R u44 (R u42 Z2118 42) 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z331,(R u57 Z1248 57),(R u63 Z2402 63),Z3545⟩,⟨Z555,Z1533,Z2662,Z3830⟩,⟨Z794,Z1811,Z2906,Z3963⟩⟩,⟨⟨(R u65 Z66 65),Z1129,(R Z2222 u123 123),Z3318⟩,⟨Z429,(R Z1337 u92 92),(R Z2459 u64 64),Z3615⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1553,(R Z2698 u100 100),Z3874⟩,⟨Z926,(R u37 Z1915 37),(R u121 Z2940 121),Z4042⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u101 Z2322 101),Z3424⟩,⟨Z476,(R u21 Z1449 21),(R Z2567 u58 58),Z3689⟩,⟨Z697,Z1587,Z2794,Z3902⟩,⟨Z967,(R u37 Z1972 37),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4076⟩⟩,⟨⟨Z181,Z1220,Z2359,Z3488⟩,⟨Z524,Z1507,Z2630,Z3784⟩,⟨(R Z772 u80 80),(R Z1654 u92 92),Z2838,Z3933⟩,⟨(R Z1013 u28 28),Z2031,(R (R Z3180 u58 58) u64 64),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),(R u44 (R u42 Z2130 42) 44),Z3303⟩,⟨(R Z349 u69 69),(R u121 Z1271 121),Z2413,Z3568⟩,⟨Z560,Z1539,Z2674,Z3837⟩,⟨Z883,(R u101 Z1889 101),Z2910,Z3971⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),(R u44 Z2233 44),Z3323⟩,⟨(R u65 Z441 65),Z1341,(R Z2485 u80 80),Z3619⟩,⟨Z622,(R u63 Z1560 63),Z2766,Z3879⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),(R u121 Z2944 121),Z4056⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R u42 Z2335 42),Z3433⟩,⟨Z488,(R u85 Z1475 85),Z2591,Z3735⟩,⟨(R Z719 u80 80),(R Z1603 u127 127),(R Z2802 u117 117),Z3910⟩,⟨Z971,(R u101 Z1988 101),(R u63 (R u57 Z3106 57) 63),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z261,Z1224,Z2371,Z3501⟩,⟨Z539,Z1513,(R Z2644 u123 123),Z3792⟩,⟨Z779,(R (R Z1658 u80 80) u92 92),(R (R Z2856 u117 117) u127 127),Z3940⟩,⟨Z1031,Z2047,Z3199,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1103 85),Z2170,Z3307⟩,⟨(R Z400 u80 80),Z1288,Z2426,Z3574⟩,⟨(R u44 Z574 44),Z1543,Z2680,Z3859⟩,⟨Z898,Z1905,(R u57 Z2927 57),Z3977⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),(R u37 Z2278 37),Z3328⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z3644⟩,⟨Z647,(R u63 Z1569 63),Z2771,Z3883⟩,⟨Z943,(R u101 Z1940 101),(R u121 Z2976 121),Z4062⟩⟩,⟨⟨Z155,Z1202,(R u42 Z2341 42),Z3446⟩,⟨Z499,(R u85 Z1488 85),Z2601,Z3762⟩,⟨Z728,Z1614,(R u63 Z2811 63),Z3918⟩,⟨(R Z983 u81 81),(R u101 Z1998 101),(R u63 (R u57 Z3118 57) 63),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z287,Z1229,Z2382,Z3512⟩,⟨Z544,Z1517,Z2648,Z3816⟩,⟨Z785,Z1757,Z2866,(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z1039 u92 92),Z2057,Z3206,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1107 85),(R (R Z2217 u108 108) u123 123),(R Z3312 u127 127)⟩,⟨(R Z405 u80 80),(R (R Z1314 u28 28) u58 58),(R u44 Z2436 44),Z3589⟩,⟨(R (R Z612 u80 80) u92 92),Z1547,Z2688,Z3864⟩,⟨(R Z906 u17 17),(R u37 Z1910 37),(R u121 Z2932 121),Z4026⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),Z2299,Z3339⟩,⟨Z471,(R (R Z1390 u92 92) u123 123),Z2545,Z3663⟩,⟨(R Z670 u69 69),Z1580,Z2790,Z3895⟩,⟨Z954,(R u37 Z1960 37),Z3052,Z4070⟩⟩,⟨⟨Z173,Z1216,(R u42 Z2346 42),Z3458⟩,⟨Z512,Z1501,(R Z2616 u59 59),Z3776⟩,⟨Z749,(R (R Z1631 u28 28) u64 64),(R u63 Z2815 63),(R (R Z3928 u36 36) u100 100)⟩,⟨Z990,Z2011,(R u121 Z3150 121),Z4134⟩⟩,⟨⟨(R Z296 u69 69),Z1235,(R u63 Z2392 63),Z3521⟩,⟨Z548,Z1527,Z2654,Z3825⟩,⟨Z789,Z1785,(R Z2884 u64 64),Z3954⟩,⟨(R u21 Z1046 21),(R u57 (R u42 Z2070 42) 57),Z3210,(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 (R u42 Z2121 42) 44),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z334,(R u57 Z1251 57),Z2404,Z3563⟩,⟨Z556,Z1536,Z2665,Z3832⟩,⟨Z796,(R (R Z1813 u97 97) u100 100),Z2907,Z3965⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R u44 (R u42 Z2224 42) 44),Z3319⟩,⟨(R u65 Z434 65),(R Z1338 u92 92),(R Z2482 u108 108),Z3616⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u63 Z1557 63),Z2753,Z3875⟩,⟨Z927,(R u101 Z1932 101),(R u121 Z2941 121),Z4046⟩⟩,⟨⟨(R u65 Z125 65),Z1187,Z2325,Z3425⟩,⟨(R u42 Z478 42),(R u21 Z1452 21),Z2588,Z3708⟩,⟨Z703,Z1591,Z2795,(R (R Z3906 u36 36) u100 100)⟩,⟨Z968,(R u101 Z1985 101),(R (R (R Z3102 u92 92) u108 108) u123 123),Z4077⟩⟩,⟨⟨Z184,Z1221,Z2365,Z3493⟩,⟨Z529,Z1510,Z2639,Z3786⟩,⟨(R Z773 u80 80),(R (R Z1655 u80 80) u92 92),Z2839,Z3936⟩,⟨(R Z1014 u28 28),(R Z2033 u36 36),(R (R Z3181 u58 58) u64 64),Z4144⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1080 21),(R u44 (R u42 Z2132 42) 44),Z3304⟩,⟨(R Z352 u69 69),(R u121 Z1274 121),Z2415,Z3569⟩,⟨Z565,Z1540,Z2675,Z3841⟩,⟨Z894,(R u101 Z1891 101),Z2911,Z3972⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R u44 (R u42 Z2235 42) 44),Z3325⟩,⟨(R u65 Z447 65),(R (R Z1363 u28 28) u59 59),(R (R Z2486 u80 80) u108 108),Z3620⟩,⟨(R Z643 u5 5),(R u63 Z1562 63),Z2767,Z3880⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123),Z4057⟩⟩,⟨⟨(R u65 Z129 65),Z1199,(R u42 Z2336 42),Z3434⟩,⟨Z491,(R u85 Z1481 85),Z2592,Z3752⟩,⟨(R Z720 u80 80),(R Z1605 u127 127),(R Z2803 u117 117),Z3914⟩,⟨Z972,(R u101 Z1995 101),(R u57 Z3111 57),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z262,Z1225,Z2375,Z3508⟩,⟨Z541,Z1514,(R Z2645 u123 123),Z3797⟩,⟨Z780,(R u42 Z1729 42),(R (R Z2858 u117 117) u127 127),Z3943⟩,⟨(R Z1036 u92 92),Z2051,Z3200,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1104 85),(R u44 Z2175 44),Z3308⟩,⟨(R Z401 u80 80),(R (R Z1310 u28 28) u58 58),(R Z2432 u127 127),Z3575⟩,⟨(R u44 Z583 44),Z1544,Z2682,Z3860⟩,⟨Z899,(R u37 Z1906 37),(R u57 Z2928 57),Z3978⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1159 85),(R u37 Z2287 37),Z3331⟩,⟨Z459,(R Z1367 u59 59),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3645⟩,⟨Z648,(R u63 Z1571 63),(R Z2776 u53 53),Z3884⟩,⟨Z944,(R u101 Z1941 101),(R u121 Z2977 121),Z4063⟩⟩,⟨⟨Z158,Z1206,(R u42 Z2342 42),Z3449⟩,⟨Z502,(R u85 Z1490 85),Z2606,Z3763⟩,⟨Z731,(R Z1627 u28 28),Z2812,Z3919⟩,⟨(R Z985 u81 81),(R u101 Z1999 101),(R u57 Z3124 57),Z4129⟩⟩,⟨⟨Z288,Z1230,(R u63 Z2385 63),Z3515⟩,⟨Z545,Z1518,Z2649,Z3817⟩,⟨Z786,(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z2880 u64 64),Z3951⟩,⟨(R Z1040 u92 92),(R Z2060 u100 100),Z3207,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R (R Z2219 u108 108) u123 123),(R Z3314 u127 127)⟩,⟨Z406,Z1319,Z2437,Z3596⟩,⟨(R (R Z613 u80 80) u108 108),Z1548,Z2691,Z3866⟩,⟨Z920,(R u37 Z1911 37),(R u121 Z2933 121),Z4030⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),(R u101 Z2304 101),Z3341⟩,⟨(R u42 Z472 42),(R (R Z1391 u92 92) u123 123),(R Z2562 u58 58),Z3665⟩,⟨Z671,Z1582,Z2791,Z3896⟩,⟨Z956,(R u37 Z1961 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4071⟩⟩,⟨⟨Z175,Z1217,(R u42 Z2348 42),Z3460⟩,⟨Z515,Z1503,(R Z2618 u59 59),Z3778⟩,⟨Z761,(R (R Z1632 u28 28) u64 64),(R u63 Z2823 63),Z3930⟩,⟨Z992,Z2019,(R (R Z3155 u117 117) u127 127),Z4137⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1239 57),(R u63 Z2394 63),Z3522⟩,⟨Z550,Z1529,Z2656,Z3826⟩,⟨Z791,(R (R Z1787 u33 33) u36 36),(R Z2885 u64 64),Z3957⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 (R u42 Z2074 42) 57),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,(R u42 Z2124 42),Z3301⟩,⟨Z335,(R u121 Z1265 121),Z2409,Z3564⟩,⟨Z557,Z1537,(R Z2668 u36 36),Z3833⟩,⟨Z797,(R (R Z1814 u97 97) u100 100),Z2908,Z3966⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R u44 (R u42 Z2226 42) 44),Z3321⟩,⟨(R u65 Z437 65),Z1339,(R (R Z2483 u80 80) u108 108),Z3617⟩,⟨Z619,Z1558,Z2764,Z3876⟩,⟨Z929,(R u101 Z1933 101),(R u121 Z2942 121),Z4047⟩⟩,⟨⟨(R u65 Z126 65),Z1191,Z2329,Z3427⟩,⟨(R u42 Z479 42),(R u21 Z1467 21),Z2589,Z3710⟩,⟨Z715,Z1596,Z2796,Z3908⟩,⟨Z969,(R u101 Z1986 101),(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z1222,Z2369,Z3495⟩,⟨Z532,Z1511,(R Z2641 u123 123),Z3787⟩,⟨(R Z775 u80 80),(R Z1656 u80 80),Z2842,Z3937⟩,⟨(R Z1015 u28 28),Z2045,(R Z3182 u64 64),Z4145⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u42 Z2135 42),Z3305⟩,⟨Z353,(R u121 Z1277 121),Z2417,Z3570⟩,⟨Z570,Z1541,Z2677,Z3854⟩,⟨Z896,(R u101 Z1895 101),(R u57 Z2923 57),Z3973⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1145 21),(R u44 (R u42 Z2236 42) 44),Z3326⟩,⟨(R u65 Z449 65),(R (R Z1364 u28 28) u59 59),(R (R Z2487 u80 80) u108 108),Z3632⟩,⟨(R Z644 u5 5),(R u63 Z1563 63),Z2768,Z3881⟩,⟨Z936,(R u101 Z1938 101),(R u121 Z2973 121),Z4058⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2339,Z3437⟩,⟨Z496,(R u85 Z1482 85),Z2593,Z3756⟩,⟨(R Z723 u80 80),Z1606,(R Z2804 u117 117),Z3915⟩,⟨Z980,(R u101 Z1996 101),(R u57 Z3112 57),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z284,Z1226,(R Z2377 u106 106),Z3509⟩,⟨Z542,Z1515,(R Z2646 u123 123),Z3799⟩,⟨Z781,(R u42 Z1732 42),Z2859,Z3945⟩,⟨(R Z1037 u92 92),Z2052,Z3204,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1105 85),(R u44 Z2179 44),Z3309⟩,⟨(R Z403 u80 80),(R (R Z1311 u28 28) u58 58),(R Z2434 u127 127),Z3577⟩,⟨(R Z586 u28 28),Z1545,Z2684,Z3861⟩,⟨Z901,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3979⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),(R u37 Z2291 37),Z3333⟩,⟨Z465,Z1384,(R u121 Z2516 121),Z3649⟩,⟨Z656,(R u63 Z1572 63),(R Z2777 u53 53),Z3885⟩,⟨Z945,Z1958,(R u121 Z2979 121),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R Z163 u36 36),Z1213,Z2343,Z3454⟩,⟨(R Z507 u106 106),(R u85 Z1493 85),Z2613,Z3774⟩,⟨Z747,(R (R Z1628 u28 28) u64 64),Z2813,Z3922⟩,⟨(R Z988 u81 81),(R u101 Z2000 101),(R u121 Z3137 121),Z4130⟩⟩,⟨⟨Z289,Z1231,(R u63 Z2390 63),Z3517⟩,⟨Z546,Z1519,Z2651,Z3820⟩,⟨Z787,Z1765,(R Z2881 u64 64),Z3952⟩,⟨(R Z1041 u92 92),Z2064,Z3208,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1109 85),(R (R Z2220 u108 108) u123 123),(R Z3315 u127 127)⟩,⟨(R u1 Z408 1),(R Z1335 u92 92),(R u44 Z2446 44),Z3613⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1550,(R Z2694 u100 100),Z3868⟩,⟨Z923,(R u37 Z1912 37),(R u121 Z2934 121),Z4031⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u101 Z2317 101),Z3352⟩,⟨Z473,(R (R Z1392 u92 92) u123 123),(R Z2563 u58 58),Z3668⟩,⟨Z678,Z1584,Z2792,Z3897⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),(R (R Z3099 u108 108) u123 123),Z4072⟩⟩,⟨⟨Z178,Z1218,Z2349,Z3463⟩,⟨Z518,Z1504,(R Z2619 u59 59),Z3780⟩,⟨Z765,Z1634,(R u63 Z2824 63),Z3931⟩,⟨Z996,Z2025,Z3158,Z4138⟩⟩,⟨⟨Z308,(R u57 Z1242 57),(R u63 Z2398 63),Z3524⟩,⟨Z551,Z1530,Z2658,Z3827⟩,⟨Z792,Z1808,Z2887,Z3958⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
