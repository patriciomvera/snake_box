import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2715444 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12483674284) (lf 990910679573217428) (lf 141304358953199)) (node (lf 918828892453707908) (lf 846777897163571364) (lf 68725718556701) (lf 3309867)) (node (lf 3691192343) (lf 103915996946589) (lf 1876069) (lf 3408249)) (node (lf 1288081174635429902) (lf 1477224662940811272) (lf 2056403) (lf 136351522422836))) (node (node (lf 13221601413) (lf 3288719399) (lf 119311441649815) (lf 141304224751841)) (node (lf 14161191059) (lf 100617327796375) (lf 139103053652125) (lf 3375425)) (node (lf 118209782161559) (lf 1040447) (lf 127008828350631) (lf 3506559)) (node (lf 125905692598437) (lf 13758931085) (lf 2039929) (lf 1736788))) (node (node (lf 11208351879) (lf 3288703017) (lf 136904298930389) (lf 3514795)) (node (lf 29138736029701) (lf 136901614182553) (lf 69825364418639) (lf 3391829)) (node (lf 119307280490633) (lf 21475328048) (lf 991273) (lf 1245208)) (node (lf 10847144907794660253702) (lf 16040714383) (lf 16980598971) (lf 139653010145376))) (node (node (lf 79790579942186610048679940) (lf 12148170899) (lf 16846119067) (lf 3522845)) (node (lf 99516339658901) (lf 4094124061) (lf 193520556802128) (lf 3440993)) (node (lf 10478164998020038606868) (lf 5839052807) (lf 1648378493358686254) (lf 98967321215016)) (node (lf 10920688686960707141640) (lf 14295916691) (lf 141304224653501) (lf 10920688686960707141640)))) (node (node (node (lf 9798992004) (lf 7315267629) (lf 1761367) (lf 140204578824415)) (node (lf 97317584773257) (lf 846777897163456660) (lf 139103053766869) (lf 3375413)) (node (lf 47832447000599) (lf 851282596235411612) (lf 130307497435301) (lf 3539321)) (node (lf 123705863938193) (lf 1794253) (lf 1728691) (lf 117659958689846))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 9076798002144061571270) (lf 3162371)) (node (lf 12013756563) (lf 9076626847213796245654) (lf 1826911) (lf 3522881)) (node (lf 963853893275631750) (lf 8523341871) (lf 1071983720075411622) (lf 1179664)) (node (lf 125906229502117) (lf 5436465223) (lf 140754200477880) (lf 123159664394326))) (node (node (lf 13356032135) (lf 97318524493969) (lf 1117015867454570708) (lf 3244301)) (node (lf 46732801187861) (lf 1116994424494424216) (lf 140202833862875) (lf 3539285)) (node (lf 7969822186296669536392) (lf 5704818693) (lf 1639370194458083372) (lf 92369446043676)) (node (lf 100616656707719) (lf 53331750395921) (lf 1144052860663316666) (lf 139653278580836))) (node (node (lf 84122371432581) (lf 837769598330101906) (lf 68725987057755) (lf 3522847)) (node (lf 117110136316053) (lf 4094074909) (lf 141302345490593) (lf 3228003)) (node (lf 103914654638229) (lf 127008023109831) (lf 131407076245678) (lf 126455112319016)) (node (lf 97318121808009) (lf 1744981) (lf 1153060609606910140) (lf 97318121808009)))) (node (node (node (lf 4630683653) (lf 12685025453) (lf 1540282755446259734) (lf 9445881521099734106302)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 139103322218709) (lf 3522869)) (node (lf 3691175943) (lf 4228341815) (lf 1062975421309026468) (lf 3391869)) (node (lf 29140078370853) (lf 7315529805) (lf 16712130775) (lf 1490998))) (node (node (lf 2617319431) (lf 11879702671) (lf 9076798002144061472918) (lf 3252619)) (node (lf 15944596496403) (lf 101717107974297) (lf 53332690001999) (lf 3424585)) (node (lf 153933305790484) (lf 139650796044470) (lf 8121016421) (lf 92369177608216)) (node (lf 1026915284316102788) (lf 7449862223) (lf 2056315) (lf 136353804124246))) (node (node (lf 22541666164743) (lf 1466419) (lf 1117015867454554264) (lf 3375385)) (node (lf 83418980840616371454885892) (lf 16845873339) (lf 140202699612375) (lf 3490135)) (node (lf 1946378259) (lf 125907840311429) (lf 130307497500845) (lf 117658213859356)) (node (lf 127005338427527) (lf 1728595) (lf 1711436586065559612) (lf 139653412798566))) (node (node (lf 756688309476966532) (lf 1387137825643986964) (lf 68725718605853) (lf 3309861)) (node (lf 117110136283269) (lf 8389107741) (lf 123709622460577) (lf 3309933)) (node (lf 8117288054694580748428) (lf 126457663250566) (lf 1007667) (lf 139649252048936)) (node (lf 828759099802173576) (lf 12544200348022960848916) (lf 2089087) (lf 828759099802173576)))) (node (node (node (lf 11074084997) (lf 15906218149) (lf 119311441748119) (lf 9408965512754617893054)) (node (lf 1812127763) (lf 101717107957927) (lf 139103322218653) (lf 3506487)) (node (lf 100615582834835) (lf 516151) (lf 6912794663) (lf 3539325)) (node (lf 55528894275589) (lf 14832771277) (lf 17114783927) (lf 117661971955796))) (node (node (lf 4765048839) (lf 16040452263) (lf 119311441764505) (lf 3350935)) (node (lf 46732801122323) (lf 136901614297241) (lf 6510338127) (lf 3260747)) (node (lf 101715094462613) (lf 175926021685296) (lf 8121016361) (lf 117657945423896)) (node (lf 30239321546759) (lf 14966972615) (lf 8523833435) (lf 126458870415456))) (node (node (lf 2751537157) (lf 3959873587) (lf 14832853203) (lf 3522841)) (node (lf 99516339626131) (lf 16845856923) (lf 1843297) (lf 3342685)) (node (lf 119859250946194) (lf 125358017388676) (lf 1957999) (lf 1277980)) (node (lf 1035927981531652230) (lf 6107619411) (lf 141304224768189) (lf 138555109113976))) (node (node (lf 95118293082253) (lf 99517816152213) (lf 68725987057741) (lf 3162411)) (node (lf 1677910035) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3482023)) (node (lf 8117414157133615890572) (lf 5436399625) (lf 2023651) (lf 123157382692916)) (node (lf 163831125229612) (lf 117112149942421) (lf 1720444884026638398) (lf 163831125229612))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 972894631594852500) (lf 141304358887647)) (node (lf 113809185431687) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 5838675991) (lf 139100905971885) (lf 59930162520101) (lf 3424633)) (node (lf 1288081174635397134) (lf 647245) (lf 2056371) (lf 138550545711156))) (node (node (lf 11074183301) (lf 4228259887) (lf 122609976631495) (lf 141304291885280)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 9298167940976811344076) (lf 3408193)) (node (lf 118209782145171) (lf 69823216705591) (lf 131407143297191) (lf 3539327)) (node (lf 99517145063557) (lf 15906611405) (lf 3080313) (lf 136353669906516))) (node (node (lf 13355835527) (lf 3288702993) (lf 123709622493337) (lf 3547567)) (node (lf 46730922074117) (lf 833265998702641304) (lf 8523604055) (lf 3424597)) (node (lf 119307817394313) (lf 1613893) (lf 1941613) (lf 136349643374616)) (node (lf 100617059377319) (lf 6510223439) (lf 17114816731) (lf 126459138850916))) (node (node (lf 84122371432583) (lf 12550856883) (lf 9224371956933029675162) (lf 3359007)) (node (lf 117108525703317) (lf 8389107771) (lf 123710025212121) (lf 3490145)) (node (lf 10478164998020038557708) (lf 56630687948871) (lf 140203773452495) (lf 100066832859176)) (node (lf 101716168335525) (lf 14698602707) (lf 141304224522429) (lf 101716168335525)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 1540282755446358086) (lf 140204578824383)) (node (lf 7674566190327676371080) (lf 1499191) (lf 121510733455517) (lf 3391797)) (node (lf 3691175955) (lf 1135011022429913260) (lf 129757741859012) (lf 3187075)) (node (lf 123705863905425) (lf 1794255) (lf 1126035161941164210) (lf 123157516910646))) (node (node (lf 1105927) (lf 7449468943) (lf 8191327264458147414166) (lf 3187075)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 53332690034775) (lf 3547567)) (node (lf 963870385950048390) (lf 140200551866551) (lf 1108012517094375590) (lf 136349106503696)) (node (lf 125905692565637) (lf 6376005711) (lf 1153058410315055288) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 1008925627905638552) (lf 3293453)) (node (lf 46732801122309) (lf 1531963) (lf 123710025162959) (lf 3359063)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 1639378441399271468) (lf 98966515908636)) (node (lf 127005875314855) (lf 6510223377) (lf 2072701) (lf 1884262))) (node (node (lf 92918464454789) (lf 1482805) (lf 53332555816989) (lf 3178789)) (node (lf 99516339626117) (lf 8389107765) (lf 141302345474265) (lf 3457381)) (node (lf 121506840682637) (lf 127007486173319) (lf 139654017433774) (lf 1376296)) (node (lf 828759099802173604) (lf 1531274456545771588) (lf 1153060609606779068) (lf 828759099802173604)))) (node (node (node (lf 78582687194285503361908741) (lf 15906250925) (lf 12617996332616565440534) (lf 9445881521099733975230)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 123709890928797) (lf 3359031)) (node (lf 5838659591) (lf 516155) (lf 129757741613220) (lf 3416479)) (node (lf 29139809902597) (lf 7315497029) (lf 16712130743) (lf 136351656640566))) (node (node (lf 4764803079) (lf 16040468655) (lf 9076798001593970114710) (lf 3260675)) (node (lf 29138736029715) (lf 136901614297269) (lf 69825498701911) (lf 3162443)) (node (lf 1261021641035644936) (lf 139650796044462) (lf 843877) (lf 98966247473176)) (node (lf 1026919682631049348) (lf 14027448519) (lf 8523849851) (lf 138552827412566))) (node (node (lf 1677795335) (lf 3691421747) (lf 6376104027) (lf 3408153)) (node (lf 86321931657363) (lf 12819325083) (lf 140202699579599) (lf 3539287)) (node (lf 10404369013426366930962) (lf 125908377182341) (lf 139104127393965) (lf 123155772080156)) (node (lf 127005875298439) (lf 5839167571) (lf 1711436585126035516) (lf 2031736))) (node (node (lf 9887797121270329483268) (lf 1387141674136010772) (lf 53332555767885) (lf 3211559)) (node (lf 6641530511650192507012) (lf 33538661785629) (lf 141302345441441) (lf 3342701)) (node (lf 8117414157133615939732) (lf 581701) (lf 679987) (lf 100067638165556)) (node (lf 828759099802157192) (lf 1531274456545656852) (lf 1720444884832075870) (lf 828759099802157192)))) (node (node (node (lf 13221568645) (lf 15906349229) (lf 122610110881991) (lf 141304359002361)) (node (lf 10134659219) (lf 101717107957911) (lf 139103053717709) (lf 3522871)) (node (lf 118207768879251) (lf 8523341879) (lf 61029808136231) (lf 3359103)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 16577781975) (lf 123159530176596))) (node (node (lf 10134560903) (lf 16040583343) (lf 136904298930391) (lf 3375365)) (node (lf 15944596496389) (lf 101716973658265) (lf 8523620447) (lf 3293515)) (node (lf 119307817394327) (lf 21475344444) (lf 843817) (lf 123155503644696)) (node (lf 56628540153895) (lf 16040714439) (lf 8523833403) (lf 1835104))) (node (node (lf 1677860873) (lf 3691405331) (lf 16846135515) (lf 3277083)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3318163)) (node (lf 1286173) (lf 1630279) (lf 69826438291535) (lf 136349911810076)) (node (lf 1384489) (lf 5839151123) (lf 139105067180253) (lf 139654620758136))) (node (node (lf 112710479126669) (lf 103916265447589) (lf 53332555702301) (lf 3195179)) (node (lf 30238247673875) (lf 103916399665309) (lf 9445746396616225063072) (lf 3391859)) (node (lf 6375563287) (lf 663621) (lf 2023635) (lf 125356405981236)) (node (lf 1433773) (lf 121510599237781) (lf 141304358985967) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 3288703013) (lf 990909030104334484) (lf 141304358887615)) (node (lf 113261375774854) (lf 828761849185206420) (lf 123709890978005) (lf 3178801)) (node (lf 30238247673863) (lf 139100905971869) (lf 59930162274341) (lf 3449251)) (node (lf 88521223381137) (lf 181425459019852) (lf 1859795) (lf 139650057355316))) (node (node (lf 13221666949) (lf 3288719375) (lf 118211661586583) (lf 141304291852512)) (node (lf 12013723795) (lf 9076653869361651925158) (lf 8265136760400524181660) (lf 3440961)) (node (lf 118209782145159) (lf 69823216672815) (lf 1108016365720846534) (lf 83572547584016)) (node (lf 125906229469349) (lf 15906480269) (lf 141303956054201) (lf 138552693194836))) (node (node (lf 11208417415) (lf 3288670225) (lf 136903762026649) (lf 3383707)) (node (lf 46732801155093) (lf 1116994424628740264) (lf 8523604047) (lf 3473749)) (node (lf 6789122479188201341064) (lf 5704884293) (lf 68726792429645) (lf 138548666662936)) (node (lf 96218610196615) (lf 53331750412305) (lf 17114816699) (lf 1867876))) (node (node (lf 92918464454791) (lf 12282388627) (lf 1810525) (lf 3440927)) (node (lf 99516071190661) (lf 68723570860085) (lf 123710025179345) (lf 3514795)) (node (lf 88521223397525) (lf 56630687883271) (lf 140203773452463) (lf 116559507521576)) (node (lf 101716705222823) (lf 14430134419) (lf 139104127525053) (lf 101716705222823)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 1540282755446358038) (lf 140203773386943)) (node (lf 7674638247921714299016) (lf 34638307680295) (lf 139103053766813) (lf 3424565)) (node (lf 5838659603) (lf 1135011022429847708) (lf 129757741858980) (lf 3219847)) (node (lf 123156108116120) (lf 14631420108) (lf 17114800375) (lf 125356540198966))) (node (node (lf 1006706695) (lf 11879702695) (lf 9076798002144061571222) (lf 3195139)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 69825498701915) (lf 3342663)) (node (lf 1253401) (lf 140200551833775) (lf 1108016365720617126) (lf 138548129792016)) (node (lf 125906229436549) (lf 7449747535) (lf 136905708208312) (lf 126458199326806))) (node (node (lf 1122313) (lf 97318457409704) (lf 1117012018962530456) (lf 3178773)) (node (lf 83417800140907063963435012) (lf 12819341499) (lf 140202833862871) (lf 3408215)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 139104127590605) (lf 100066027552796)) (node (lf 127004935774343) (lf 123159329751244) (lf 1711436586065690716) (lf 136354877866086))) (node (node (lf 92919001325701) (lf 1387141674136125476) (lf 68725718605909) (lf 3195173)) (node (lf 117108525670533) (lf 4094009373) (lf 141302345474257) (lf 3178861)) (node (lf 121508719730829) (lf 127008023044231) (lf 1007715) (lf 136350717116456)) (node (lf 792726454291169416) (lf 1531274456545771540) (lf 1139548160517701820) (lf 792726454291169416)))) (node (node (node (lf 9463472261) (lf 12684992677) (lf 122610110882003) (lf 9445881521099197104318)) (node (lf 1543675923) (lf 1396149973036613654) (lf 139103322218701) (lf 3408183)) (node (lf 5838921751) (lf 8523341883) (lf 1892455) (lf 3441021)) (node (lf 55528894308389) (lf 7315628109) (lf 17114783975) (lf 138550679928886))) (node (node (lf 1543626759) (lf 12819226791) (lf 123709622509781) (lf 3293443)) (node (lf 46730922074131) (lf 101717107875993) (lf 6510338135) (lf 3195211)) (node (lf 153933305790472) (lf 139650796011694) (lf 6913040425) (lf 100065759117336)) (node (lf 1368103) (lf 14966989007) (lf 8389615707) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 3959857203) (lf 6376087579) (lf 3424537)) (node (lf 99516071190675) (lf 16845889723) (lf 1008928926708973774) (lf 3178845)) (node (lf 102814874558611) (lf 125358554316997) (lf 130307430383788) (lf 125354795368476)) (node (lf 819750800968704134) (lf 6107603027) (lf 141304224768237) (lf 2064508))) (node (node (lf 9887797121271134814221) (lf 101716973740197) (lf 68725987057749) (lf 3309863)) (node (lf 7822230218758660702340) (lf 68723570810925) (lf 9445746397716005191888) (lf 3211631)) (node (lf 8117414157133615939724) (lf 4765294601) (lf 1666398938913718322) (lf 116560312827956)) (node (lf 385069) (lf 121510599237843) (lf 1720444884832075838) (lf 385069)))) (node (node (node (lf 10000375941) (lf 15906218125) (lf 122610110881943) (lf 141304359002337)) (node (lf 10403094675) (lf 105015777091751) (lf 121510330736797) (lf 3277117)) (node (lf 100615582834823) (lf 516143) (lf 131407143526599) (lf 3383707)) (node (lf 99517413531813) (lf 14832738501) (lf 16577781943) (lf 125358553464916))) (node (node (lf 11208302727) (lf 1450033) (lf 123709622509721) (lf 3416479)) (node (lf 29139004497941) (lf 136901614280873) (lf 69825364451415) (lf 3342667)) (node (lf 119307280507017) (lf 175926021685296) (lf 991333) (lf 125354526933016)) (node (lf 56628540203047) (lf 13893165199) (lf 17114833147) (lf 136354475212896))) (node (node (lf 2751602697) (lf 12282405043) (lf 16846151899) (lf 3326235)) (node (lf 117110136283283) (lf 1548349) (lf 193520556818524) (lf 3375457)) (node (lf 51129237069845) (lf 5839118407) (lf 69826438291503) (lf 138548935098396)) (node (lf 26940786663461) (lf 14430150867) (lf 139105067180221) (lf 139654889193596))) (node (node (lf 95118293049477) (lf 103916265447573) (lf 68725987057693) (lf 3244331)) (node (lf 47830433718291) (lf 139100906021045) (lf 194620404039779) (lf 3252619)) (node (lf 6375858199) (lf 5436383241) (lf 2023603) (lf 126455917625396)) (node (lf 1532077) (lf 119311307415701) (lf 141304358985951) (lf 1532077))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 990910679573102740) (lf 141304358756543)) (node (lf 97316510998665) (lf 846776247694688404) (lf 139103322218715) (lf 3211569)) (node (lf 47830433718279) (lf 139100905906333) (lf 13134568224772871192612) (lf 3506553)) (node (lf 123705863938201) (lf 1695949) (lf 1859763) (lf 116560447045686))) (node (node (lf 13221798021) (lf 7449485359) (lf 122609976533143) (lf 141304157634784)) (node (lf 14161207443) (lf 9076653869361651925142) (lf 9298167940976811278492) (lf 3506497)) (node (lf 819738705199775878) (lf 8523341879) (lf 1108016365720846502) (lf 92368640737296)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 140754200477912) (lf 139652204838996))) (node (node (lf 13355901063) (lf 11215841098488869093392) (lf 136904298930329) (lf 3211529)) (node (lf 29139004465157) (lf 1116994424628740248) (lf 123710025195735) (lf 3490133)) (node (lf 7969822190145161576596) (lf 6778691653) (lf 68726792233005) (lf 139648178307096)) (node (lf 127005338443943) (lf 6510223437) (lf 16846119099) (lf 138553766936676))) (node (node (lf 92919001325703) (lf 12550824083) (lf 53332555817045) (lf 3490079)) (node (lf 117108257235077) (lf 4094074925) (lf 123710025179297) (lf 3539297)) (node (lf 103914654638235) (lf 12027736550504854511622) (lf 131407143362735) (lf 117659019165736)) (node (lf 101716168335497) (lf 981902380739747986) (lf 1153060609606910172) (lf 101716168335497)))) (node (node (node (lf 2483200005) (lf 11879686309) (lf 1540278906820018198) (lf 9445881521099734106334)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 123709890928845) (lf 3506485)) (node (lf 47832446984211) (lf 1564735) (lf 125909249589412) (lf 3375485)) (node (lf 1351717) (lf 6241787981) (lf 16712130791) (lf 126456051843126))) (node (node (lf 1543577607) (lf 12819243183) (lf 9076770979996205891734) (lf 3227907)) (node (lf 1220629) (lf 101717107974313) (lf 6510338139) (lf 3408201)) (node (lf 1261021641035644936) (lf 105015844192430) (lf 9076870067985174806694) (lf 85772107743256)) (node (lf 810742502202318980) (lf 5436465167) (lf 140754200232120) (lf 1753174))) (node (node (lf 13745036271623) (lf 97318457409680) (lf 1117015867454570648) (lf 3277077)) (node (lf 83418980732527781374738436) (lf 12685107355) (lf 140202833862863) (lf 3424599)) (node (lf 1269787) (lf 117111747289221) (lf 139104127590573) (lf 116558702215196)) (node (lf 127005875364007) (lf 114912791199888) (lf 1711436586065690684) (lf 138553901154406))) (node (node (lf 684626317392527492) (lf 1387141674136125460) (lf 51133398294557) (lf 3227941)) (node (lf 117110136348821) (lf 8389107757) (lf 141302345474209) (lf 3244397)) (node (lf 6936696433977169445004) (lf 117661570228358) (lf 1007699) (lf 138549740404776)) (node (lf 828755251310133384) (lf 1531270608053633044) (lf 1153060608667254972) (lf 828755251310133384)))) (node (node (node (lf 10000343173) (lf 11611185293) (lf 119311441748167) (lf 9445881518900173848766)) (node (lf 1812111379) (lf 105015777091763) (lf 123709890863261) (lf 3424567)) (node (lf 47832446984199) (lf 4228309039) (lf 7449927719) (lf 3506557)) (node (lf 55528894341157) (lf 14027432133) (lf 17114783959) (lf 139650191573046))) (node (node (lf 2617434119) (lf 11745419407) (lf 136903762043093) (lf 3326211)) (node (lf 29139004465171) (lf 136901614297257) (lf 69825498701903) (lf 3244363)) (node (lf 153933305774088) (lf 175926021685296) (lf 991335) (lf 116558433779736)) (node (lf 30239724216359) (lf 16040730831) (lf 8389615675) (lf 125359358771296))) (node (node (lf 1677795333) (lf 3557187603) (lf 14967087323) (lf 3490073)) (node (lf 117108257235091) (lf 12550824091) (lf 1144037465621479630) (lf 3277149)) (node (lf 102265051635858) (lf 116561924366468) (lf 138554371571884) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 5704933395) (lf 141304224768221) (lf 2080894))) (node (node (lf 86321394720901) (lf 101716973740181) (lf 53332555767837) (lf 3424553)) (node (lf 1237015) (lf 68723570810909) (lf 8302034753247350751392) (lf 3285391)) (node (lf 8117414155484147122316) (lf 663623) (lf 2056439) (lf 117659824472116)) (node (lf 483373) (lf 121510330785989) (lf 1720444884831944766) (lf 483373)))) (node (node (node (lf 11074117765) (lf 1433647) (lf 135804250415303) (lf 141304358969569)) (node (lf 12013707411) (lf 101717107859607) (lf 139103053717661) (lf 3350935)) (node (lf 118207768879239) (lf 8523341871) (lf 131407143526567) (lf 3441023)) (node (lf 95119098552453) (lf 15906480325) (lf 16577650871) (lf 126458065109076))) (node (node (lf 13355786375) (lf 3288719401) (lf 136903762043033) (lf 3449251)) (node (lf 46731190542357) (lf 136901614280857) (lf 8523604059) (lf 3375445)) (node (lf 119307817394325) (lf 21475344432) (lf 827433) (lf 126454038577176)) (node (lf 56628540137479) (lf 16040845519) (lf 16980599003) (lf 138553498501216))) (node (node (lf 2751668233) (lf 12550840499) (lf 14698569883) (lf 3440925)) (node (lf 86321931657349) (lf 4094124085) (lf 193520556818512) (lf 3408225)) (node (lf 51131384569877) (lf 6912925767) (lf 69826438094895) (lf 139648446742556)) (node (lf 26940786647049) (lf 14698586323) (lf 141304224653533) (lf 26940786647049))) (node (node (lf 112711552966797) (lf 101716973625493) (lf 68725718556749) (lf 3260715)) (node (lf 1677910023) (lf 139100906021021) (lf 15504023779) (lf 3375481)) (node (lf 1288081174635429910) (lf 663561) (lf 2056419) (lf 1474612)) (node (lf 1532079) (lf 990910679573217476) (lf 141304358985919) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a3efc3190675 0x12c420547e186be 0x15f4155436386c6 0x1c1437042a38546) (w 0x13743f1c6550557 0x1f9e12e82a68fcb 0x1fa607581a30511 0xc9c3f5c5b30bed)) (q (w 0x1fbe1e9840c8fdb 0x1fc62e6856f07d5 0x10423f9c56f0bed 0x4d432886450d96) (w 0x10423fbc4b50feb 0x31413747f9896a 0x10a23fec2530ff7 0x1b2a3ffc59709a6))) (q (q (w 0x1c7434948018e3a 0xa44402c6511007 0x201e06282530262 0x1b7c404c7130e21) (w 0xe841ce81769017 0x15f42c38526901b 0x20460848130901f 0xa1c0d2819d0aa9)) (q (w 0x204e2c483f9073e 0xe3404080830119 0x15ec2c0860e8107 0x59404e8156902b) (w 0x5e4167815882cb 0x2004328481782e2 0xa4240dc40d1033 0x1a6440ec5f70ae2)))) (q (q (q (w 0x1b4431f86410e3e 0x9143b6481f8d9e 0x18e03180670e56 0x22395c5730819) (w 0x1004012882181b6 0x94c148482387fe 0x179a413c115104b 0xf4c1f648298b7a)) (q (w 0x20b62cb842c9057 0x20be06a80e50011 0x10ac216859b06e1 0x20ce38e871a9063) (w 0x20d61e98115081d 0x454261881f0819 0x15ec218483787a6 0x2f4137442b8856))) (q (q (w 0x1fe2218c57305d2 0x186c41447f98206 0x20ee2bb85e69073 0x168c38d871d0dfd) (w 0x20fe0748400907b 0x2106365871d0d7d 0x1ad2421c7130d45 0x16f42f548458e1a)) (q (w 0x212638e86dc908f 0x213626f884b8e36 0x169a427c61f0b5d 0x1c1434648518c36) (w 0x2156401868890a7 0x1b7c42bc7130d81 0x216e42486ca90b3 0x1a9c42ec6e50dc5))))) (q (q (q (q (w 0x2186421868a90bf 0x1c143614863866e 0x58c1f8865f10cb 0xfc62b785f282c7) (w 0x17da32fc5bd0bd1 0x1c7435048678636 0x21ae30e884690d3 0x1d22436c8030d41)) (q (w 0x802437c75b0582 0x15f41414871833a 0x21d6129827090e7 0x1aea43bc5930b59) (w 0x7e41c286810db6 0x21ee130828290f3 0x17aa43ec0dd0011 0x1a0a43fc46505ba))) (q (q (w 0x1c02341c1f90c72 0x22062d1868b0e26 0xa9a441c3dd0801 0x1fcc20548858b32) (w 0x22260e482a2910f 0x1002445c3050bd5 0x12741c6488d893e 0xad43b9488f8916)) (q (w 0xac43b148918ec2 0x802448c8910576 0x1c4c3454893841e 0x1b1c372868e912b) (w 0x22661f78271112f 0x14b244dc85909c1 0xa0a44ec1cb0b3a 0xcac100489f860a)))) (q (q (q (w 0x21a6434871a8657 0x1b1a44dc89b07e5 0x186c2d448a18dca 0xaf42d448a38b1a) (w 0x1a943828702914b 0xfbc42b87008e07 0x17da453c3d30b46 0x162415448a98b72)) (q (w 0x16fc23148ab8af6 0x22be246838c915b 0x7e2458c57307dd 0x126444546818d02) (w 0x115c1ce838c9167 0x22de3f9840c916b 0x22e608f811b0011 0xaa245dc63d0d29))) (q (q (w 0x97444f48bd8b3e 0x47408c8008913f 0x23060ff8268917f 0x1c52461c86d0675) (w 0x1744137885390a6 0x231605e847d05ee 0x21f2447c88f1045 0x35c004487d81e2)) (q (w 0x8f41a048c781ce 0xd3c22d84a69193 0xd3e2018401111e 0x22d620188b50801) (w 0x17f42e448cb918e 0x10b22fec1ff08ba 0x22e2466c3dd1196 0xd3e1ee8139069e)))))) (q (q (q (q (q (w 0x233e39982b30e69 0x233c15c82bf0ee5 0x9a42eb858a919f 0x233409c811b0802) (w 0x12a4433413987ba 0xa3c07b85711062 0x1914349871b052a 0x234618d833f0d42)) (q (w 0xcea469c31b051d 0x34c00448d58d42 0xa3a46bc0df01a7 0x236e18d88d99186) (w 0xcec46ec8430e21 0x19dc38286a491bf 0x238e1cf855691c3 0x102a472c5c70b15))) (q (q (w 0x26c00448e7896a 0x1004216802511d3 0xf7422d845d07fe 0x23b614c82c291d7) (w 0x15841c288450de9 0x23be30c8622908b 0x1241b783dd111d 0x1c7c368888691e3)) (q (w 0x1a5c34c863f0c82 0x221e18d84b3051e 0x1c7c479c7050d9d 0x15cc433840b11eb) (w 0x221e25988870ae2 0x1ac247bc321067d 0x16f430746b18e0a 0x1c7c382869691f3)))) (q (q (q (w 0x23f62fb828f11f7 0x18ba02ec05d0e49 0x433e87258dfa 0x143c10c855691ff) (w 0x8640f949018a16 0xa22481c5570426 0x143428785e107fa 0xc0c1004905834a)) (q (w 0x2426141890785fa 0xe1400087250d6d 0xa9c16a85c88e4b 0x1742485c2650b16) (w 0x2124349490d9016 0x243e43882849093 0x9b2488c3531201 0x974142491384a6))) (q (q (w 0x245e259840a922b 0x143248cc25f0401 0x17042c5491b8a9a 0xa3a48fc267123b) (w 0xc1c100492184a6 0x1284457430785fe 0x248e11b8084915f 0x137c492c84b0bed)) (q (w 0x18da493c3210976 0x98405646378c72 0x24a616e82888c73 0x7cc287821311c5) (w 0x24ae15e81a50a1a 0x142a496c2630b15 0x1b7c26e492f8686 0x24ce37286d09263))))) (q (q (q (q (w 0x1b7426e49358d32 0x102a49cc475126f 0xf4c49c86450d96 0x23b613a88ec9273) (w 0x227a43dc0d910f5 0x98c100493b81b2 0x24fe075889e927b 0x25063658645126d)) (q (w 0xc6c49049438816 0x251e2df858a928b 0xcea4a4c44b0b4d 0x252e26e885f90be) (w 0x9ba4a6c41b0b4d 0xf4c205494f85d6 0x237e46f85d092a3 0x9bc430c8610675))) (q (q (w 0x243648684dc92a7 0x1fe24aac7f90f5d 0xa7419749579282 0x183c30b85c5046a) (w 0x1242d4836f0772 0x256e4a6861692b3 0xb544a6c94d0c1d 0x256c11a829d065e)) (q (w 0x169a4acc9590b52 0x1e4046495d886e 0x148c2c7895880f3 0x8b40f281d492b3) (w 0x257e2e2820083cb 0xa4a46ec8dd0b9d 0x94c2088961926a 0x259625989638212)))) (q (q (q (w 0xd6c4b3c8870f21 0x17c08187f692d3 0x1daa3b0c7610fef 0x25b61ad896b8fee) (w 0x2024329496f8f5e 0x25a43eb49718ba6 0x6d43d7896f0396 0x1966321865892d3)) (q (w 0x163c4b4895d0f41 0xfca4b4c9590e82 0xd1c1f5496f868e 0x1d2e05f874a92e7) (w 0xfcc4bac8650e29 0x143c2a183430b9a 0x15bc1f649778a1a 0x1c5436389798ba2))) (q (q (w 0x1a34347863f0c82 0x11d417587fd0d1b 0x163c452877f018a 0x1c5c450896e8d8f) (w 0xbac4bb85d10f1a 0x78c36387970b66 0x72c23a85210b52 0x163c452877f018a)) (q (w 0x18c431780008d8f 0x6544bb87c88c5f 0x9bc1398571031e 0x18c623a82eb0d1a) (w 0x15cc31f86c307d9 0x1a342e8826f0e2a 0x148431887708d87 0x1d0406289590d8e))))))) (q (q (q (q (q (q (w 0x210448b463192d2 0xfb24bbc3d307da 0x4da4bdc2710ae6 0xbac36147e58fca) (w 0x1d04062847512fb 0x18c631885b312d2 0x242e484610159 0x9d413f81ad0b16)) (q (w 0x754161846183fe 0x1daa4bfc5a90b96 0x17224c0c7c50a7e 0x6bc1c4898383fa) (w 0xa6415983570b16 0x1434285897f004e 0x172c2d985cd0a86 0x150c1a187f092ff))) (q (q (w 0x754230850d0a1e 0x1c444bf87850566 0x11d41f485cb0d82 0x25fe25d84dc88c3) (w 0x18f436f84750fae 0x112c20b842108c2 0x260426c83e90b4e 0x25a43a086c70c62)) (q (w 0x163c024852112b2 0x245a230c58f0b52 0x24e2318c4b31282 0xf8c47246c78966) (w 0x24e601381ae91cb 0x18b24acc0c512f9 0x158400086f50e1a 0x219c2fa8105096e)))) (q (q (q (w 0xd1c3c6497d852a 0x261e1c985cc930b 0x26260e7893d054d 0x241ab83891215) (w 0x242e285850d004e 0x19da4c5c25d0501 0x162a155c4e10556 0x8044c4826305aa)) (q (w 0x190c34d4677839e 0x263613080088d37 0x8023f4c2830fd2 0x1364311498f838e) (w 0x11844c9c5cb1323 0x105c48549958be2 0x21d2485c5ad0842 0x190c3484875818a))) (q (q (w 0x1a4647f81f88c87 0x6c47fc39f06ad 0x694495850d0a1e 0x754159890a9257) (w 0xe242c585c903fe 0x241ab83e504c2 0x124285850d004e 0x265e15989149217)) (q (w 0x9141e582ab03c1 0x1dac155c05f0e52 0x266611b822d011a 0x162c48585c50402) (w 0xf9413083970742 0x6a4004835700e2 0x1434013818f034a 0x242e02481b50a16))))) (q (q (q (q (w 0x8041d2839b1331 0x1f5c0da85c50aae 0x1c41f282610b16 0x63c0d481ad0012) (w 0x155a4ccc5cb0092 0x944cb81d503f6 0x2664287839f06ae 0x172c024890b1256)) (q (w 0x1a36346826e9217 0xbac062892b8ae2 0x266623a895992b2 0x163c4ca890b0efe) (w 0x11d41f487410a42 0x11d44ac87409217 0x19f633e81f8932b 0x18f4329837f026d))) (q (q (w 0xd1c1f9889b0d82 0x266e23a87c506ff 0x1f124cec97507d9 0x1adc1c2499f8a7e) (w 0x242c4cd87408d6f 0xc0417d82009337 0x1fa615e87e905f7 0xa2414181a31319)) (q (w 0x268617d8758931b 0x243e2c182d1121d 0x71c15e89a11319 0x15bc2e849a18092) (w 0x1b0438883eb1347 0x17c3b549a58c7a 0x2bc4d08980934f 0x26544cd877f017e)))) (q (q (q (w 0x1f22485c7411216 0x1f524cac7c70c36 0x26863eb899b8c36 0x1f5c3ea85bd1299) (w 0x160c143494d9342 0x25324d4c3051116 0x14324a6c5230b1e 0xf9448f49ab8aa2)) (q (w 0x69c0d080090402 0x226e23b889a923f 0x26b634587130ca5 0x9ec4d7c215035d) (w 0x9c1ab839d0bde 0x78c47649b18a16 0x26042a689b091db 0x23b42c585bf071a))) (q (q (w 0x105c2d481e307d2 0xda4290858f0b4e 0x1b0445882709363 0x194c31e89b38d16) (w 0x17c3bf80c5026e 0xa7c26b8830936b 0x25342f8804909b2 0x2324dbc3691216)) (q (w 0x9c1cb83a100e2 0x26e4285899e9373 0x1e4446882450e52 0x75411b822d0ed6) (w 0x162c2df838d136e 0xda429080490b1e 0x23b42d2890b129a 0x23460da89b103c6)))))) (q (q (q (q (q (w 0x24013850b1301 0x148402488d107ca 0x15344c048d183c6 0x17542c583e3071a) (w 0x163c0f188ed11a2 0x78e4d883690a42 0x1c2468c0230505 0x85414148ed8032)) (q (w 0x754460858a936f 0x142c0d686770baa 0x163c00280270356 0x26d410c892e8357) (w 0x23060c7899f035e 0x26e43ac84770555 0xe3411b822d01b2 0x16fc0ea850b0506))) (q (q (w 0x162c33b85d50bb2 0x2446082610352 0x6d43b5899f0356 0xda43a085210092) (w 0x105c21089b1031e 0x6ae2c781e30b5a 0x674130891d0401 0x248445d89b29183)) (q (w 0xd1c460877f018a 0x1e4448f831b0f8a 0x71c0e5818f036a 0x21d442a88d29177) (w 0x22ec00448c184a6 0x22ee29080490b1e 0x23063c888c10efd 0x6ac0e588bb0346)))) (q (q (q (w 0x63c0f185ad082e 0x242c4a681b50b1e 0x6d446041ab8e82 0xfbc2b785f483c7) (w 0x66c1238347044e 0x18a4315866b0d0a 0xcfc006805b0002 0x1a8435f871f026e)) (q (w 0x3ec322863f0ca2 0xb9c3498697020a 0x94c46d88d3100e 0x1e4406281db0636) (w 0x25340e581e3036a 0x78e3bf87411216 0xcec12882dd0501 0x18fc34986a511a6))) (q (q (w 0xc6c32886550c8a 0x263418287588c7f 0x162a335c0af017e 0x92c10085c104be) (w 0x13402d81f30e52 0x105c31f866b026e 0x78c15e85ad0f22 0x25342908049036a)) (q (w 0x72c0d587411216 0x162a0f1c58f038e 0x1d2a20bc2810bb2 0x2a413445d9818a) (w 0x234c2b888668153 0x1914335c6930e36 0x1d2e26f86dd0d2f 0x1c9a45dc2b31315))))) (q (q (q (q (w 0x1382393c05f00b6 0xacc3f348c18fc6 0x247e2a7850c923b 0x24be1c6891b1301) (w 0x26c614c858b0b7e 0x1dac33b891f133d 0xda4290858f1362 0x24be1f1892e9363)) (q (w 0x162c2ea850d133d 0x169c2d682990ed6 0x26cc21089b09367 0xda4290858f125e) (w 0x248440281369363 0x24a446d49b3818a 0x105c09b8251015e 0x17c4d9877f0c7e))) (q (q (w 0x16a43c8876b0636 0x26a220bc1b50b1e 0x2bc05f8759115e 0xfbc1a4897c8c7f) (w 0x234c2b8857304b6 0x18f4349871b0d82 0x4dc32886530c8a 0x1e44161831b0c7e)) (q (w 0x14542d2876b00be 0x75410f8369036a 0x78c4d884170092 0x1d04485894d0356) (w 0x15c42fb44178a42 0x41423387248c7f 0x4d426e80b50186 0x191432886dd026e)))) (q (q (q (w 0x1d2c1e383c30cd6 0xa5440281348e37 0x12a441880f70e97 0x1dac18d805f0e36) (w 0x1240da84170f22 0x242c4a689b106d2 0x24bc3a081ab03c6 0xda429081ab03c6)) (q (w 0x78e42b86528357 0x220bc47307d5 0x1f52314c62b0c52 0xa520d5c90b0356) (w 0x190434c862b8632 0x1e54084840f0da2 0x1c6e1e981b506b6 0xacc457c44b0b59))) (q (q (w 0x6ac1f484d90b1e 0x6ac3d987410e36 0x236e40086888e37 0xf4c0848875081e) (w 0x1f744d086169217 0xd6c20589170952 0x4c2494c5230b1e 0x1914328892f8206)) (q (w 0x1e5414e89290d96 0x3141e9835b1216 0x204440c840e9217 0x1fe2494c3d30212) (w 0x1afc4a6c6450d96 0x1f1c287834307de 0x1e540e5876f032a 0xf4c290835b1252)))))))) (q (q (q (q (q (q (q (w 0x1e0c485818f018a 0x1d040d587b30e36 0x65428787c68e37 0x1c6c457490b831e) (w 0x6ac1f484d90b1e 0x22be23b84dc8e37 0x94c4b0c961081d 0x12d44ab497d8212)) (q (w 0x26a61ad847512af 0x26c61f681e30261 0x24c631e84a91261 0x6ac38d89a90f5d) (w 0x1fa40ea471b8e82 0x26a61a183ea8fd3 0x26824d9c1050269 0xdf426f49b58b96))) (q (q (w 0x1afc36e813707de 0x245c36586450ca2 0xd6c1e989b50966 0x1c1432a437d818a) (w 0x4c44dcc6a50cab 0xdf43d749bb867e 0x24ec49f800886fb 0x24ee02482b30eb2)) (q (w 0x190434c862b0f21 0x24ec3fc81030da2 0xdf43bf81b506b6 0xdf63a081ab0e36) (w 0xd6c1be847712ad 0xdf60d587af0e82 0x1b02320c5bd0c21 0xc3c14a46d19086)))) (q (q (q (w 0x163c1be89488e37 0x6ae26c83e90356 0x1eba1bec3e91291 0x25b43a047f986d2) (w 0x23e425987d69087 0x1dfc1b783b912c6 0xaf4204835b0f22 0x1240da88430396)) (q (w 0x163c2d487410a46 0x10dc3fc836e9087 0x6ac02488430f42 0x1e82421c58f0b4e) (w 0x12241c6493b8356 0x100c200839d0913 0x122624d8488927f 0x1ebc1b483dd1061))) (q (q (w 0x1242c785ad053e 0x8042ea892c9063 0x10dc4b587ae92af 0x72c3a0893b06b6) (w 0xffc1a6898092c7 0x162c2df85d7071a 0x20c43d783b90846 0x210c49d852112da)) (q (w 0x16b414c81cb0e82 0x1dfa211c58f12c6 0x1914350833b05d2 0x1d643c8831b0cd6) (w 0x1eba335c1b50976 0x19ac24f882307ba 0x6d41ad89670092 0x1eba335c4231276))))) (q (q (q (q (w 0x20c61ad8791110e 0x6d4211866b086e 0x210c2e589a11276 0xaf4483898c8847) (w 0xf7449f466b838e 0x1e4249fc36f086e 0x1b74322869311a6 0x119431884dd0ae6)) (q (w 0x258e1ad87af0966 0xf840048353133d 0xacc4b18401080e 0x6d4024887d0b5a) (w 0xd6c0e7896692c7 0x974484496b836a 0x16944b5890983aa 0x24fc1b487af12c6))) (q (q (w 0x26d4024887d0b1e 0x76c421893b0846 0x210c335876a9087 0x12449d842310fa) (w 0x101400d80088847 0xa140f9858904c2 0x21f44c6819d0422 0x24fe1f080089087)) (q (w 0x21f4142858b0346 0x1fa425388431232 0x10dc1b783870716 0xaf44c685ad121e) (w 0x14842c781cb038e 0xa4a3f4c04910fa 0x1daa421c40f0ae6 0x258e26c84230fd2)))) (q (q (q (w 0x23ba4b5c3530a1d 0x15cc20749bd8b06 0x1a4c3658842937f 0x270602f81349087) (w 0x42442186450ca2 0x1d040da835b0f5e 0x1fdc3c449c392c6 0x258c3a0835b1386)) (q (w 0x223c18649c3839e 0x270c1b4843707ba 0x7fc0fd84230092 0x270e1308126911f) (w 0xe741c6845b0b16 0x22d42008403085a 0x163c1b4843707ba 0x73c024887d0a42))) (q (q (w 0x6ac2d28968916b 0x2716013800892d3 0x101c2c483e1050e 0x10124e3c87d0802) (w 0xa242c48261138a 0x21f44e389690506 0xa0a4e3c88f0092 0x2324e4c5a9137a)) (q (w 0x23b4155809102d6 0x169c4de8287031e 0x119425389c912d2 0x148c0da858f138e) (w 0x108c3f4887d0e82 0x8d411b896309b2 0xe2c1c3888f045a 0x22d41b783b90766)))))) (q (q (q (q (q (w 0x26e409a416b8092 0x23840f042378682 0xb4416688ee83c3 0x10dc1b783b90402) (w 0x16a42d68283042a 0x754159825d132e 0x163c43e87e902d6 0x108c291804909b2)) (q (w 0xaae084884282d7 0x1e823f4c31b11bd 0x1fa20b5c1ab02d6 0x1c442e641ab8b66) (w 0xbac2e747e98c7a 0x22d64618920911f 0x137407b84a90859 0x1ecc4b2879491bf))) (q (q (w 0x23b6024836e91c3 0x108c477c5f11321 0x944187895292c7 0x25a6351833a92cb) (w 0x1a2c30c863d061e 0xbac462826f0b62 0x24c43454991817a 0x2f4175826f1322)) (q (w 0x10dc478493188fa 0xbac45a48f191da 0x191415587f8916b 0xaae1ad85d10e1e) (w 0x8f43fcc1f30ed5 0xd04026818f03be 0x1a24350813504da 0x42442186450ca2)))) (q (q (q (w 0x16943d782eb04a6 0x16c415584651046 0x22d418786190b02 0x1240da858f06b6) (w 0xbac3a0893b0a46 0x23c431183b906d2 0x1e4449d842309b2 0x237c14941df8eb2)) (q (w 0x1a4c36f843707ba 0x25f4322863d0f6a 0x9bc2b786890d16 0x2f423e8931118a) (w 0x163c1ad82eb03be 0x258c49d8523036a 0x26843a0879104a6 0x216c26f41df92c6))) (q (q (w 0xd6c3fb42ab8822 0x77c0e5876f0e82 0x1f1a349c4230f66 0x9cc29f890b069a) (w 0x194c1c6863d0d16 0x2f42c5813711d6 0x17c3ae829905d2 0x10dc1ee88f10b5a)) (q (w 0x163c3b7869306d2 0x24ec21185210092 0x1a4e3a081df0396 0xd343e3c53f0ea9) (w 0x119423e83ff0e92 0x23ac478838d121a 0x10b42c584a90b62 0xf742d6829f0532))))) (q (q (q (q (w 0x1242c78369086e 0x77c0e5893b0a42 0x1d2245ac69305d6 0xd6c41187510fee) (w 0x5f419d48238092 0x18f432986a30262 0x11942e8890d0e22 0x17220bec82305d6)) (q (w 0x19dc15381fd0bfe 0x1eba2ffc5830b02 0x1a2c1378573081e 0x194c322863d0d96) (w 0x17fc07b81310ca2 0x163c1ad817d0b4a 0x16c42c082eb0a42 0x1a4c45a88ed0716))) (q (q (w 0x108c49d81df0396 0x1b2c4aa417d8e82 0x18f61ad86510c8a 0x18f4345c9a70269) (w 0xd6c4aa463d81ee 0x174438786450d96 0x17fc2d2840108ca 0xe2c0be80af0c7a)) (q (w 0x163c2c085b111da 0x72c49d84230a42 0x1a4c175874103be 0x2534350417d916a) (w 0x1ebc30c830f0676 0x4da2ffc4d90c46 0x18640be80bd134e 0x1d041dc85230b1e)))) (q (q (q (w 0x194c19d830f0c46 0xbac21184d90d46 0x16c42ff463d8d26 0x18f438987110ba2) (w 0x1d04291835b0b1e 0xbac1b483b90846 0x9942c5463d8d26 0x5f42ff464587c2)) (q (w 0x1a4c175863d08fa 0x108c291835b0b1e 0x5f63a083690772 0xd6c0be87610eed) (w 0x5f61b4816b0e82 0x5f40e581df0efd 0x1e4396417d82d6 0x10c409a875d00b6))) (q (q (w 0x754328868903ce 0x171411a871d0402 0x25f430786171086 0x1e540f287dd0212) (w 0x1e63d981b511c2 0x1e415b87f70edd 0x11842d487830f66 0xecc1de836902fa)) (q (w 0x1241ad858f0772 0x5ac21187410a46 0x5f64ae836e80f3 0x5ac1b788b50efd) (w 0x12449d807902fa 0xda409c40798b1e 0x7fc3c288870eee 0xb043c181d50c36))))))) (q (q (q (q (q (q (w 0x169c15c88cf057e 0x163c0da84450b5a 0x4b4290804906b6 0xafc3bf416b80f2) (w 0x26820efc07902fb 0x73c21f87af12ce 0xd6c0da866b1212 0x124417858f0b5a)) (q (w 0x221c4d041e580f2 0x79e1ad81b50f2a 0x1f9c2c5811907cd 0x85410082cd05a2) (w 0x9740e789970506 0x20bc0f287b303ce 0x10fc1b7838b0efe 0x1242c781df0b5a))) (q (q (w 0x5ae0b580790a42 0xee447c88870f09 0xafc1b787830eee 0x169c2d4843f119e) (w 0xd6c2c781b502d6 0x1e409685230092 0x79623b897682d7 0x5cc3ae81e78192)) (q (w 0x1e943d984a30fba 0x170416885c505b2 0x10fc2d6417389b2 0x108e03c82b90b1e) (w 0x255a034c0690115 0x14286891f07ce 0xd561aa8357004e 0x98c00283e70b15)))) (q (q (q (w 0x17542a78201035e 0x1d52230c50b0a1e 0x79e4ca87ab03ce 0x1f5a251c53f0e91) (w 0x79625180c903ca 0x128e23286311341 0x4fc0f2815902ee 0x8543d787c507a6)) (q (w 0x4fc0a180050052 0x7943d7402983fa 0xa403ec07d03ce 0x186c2d6813b0cee) (w 0x1f541c3835508c2 0x9ac0e7835b0572 0xdbc1c5800507ce 0x1e40b581cb0846))) (q (q (w 0xa6024858f0a42 0x162c0b9807d0401 0x5400e81450542 0x98c0ac401d8572) (w 0x5bc0bc85d70b16 0x1f6024830711ae 0x1f409fc1e503cd 0xf9c014801d0f5e)) (q (w 0xd54230861b000a 0xe2c1ad87d5070e 0x1e4211804906de 0x5ac13581cb039e) (w 0xcca00ec58f0a42 0x128c2f6402982aa 0xccc2c081fd0aaa 0xc1c46b8029015a))))) (q (q (q (q (w 0xa9c3d783d3027e 0x7445f800904ca 0x1f5430d835508c2 0xe2c1c381cf04d6) (w 0x1484211804906de 0x163c1ad816b0396 0x16a43d080790572 0x7603c82b90b1e)) (q (w 0x74014c4450b59 0x7603c858f0572 0x246c03ec9390a15 0xd5c28740ad8a9a) (w 0x162c1348005035e 0x4fe056838d0b7e 0x2b409f83e30719 0x7fc2d381391302))) (q (q (w 0xb0402481d503f6 0xda4135843f0b5a 0x5ac03c85210b1e 0x6d441840ad803a) (w 0x20da09cc0ad003a 0xc64490413f864e 0x268447c87d68287 0x2b41b783b90272)) (q (w 0x2b629180490b1e 0x4e605688ef1341 0xf4c0a2c11512c1 0x10fc22287b30f4a) (w 0x1e5412981390b4e 0xd6c2c781b5015a 0x7600e816b00f2 0x2b617b80c90d19)))) (q (q (q (w 0x4e61ad81b5110d 0xbac0aac86104d9 0x5ce4a0841082d7 0xc842fb41e5896a) (w 0xa86160802883cf 0x162a1aac3691199 0x7216cc2d905ae 0xc6446c44239326)) (q (w 0x512230c2eb04a6 0x1ed41e9835b036a 0x5163cb82530f4e 0xd6c1e984b51285) (w 0x1ebc251c01d08ea 0xc2e167830a8bff 0xd02318c06d0011 0x6d4230463d848a))) (q (q (w 0xa43d0466b803a 0x1a3603c858f0cef 0x19ac34682b90f21 0xdba2ffc5ff00f2) (w 0xae42d6466b8772 0x18aa349c43f0d1b 0x3dc38887130d2a 0x16042d8842d0ba2)) (q (w 0xb040ea82350c32 0x1e442d6843f036a 0x11d4175843f0d26 0x137442481428ec3) (w 0x1dbe2548475036a 0xd0c285868d1309 0x174c2b7854307d6 0x1c4c38b86c10ba2)))))) (q (q (q (q (q (w 0x137437186df0dca 0x11d43b084a90ede 0x1b06175843f0092 0xd54465834f0c31) (w 0xae416081d5046a 0x1242c7802907ba 0x742e584d90a46 0xd3e1b48079087e)) (q (w 0x17fc1a786c10f41 0x148c290858f0846 0x16b21a7c01d00f2 0x10fc3bf8355857e) (w 0x108e1a780790b1e 0x1dd20efc34f03bd 0x1e40ef80290946 0xd3c21187770b1e))) (q (q (w 0x7cc1308630869f 0x77c33b44a3850a 0x27222ffc0790b1e 0xa0c12e81d5046a) (w 0x172c4de4677931a 0x1ebc25a89508d83 0x174438887130d9a 0xa41f3858b0b62)) (q (w 0x24040d846e388ea 0xa14371800506ae 0x7ec11a81c70d82 0xe2c014852106b6) (w 0xee433b85ff05ba 0x20bc211836f070e 0x172c0ef834f00f2 0x163c024852309b2)))) (q (q (q (w 0x29c1f345ff803a 0xb44166858b1312 0x9744cb82150402 0x128a290c5210b1e) (w 0xb3410082150422 0x75448786230c32 0xee433b85ff0a42 0xd3c417836f0716)) (q (w 0x163c21181df0052 0x1e426c85230092 0x16a20efc01d0b96 0x1242c781d50582) (w 0x16a21a7c1df00f2 0x77c03c858f0572 0x128e22285a68847 0x4e625181390f0d))) (q (q (w 0x4e43cc843f0b4d 0x19ac30b41398946 0x4e43d3452192b6 0x1b1c3d741398946) (w 0x4e42d3835b087e 0xd3c02482350a42 0x148c03c81df0846 0x1e1200ec01d0b1e)) (q (w 0x10fc2d482bf028a 0x128c290801d0b4e 0x77c211834f046a 0x148c024858f00f2) (w 0x1f0422385a6803b 0xae416081d480f3 0x1e429082350b52 0x8d429040798092))))) (q (q (q (q (w 0x1e8209cc04903aa 0x1ebc220897d07a6 0x1d043dd877f0f22 0x5161ad81b50b4e) (w 0xa520efc85504dd 0x5121a7c33f10da 0x163c00e8139114a 0x10ec3dd41398a46)) (q (w 0x163c09c85a7028b 0xa742904139803a 0x148c024858f0272 0x169a09cc58f0b52) (w 0x4e43eb44238b1e 0x163c291801d00f2 0x4e615985a880f3 0xd52251c39f0a19))) (q (q (w 0x743dd4521888e 0x1e603c87d70c3e 0x100a2ffc2eb0681 0x1204056466b87ba) (w 0x19de30f87ba815b 0x17420f3c4c303cd 0x324240882b12ea 0x10dc2d646c185ee)) (q (w 0x1c46080874a8dc7 0x2fc3a647618636 0x2fc240882a8edf 0x160c10782808eeb) (w 0xfb23c1c2130bd2 0x7f419947958902 0x13fc29547f783f6 0xc09448238b1e)))) (q (q (q (w 0x15941004831800a 0x210e2658428906f 0x212612e88d11175 0x1742097c659025d) (w 0xaa242ac481133a 0x15aa430c0470092 0x157443c48b58776 0x13fc29348c58ab6)) (q (w 0x20ac420840e9197 0x1fb2420c3d306be 0xd6c29748cd8986 0x1be437548d18ab2) (w 0x52c00b81468dd7 0x235e2c785ac8df3 0xa0a46cc0e10511 0x200437f48df8b06))) (q (q (w 0x23ae47a87ee91c3 0x1eba476c5590a49 0x8bc44948ef86be 0x130c47588cc9127) (w 0xfc29548cd822a 0x23c6074840291d7 0xa12484c5870501 0xf74478490b8b0e)) (q (w 0x18de31b800091e3 0x14aa487c4cd0855 0x1e42498c4ff0b36 0xb341994939822a) (w 0xcae196832a8667 0xa12186c1ff0619 0x5740bf493b835a 0x1afc33283ef07d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c367871d0e0a 0x1b2e1e98347081a 0xcb430882390549 0xaa2367c5990b7a) (w 0x1c1612e87e7046a 0x1f9a4a0c8690bf1 0x1c14199494d8b3a 0x26dc14243338fce)) (q (w 0x14001812a8e0b 0xcf6368833c8fcf 0x1aa2368c2450e51 0x23d420646a98d56) (w 0x25562d984c303ce 0xa0a4abc20f0499 0x1742199c25d0666 0x1b3c483495b8b66))) (q (q (w 0x1b2c39e496384ba 0x11415249678e5e 0x25f6248840092ef 0x23b24c2c4a909f1) (w 0x3243ca48ed86b6 0x264627f8524931b 0x79a334c6ab0cd1 0x1c0c19f49938b66)) (q (w 0x15dc30b49958b46 0x130c3f546158c2a 0x7c10b81b08c2f 0x1060208922933b) (w 0x257248ec5931239 0xb5c05449238b22 0x4e62c981388153 0x23c216bc5910dc5)))) (q (q (q (w 0xacc42446e38872 0x21de15b88769093 0x1e0a315c1150c55 0x16744c443038606) (w 0x18d631a80008f07 0x2316c62d0001 0x18ec00940018c66 0x18ce33c81f88027)) (q (w 0x7e231dc67b03f1 0x1acc1c241f98cfe 0x19ee35a83848cf3 0xe1233fc6b90709) (w 0x1af41c246b38d76 0x13f637484fc870b 0x198a2bac6fb0ae9 0x1c4c2ba46638e3a))) (q (q (w 0x195e37286568aeb 0x1982333c6e50ccd 0x1c2c31946618d56 0x19e638586788c67) (w 0x18b2336c70d0cd9 0x1c3431d462d8e1a 0x19ee386867a8c77 0x13f2337c6fd0cdd)) (q (w 0x1bdc00044fd8dfa 0x7e637b81f88003 0x192a33fc6f70cfd 0x1b6c31a464b8db6) (w 0x1aae36d86b28c6b 0xa8a32ec69f0cb9 0xc041469f8f06 0x209c43683368107))))) (q (q (q (q (w 0xbac3ae43378632 0x95434846b385d2 0x9bc0c986b584ae 0x640d846b984e6) (w 0xa4235dc2850e0a 0x14aa35ec319022a 0x1b960e586db8b3a 0x1ba6391869b0521)) (q (w 0x155437bc21b0bd5 0x93e117824e8df7 0xcea37ec32b1109 0xc84385c5a30e06) (w 0x8ec197470d85d2 0x1c4e2de88f90c26 0x1c7619083190f2d 0x1e443c1c2530d79))) (q (q (w 0x1f2a442c77f10db 0x1bec2f345318a62 0xcde17483368df7 0xc6412981df104d) (w 0x1c0e38185a283bf 0x1c92478c1cb0a4d 0xfca1ebc3d707aa 0x257609b83f383c6)) (q (w 0x9ba4c4c477017e 0x22c644a88571162 0x16aa361c92b0d85 0x184a495c591086e) (w 0x12b445449a78b7a 0x26de2c0842e9153 0x1372257c4af09b9 0x119c25688a91096)))) (q (q (q (w 0x3ec12d8290937b 0x272625684dc938f 0x119c25749cb88ce 0x2d407c8130895f) (w 0x20cc3f983ec939b 0x137436f86dd10ae 0x27462b98290939f 0x194442b880307da)) (q (w 0x274e08081310ca6 0x1a724eac5c10bd5 0x193a0fcc2f903f2 0x11ac4e442f98002) (w 0x1a761d185ea8c9f 0x4d24e4c0f10801 0xa424ebc05101fe 0x20cc40e49d98202))) (q (q (w 0x276e2db85d0903b 0x277611182270be9 0x277e11182270bf1 0x152e33c86ed0a95) (w 0x278609281230011 0x278e11182210529 0x276a4f2c2070ba5 0xbe406849db85c6)) (q (w 0x154061813681a3 0x279e32c870885f3 0x17aa4f4c3c30d6d 0x17da4f5c2870b06) (w 0x10124f6c3150b76 0xc4c19d49ef87ba 0x1444d949f185c6 0x26ce10489e480a3)))))) (q (q (q (q (q (w 0x17d24f2c31d067d 0x1bc42a449f38b76 0x90434049f58d56 0x1aa419d49f7847e) (w 0x27ee4f6887893f3 0xcea1eac3d507d5 0x4da4fec6550d4a 0x20cc2fc49b99372)) (q (w 0x25064a0833e93ff 0x1a8440ec8031039 0xe741ac4a01867e 0x1406e84010806) (w 0x281625d87dc9407 0xacc4c588490361 0x273417c862e9093 0x14fc3c649d793ae))) (q (q (w 0x237646e833a940f 0x282625b84ad0d55 0x282e25b84ad0d6d 0x273e23b80bf139d) (w 0x1002506c9ff0db9 0x17e2507c3dd086e 0xc643884a118e46 0x197e30d865e8e23)) (q (w 0x1382509c47509b9 0x11f426e43c98792 0x4dc3f184de942b 0x10cc2c2852a8fc7) (w 0x1a844018290942f 0x207618d881c9433 0x14ac292823903a9 0x280618d8a009437)))) (q (q (q (w 0xfb24e7c321139d 0x287e26e8a1d90b2 0x197a510c23b0ad1 0x116c2e4469d8d3a) (w 0x28961f280089447 0x5e2513c5b30be5 0x258c424407b80f6 0x86445d48498566)) (q (w 0x16f44b188490bd2 0x2502424c2b30c36 0x162a45dc4bb0642 0xedc2b54a2988b2) (w 0xd9e35683669457 0xa42356c3790269 0xd62516c1010632 0xd2c3f84a2f873e))) (q (q (w 0xd2e40488570a8a 0x1fc608083190305 0x28c618b81bd051d 0x90e17782430681) (w 0x149a25cc4b909bd 0x28d62928a3380f2 0xdba51bc58d0be2 0x109e02383b9084e)) (q (w 0x28e62c8843f0b55 0x20251dc3cb09bd 0x560478091002a 0x16aa51ec0e10505) (w 0x7fc19a4a3f8c42 0x166432043318662 0x111c2c98a3e866b 0x290e24884069483))))) (q (q (q (q (w 0x213a475c03d11d5 0xf40a44a45888e 0x15bc2064a478552 0x137442d840c9493) (w 0x292e1af894290b7 0x10ba526c56f1219 0x216a527c1211156 0xee41b84a51896a)) (q (w 0xf942178a53885a 0x47c0a54a558b22 0x51c01d814c94af 0x296e2c785a894b3) (w 0x2976292801d0a4d 0x143252fc4b509bd 0x20042064a6189fe 0x299627f850a94c7))) (q (q (w 0xf742174a678a86 0x29ae0e9882294d3 0x9742c989771239 0x1b742b78a6292ef) (w 0x75a493c4df124e 0x249426e41d7808a 0x163c27f8a5c924b 0x29b62c689a694c7)) (q (w 0x24ea537c801081d 0x4945344a7181d6 0x12ac1ec885a94e7 0x26cc1a04a7588d2) (w 0x103a53bc2ef1367 0x23842d14a798212 0x29ee40186fe91c3 0x94c53ec2910b46)))) (q (q (q (w 0x2a0627f858a94ff 0x2622541c25304dd 0x942004a8580be 0xfcc0984a8787fe) (w 0x2a2642b83ea87e7 0xa2414182611389 0xcfa546c4051517 0xc6c40f4a8f8632)) (q (w 0x12cc4574a918966 0x2a4e08a8a50915f 0x20fa54ac6ff0b45 0x2384207483f8886) (w 0x2a66175833a952f 0x2a262d18a890e01 0x10ba54dc0c904dd 0x8640d74a9d8b36))) (q (q (w 0x2a862848404953f 0x22ca551c49f0bd9 0x190c1374aa58b7a 0x22ce31088b2954f) (w 0x2aa621683b9085d 0x2aae2c884370859 0x2762556c58d10a1 0x186c53649d984a6)) (q (w 0x2abe220897c94db 0x2ac6200839d0805 0xcea559c3690ffd 0x2ad61758a199432) (w 0x169a55bc2530632 0x235a55cc58d0c3e 0xc6c2fa4abb888e 0x276619389d8957b))))))) (q (q (q (q (q (q (w 0x10b255fc58d0b4d 0x10dc560c429008e 0x1a62561c59107ba 0xc640bf8ac58cce) (w 0x15aa563c101145a 0x14ac29281d1077e 0x10ec487842b1593 0x16441b6852b008a)) (q (w 0x2b2e022842e921f 0xa42566c551035d 0x2b461298acf8636 0x169a569c2bf0b51) (w 0x2abe5578ad58af6 0x183e3078a210c25 0x1a6c4694a218b1a 0x2b660dd88fc95af))) (q (q (w 0x9ba443c1bb110d 0x29f256dc25305d2 0x38c4464a7d8ae2 0x15dc2c08ac095bb) (w 0x2b860b385ea95bf 0x24c22bac2530ae9 0x168a498c36d039a 0xf842004ae38e0e)) (q (w 0x1c0e381834095cb 0x143a573c21d0aad 0x131c4564ae989fe 0x2bb618d833895d7) (w 0x2bbe26485c308c5 0x2bc61da83b70c29 0xe6c1ff85810bcd 0x86c2ab4af3872e)))) (q (q (q (w 0x2bde002812695eb 0x169a57cc3e31581 0xbac2e94afb8c42 0x284634d8a1095fb) (w 0xd5c2f080250511 0xb5c287850d1236 0x17e257fc2bd034a 0xc3c19d484d909a)) (q (w 0x2c0e25a84dc9603 0x220a582c3710851 0x10b2441c0e90872 0x2a7c2854b0787c6) (w 0x7ba584c5850a1e 0x4745234b0b8396 0x2c362cf82ac948f 0x16aa587c61b0b55))) (q (q (w 0x12441ff4b11888a 0x124430e88289627 0x2c5e0e582a8962b 0x52258cc0e90509) (w 0x293a58dc01b004a 0x293e2cf803d007e 0x1a3258ec38909ad 0xae4014468d8b26)) (q (w 0x57c19d4b1f8b26 0x69406a828482bf 0x2c8e15782829643 0x2c9615781a51229) (w 0x20421fec3fd0a1d 0x1cac1494b27818a 0x10b41b68a249653 0x1a4a512c59b0856))))) (q (q (q (q (w 0x8cc2b546938b3e 0x69412f82809657 0x2cbe2ce82a4965b 0x149254bc3d3152d) (w 0x114c1c24b318b2a 0x16744964b33872a 0x2cd622085a6925b 0x18da59bc4ff0dc9)) (q (w 0x269259cc0b90196 0xf8c5754b3b88ea 0x14dc3e54aeb890e 0xcd61958334967b) (w 0x200c084872b0521 0xb341004b3f9002 0x2d062f585e70436 0x3143ac849f0f41))) (q (q (w 0x1ad41374b43817a 0x9b410585d28d6b 0xbd6404889505ea 0x45434c89330fdd) (w 0xdcc1f54b45904e 0x103441e87f286e7 0x20f6261832111c2 0x238623e82f11219)) (q (w 0x4da4fec9fd0261 0x7ba4f3c5a313ce 0x2b8a00bc1a3002e 0x2d1e0988ae38cae) (w 0x1fca41ec1031079 0x73c4654b499066 0xfc61f8840c9197 0x1b4a5a5c1ad06ad)))) (q (q (q (w 0x6a448f4ad795ae 0x162c28e8432969b 0x28e615f8a38969f 0x16a25a8c8fb0be9) (w 0x2c625a9c58d0c3e 0x1382014c0290afa 0xeec1b74b198796 0x1b945abc52716ab)) (q (w 0x2d6e22385ae96b3 0x2d762c982b70b51 0x17aa520c2b91481 0x22041364b5f8932) (w 0xed61da84fa9103 0x120a5b0c3210675 0x16744654b63871e 0x104446883f09197))) (q (q (w 0x2d9626684f891a3 0x2d9e1ee843512f9 0x25da573c3a515cd 0xf7455549778566) (w 0x2c3e2c68b0e9557 0x2bca52ec58f14b9 0x163c54043998732 0x29ce2cf8a7295e7)) (q (w 0xa2590c2bb1641 0x11fc1a54029857e 0x29560038a548697 0x2d3a34ec5bd0d39) (w 0x12cc4934b4f8b36 0x14a42bc852c924f 0x14b61308b208a53 0x1a72501c3e11405)))))) (q (q (q (q (q (w 0x11cc1c2469d8c36 0x16045504b2188ce 0x127c2f585ef13d6 0x28ba550c0ef060a) (w 0x17bc2c08405004e 0x3bc182888b13d6 0x17c02e4b69893e 0x2dae30e88f880bb)) (q (w 0x5625b6c89704e5 0x26740d88177000a 0x16fc246888a933b 0x222e1cf85ee891b) (w 0x2ca640188011651 0x2dbe09888190fdd 0x15cc2e889750f29 0x42409947958ae2))) (q (q (w 0x16f42cc858a96e3 0x28f615d8a3c96e7 0x2dd603381c903dd 0xfaa5bbc35f081d) (w 0x202442b847f130e 0x18a432680cc930f 0x2de61ac8404819b 0x1ed625d84b50f69)) (q (w 0x162a5bdc53d0f89 0x22da300c6010bf6 0x2df608a84c3064e 0x20de2ca88370a5d) (w 0x23e21dac3b509f1 0x45c0664b7f8c36 0x2c8a066c109021e 0xbbc2e84b2384ba)))) (q (q (q (w 0xc9c08a82949703 0x16e425e85f29707 0x40c26183f08be7 0x29f653e85f4970b) (w 0x4d23fdc2550ff5 0xe3c26e4b878206 0x10e43d84b8989be 0x111439c4b8b8e86)) (q (w 0x6ca5c5cb8b086e 0x11143d04b8d8fee 0x18fc4a94b8f8e82 0x7025c8c3210976) (w 0x1b5a5c9c6350cea 0x1b5e5b1867f8cfe 0x5fc0c080350c6d 0x2de063815d016e))) (q (q (w 0x54c0bf80350301 0x2dc5b180b91672 0xe1433c865d0daa 0x137426f8b89075a) (w 0x1a9c42e86a10cc6 0x22a43f585f90676 0xc8425d85f70b76 0x203c15440359722)) (q (w 0x31e27f88f0816f 0xd40aec9f90e45 0x18d433840358642 0x16343cb45bb8336) (w 0x2dfa2fbcb5d0b52 0x163c3e846718b1a 0x4245b746d58b1a 0x27da4fcc0bf11e3))))) (q (q (q (q (w 0x2d8e19d83410622 0x15741928b511241 0x48c21641bd837a 0x222a192c3e50b3e) (w 0x640f5488b873a 0x2f43a74b5183e2 0x1b042b880ac9723 0x87410d81788d83)) (q (w 0x2e5e4c78528972b 0x2e6651283710855 0x9b4137800f0b75 0x2dbe0818b6e8b77) (w 0x2e6e0fd81ff0611 0x14aa4c5c2af1315 0x166c0e68b9d86da 0x12c425586b6973f))) (q (q (w 0x1bf40e1893c9743 0xac449d493d8546 0xcac30c4ba381ca 0x2e9e18c8a18974b) (w 0x1c9254dc2e91535 0x167458b4ba9868a 0x94c0848290962f 0x190c42b897a9757)) (q (w 0x31a4bdc7090e02 0xfc1b74bad8b3a 0x149c0248524975f 0x1fac25f88c49763) (w 0x31409944bf8bea 0xa940eb82a68fd7 0x2ece1ad852883af 0xd5a5dac1090821)))) (q (q (q (w 0x15cc53c4bb7804a 0x1f42864bb98526 0x12cc0848a0080fb 0x12cc54884109403) (w 0x4244e88a789777 0x1bfc40087090d36 0x2efe21d836e977b 0x2f0624883dd150d)) (q (w 0x2f0e16f82e70d05 0x6fc2ad8b391665 0x219c13785cf12b6 0x225440489210bea) (w 0x1a8435188031066 0x16cc18d82530672 0x15f41404bc585d6 0x2b2e0248aca978f))) (q (q (w 0x2eaa5e4c04906e1 0x1ba42fc48c39186 0x42418d8a910e56 0x146c47e4bab8966) (w 0x12cc5488bbb0e56 0x146e084831b1756 0x129a47ec0c51161 0x2eae1ff840301c6)) (q (w 0x1ba25ddc9b90681 0x1fb440f86e98e56 0x25ca5e5c31b0212 0x2f362e6897592ea) (w 0xfba5e7c19504d9 0x8c0d74bd1868e 0x2ed62598bb497a7 0x9b25eac0fb0261)))))))) (q (q (q (q (q (q (q (w 0x11b41ea4bd784aa 0x18cc37643d5868e 0x14c316868697b3 0x18ba5edc24700ae) (w 0x18da0dcc67d0372 0x173a5eec0fd020e 0xdba2dbc5b705ca 0xd0c4534bdf808e)) (q (w 0x2f8e23984e097c3 0x42401980311771 0x70431d86728067 0xc7c18a86808ce7) (w 0x261e1e98986862b 0x21e25dcc1b50529 0x1cac35e43ad875a 0xf225f2c4b5022a))) (q (q (w 0x77449043c988f2 0x32c31741dd8672 0x1f3c55287d097cf 0x4ca5f4c7b90eae) (w 0xf4c1f7840f06ea 0x2fb61ae838497d7 0x65e173819704e5 0x1cbc3a2861d1549)) (q (w 0x2a96399873b0e8e 0x2fbe07082b1113d 0x1c961a4835d0e49 0x9ca5f8c1d30a55) (w 0xab25f9c19105ce 0x11b435b4bf58b32 0x12643aa4bf788fe 0xb945eb4bf98f6e)))) (q (q (q (w 0xc4c18e867c97af 0x17962f2851097f7 0x1c961a283610e49 0x6460c882f304e5) (w 0xbce2ca856516d5 0x1a025fec54f035d 0x12541c64bff862e 0x1c4a601c4871803)) (q (w 0x9b2602c57d04be 0x3143bc4c078ae2 0x301c2e84c098e76 0x158c6008b409817) (w 0x16545b589a70aca 0x103a5b5c61d0b7a 0x30141424c0186c2 0x1d04062877e980b))) (q (q (w 0x1cbc0648732981b 0x45c6004c0f8bb2 0x30460d28ae89803 0x211a609c0f7152d) (w 0x4d260ac61d060e 0xcb45a0404f809e 0x222608e8888865b 0x262a60bc0b90b75)) (q (w 0xcac49e498b834a 0x306610a85ee927b 0x17aa3b7c76f0e69 0x40c3994c1b920e) (w 0x307e1328b16983b 0xc1a610c2050681 0x13fc435852b038e 0x1d7a611c5950932))))) (q (q (q (q (w 0x97458b4c2588ee 0x70611481c0984f 0x2e245ee83a90709 0x12cc06184df1396) (w 0xea616d82008453 0x18da5d4c3491751 0xa1a5eec0b50186 0x22d40634c2985f6)) (q (w 0xce2063c59d166e 0x2d5c29549dd93ba 0x30ae45a852696af 0x30b63af80bf0e8d) (w 0x30be3a980bf0e75 0x102a618c23b1169 0x24cc42e87ef0452 0x40c4aa422987a6))) (q (q (w 0x22bc23b8a1c9867 0x215261ac3d3143b 0x211a42ac5b305e2 0x18845af48478c36) (w 0x203c61886e496bf 0x164c15485870546 0x30de0d0891e9863 0xf4c1f781e31021)) (q (w 0x29e435684e09873 0x2a443f746ad8212 0x24cc5f54c3b8966 0x1a5434c88570cae) (w 0x236618288d8987b 0x80261fc54f0401 0x241c5968909123e 0x7ce0f781f3045a)))) (q (q (q (w 0x1742596c35f1251 0x19c004497592ea 0x28f2621c06d1883 0x311617d820104be) (w 0x28fa623c8ff0a19 0x19c0f84c49888e 0x161c2938b570466 0xc146228a3d038e)) (q (w 0x21644b9419d833a 0xf4c3ac8477115e 0x242c2f0850c90b3 0x6940f94a3d8512) (w 0x31165ee838483e7 0x237a097c12f0da5 0x2fc3aa88b3060a 0x86c47148df815e))) (q (q (w 0x143401288fe91c7 0x15f414288ff8a1e 0x186c4524c4b8af2 0x97c4384c4d8b1a) (w 0xbec438c2830512 0xce0198134989f 0x2402628c1091875 0x312c4524c5386ae)) (q (w 0x29143eb4c55834a 0xaf462a4c578f76 0x1fb447a895098ab 0x277247ac4c106ba) (w 0x14c0994951863e 0x14a262cc10713bb 0x72c6184c5b8ab2 0x317e2b1836e98bb)))))) (q (q (q (q (q (w 0x2faa630c4c11751 0x1a3c40086571142 0x318e3fe86898d12 0x13fc632c1cb16ad) (w 0xb0455d4c678b26 0x2c0658082a69577 0x318e062810918c5 0x203a634c5790a1d)) (q (w 0x72c58b82a30c0a 0x31b6430800898d7 0x2a6a637c0c91869 0x8b40ec4897912e) (w 0x31c61f38af2845b 0x31ce5c482e71189 0x12d45a2c3191689 0x2f665ec854898eb))) (q (q (w 0x2632533c34314cd 0x164c6324897912e 0x20d449a86bc931b 0x24d615b8a5a906b) (w 0x31461cc3471871 0x31de18c880698cb 0x2afe2258abf0e8d 0x316a5abc58f16ad)) (q (w 0x8ac4fd4c7986b6 0x1c840c185f9075e 0xe3c36989330cd2 0xf4c4938a510fde) (w 0xebe19089bd0966 0x6fe0df836512c1 0xd9601a82e7075d 0x54c35086630301)))) (q (q (q (w 0x198e1888bfe875f 0x2dba4b0c4991829 0x31447849fb8986 0x2a6c4d68b2697ff) (w 0x42463b4a9b84a6 0x1a0c17387fc964f 0x2c841888317112a 0x12c440389b10ca6)) (q (w 0xadc62e48078262 0x31763288130982b 0x17aa624c2c11891 0x31243a34c7b860e) (w 0x25846074c498f82 0x296c3dc4c7d9812 0x2d1263fc2c1148a 0x302463e82f30952))) (q (q (w 0x121c5a04b4584d6 0x16f44d38b6b05e6 0x17ac16e81de96d7 0x2d1439d8b6b09c6) (w 0x16f463f873f0b4e 0x9ba0efc6d51892 0xf4c403487f90fe 0x201e0848bff018a)) (q (w 0x246c5ab800306ad 0xa4c0c781b515d2 0x45c0df487590ea 0x21fe43f8840837f) (w 0x16a452d85930f1d 0x18441df89a6968b 0x2d5450d46118b7a 0xd6c0da882297ff))))) (q (q (q (q (w 0x4be0978b769893 0x1ae263ec4870719 0x190c13941918322 0x30f434488748d73) (w 0x31427f840907d2 0x2ff4287487584a6 0x1142954bfd8a16 0x30f62b28526808b)) (q (w 0x14aa63fc2331195 0x15542f64c2b9856 0x320e631877a9903 0x30f2642c9ad04e5) (w 0x30f62ca8201131e 0xeba05bc59d016d 0x196c45d88f70456 0x18d400089f70d02))) (q (q (w 0xb9c16f89bd0226 0x12cc190803506ca 0x605c80cb18de 0x1d5a115c9fb0e79) (w 0x18fa1d7c7b916be 0x83c286463f90d2 0x6d463c465b80fa 0x169c15c844a96bf)) (q (w 0x221a643c5930b52 0x41c630488786be 0x1c941e9840f0816 0x2254400826f04ae) (w 0x11bc09b86530ca2 0x11be2bf807c84af 0x16ae2c982b90b55 0x190219ac5650669)))) (q (q (q (w 0xf1426f45698ad2 0x600087ba8c83 0x179a392c5c1187d 0xc52250c54d0942) (w 0x11bc2f343158d56 0x30fe63a879088df 0x318620483e9190e 0x14ec3e54c7589b2)) (q (w 0x1f8e02f87e2990f 0x1d02644c00317fd 0x2dbe211844716de 0x108a645c39b0df5) (w 0x323e6068c8d888e 0xbcc2b18c031681 0x2dbc2548b7f14da 0x1f5c3dd85bd191e))) (q (q (w 0x17ba536c58f18ea 0x1c9618385eb0e4a 0xc222b4c6110ad1 0x29b46434611859a) (w 0x322c2f34a6d8ed6 0x2dfe63087ba96df 0x2ff2115c53f0455 0xdbc0018c6186ae)) (q (w 0x11bc41185670a9a 0x1c940fd81cf1196 0x8ac27f8a5b0586 0x1264536840907d2) (w 0x8ae5bf8c8d16fe 0x20aa237c05f1775 0x194c42b88b104ae 0x1d04174805f026e))))))) (q (q (q (q (q (q (w 0x318212bc4470eb2 0x306448f482b800a 0x95c21148b18a9e 0x8ae5bf8a6d0456) (w 0x1f8412981bb15ad 0x144212bc7cb0f22 0x8ac6434ad7842a 0x2dfe53680010457)) (q (w 0x2dfc6468c0d0455 0x12640c389849777 0x111c520875904ae 0x3245bf8bbb181a) (w 0x1dac53683d30456 0x64c1a480128457 0x192c31a807500b2 0x17e434084731066))) (q (q (w 0xb7c50f8245047e 0xc84089810d05ce 0x156401a83651176 0x1f1463784b314c6) (w 0x321c3dd83d30a7e 0x8ac4da86210002 0x2cfc32840018ed6 0x6000877e8027)) (q (w 0x232a02cc4990e49 0x18fc4a940758aca 0x44e00087d2821b 0x2ae055845f07cd) (w 0x64e131892d05b6 0x2e8a115c36b0a55 0x10d45e0424584ba 0xb6e15a888884af)))) (q (q (q (w 0x2dd21a4c2af184d 0x16645d2445f856a 0x18fe2cd8a168b33 0x1e52325c2b718d5) (w 0x40463b47958902 0x26162ca8b6a9113 0x28ba43dc30510f5 0x10142848a8d0006)) (q (w 0xa0c2c185ed0b12 0xc140778289093e 0x188422085ae936b 0x285e5508b688b5f) (w 0x29424c2c61d1309 0x268409c4a518206 0x26c2536c0010b96 0xbcc5a04a8d88ca))) (q (q (w 0x26c42548465134e 0x16f41e9810913f2 0x26c615f8a4485e7 0x17ac12f8a290719) (w 0x163c48382010d3a 0x2d024fcc61b0b7a 0x17c5b84a29951a 0xfa44598948951b)) (q (w 0x10241be49498b1e 0x1d62550c58f06fb 0x14fc39e42f385e6 0x25245508a0705e6) (w 0x186c2de858f0812 0x25264008be485e7 0xfbc36486bf0d36 0x1f143c887bb068e))))) (q (q (q (q (w 0xf4c17982bf148a 0x158c2b289f885e7 0xbcc27f8b4d146e 0x1a7463e42f38fae) (w 0x1daa4fcc90710d6 0xbce0008a6d05e6 0x258c195854f0cbd 0x186c36781d71092)) (q (w 0x75e12e85930566 0x1b3e3e8853b0ee1 0x75e179800103ae 0x38618280e110e5) (w 0x19c44d3823b1451 0x16341e988f10952 0x19c6084861b0b7a 0x19444d388030e35))) (q (q (w 0x42447881310952 0x17c081812e8e37 0x233c451412f87a6 0x19c4135878f025e) (w 0x19c615f88a2825f 0x26c43db478f8e7e 0x14ec3c748738e7a 0x1cc2097c6cf025e)) (q (w 0x1d8c1af89290ce2 0x75c367812f0ed2 0x4e2097c00105e6 0x21643dd41d78c42) (w 0x1eec50e875885e7 0x235c2258bef07a6 0x292a338c40907d2 0x1d643e584b308ee)))) (q (q (q (w 0x1d045f783d30f76 0x27ec13588cf0ce2 0x75e0eb86718f22 0x18840eb8b5b0e69) (w 0x27ec13588cf0ce2 0xbce17987c483af 0x2d6a0ebc13f03ad 0x75c0974671857e)) (q (w 0x22243bc412f8002 0x1b3e593878483af 0x186c3c288070f81 0x163428c871a8ec7) (w 0x24a440387850efa 0x21da0ebc76303ae 0x18842fb45198896 0x1e4415b88770896))) (q (q (w 0x1c6e096840907d2 0x108c403861b0f09 0xfa426c844b03ae 0x1eda3b1c12d0812) (w 0x21aa3b4c77918ca 0x320c54d82dd17f2 0x1da63b487c90ef6 0x4243bc887503ad)) (q (w 0x21fc1d741d78ec6 0x2a6c43a868905ba 0x1dfc084825318c6 0x75c31086cf0b7a) (w 0x1c6c61c87630ed2 0xb0415b873483af 0x1a2645187d6875f 0x1b3e60a811d18cd)))))) (q (q (q (q (q (w 0x20d238dc3af0d11 0x2afc26c81df06be 0x1d1c399861b04a6 0x1a2420483e90582) (w 0x75e09781d70e36 0x112a0efc05b026d 0x21dc3c8471b8c42 0x12cc07b87ee8e67)) (q (w 0x1f2c3c887bb182a 0x1afc5a288010c42 0x17c41e98bd10a66 0xfbc1bd8a5e8ec7) (w 0x1b3440088570dba 0x12cc36787cb0fc2 0x17c41e984090f76 0x1024399844b0f8a))) (q (q (w 0xfa44fd83af0ec6 0x2d7439a437b8f22 0x1ccc1bd8621088e 0x30fc3dd437b93f6) (w 0xdec145877f075f 0x2d6a1bdc12f03ae 0x18843a086cf8582 0x4bc0eb89fb06f6)) (q (w 0x16b40a0871a83af 0x69462a8c4b147a 0x1d620a0c2bd03e6 0x152c283818f11b2) (w 0x19ec37a856103ea 0xddc2b684db08e6 0x22a443385f906ba 0x172c2598c35122e)))) (q (q (q (w 0x1b143758833068e 0xc6c29988570dbe 0xf4c5e886bf1002 0x1d8c61c87410f76) (w 0x1f1462682bd0fae 0xdde1f484090282 0x1d8c2998c390e7d 0x1cf459687c286f7)) (q (w 0x1b3c52d837b0f1a 0x1f5c1bb86210272 0x75c62682bd0282 0x4be20483e9025e) (w 0x1f4a0ebc39d0bcd 0x43419d412f825e 0xdde47685f8821b 0x2bc44f80bf0eb1))) (q (q (w 0x12cc23b885a86f7 0xf4c1bd87470e5e 0x3dc61780af113e 0x136e09f874686f7) (w 0x141e3e0813f0f15 0xacc44f837b0665 0x1f5a1bdc0af0b26 0x1d043c881091876)) (q (w 0x41bd850706f6 0x22bc3ac437b825e 0x1f5c20688010dba 0x2fbc1e984090f6a) (w 0x2bc2c9833301ee 0x1b2c3db45078572 0x2412284c30642 0x47428387c10ea6))))) (q (q (q (q (w 0x2fbc19980f70232 0x164c09780af0002 0x1e421bdc37b0572 0x1f4c1bd87d7027e) (w 0x1d5429a875686f7 0x16341be4507817e 0x1c4a1bec37b0c36 0xdf22a5c61b0b1a)) (q (w 0x186c2c6811315a6 0x1b2a089c7d306f6 0x158c51b437b822a 0x237c39e437d89fe) (w 0x1c1441881b08ac3 0xacc12e89970666 0x4bc05784090b26 0x8644ce456d8002))) (q (q (w 0x12342f789eb0b82 0x188424c88b3060a 0x19ec2b6876e8cf7 0x4bc05781130002) (w 0x5243f381b08adb 0x15f435d82850e0a 0xafc2238a41147e 0x1aee05f87c68363)) (q (w 0x1b1639880bf0e91 0x130c08a86bb12cd 0x10240d886c50636 0x15b461680af0cf6) (w 0x2bc204867b0362 0x15b60008113025e 0x160c14182b30f21 0x1dba159c8b3060a)))) (q (q (q (w 0x188405782b30272 0xe342b38a348567 0x149c0da874a8cf7 0xc6c02f838d0ace) (w 0x123464381090cf6 0x188445985770afe 0x19ec09f87708cf7 0x17bc2a6805909b6)) (q (w 0x136e3108499060a 0xacc26d813f1859 0x15b40008113025e 0x408986210ce2) (w 0x16f445986ba827f 0x12a418c837a8567 0xacc4398aa5130a 0x17c413584d90b96))) (q (q (w 0x141c29f88728567 0x1b14424876f0566 0x136405784090362 0x27e20d8c5bd1166) (w 0x13fc1be8a370aca 0x2fa405f873e8567 0x172c362853b0566 0x16f445985f109b2)) (q (w 0x4fc4d886210362 0x1f4c089812f0002 0x200432a80328003 0xce35086a51006) (w 0xc6c2ae8a111461 0x4fe606812e8227 0x409f82c10d11 0x305407b83648363)))))))))) (q (q (q (w 0x17c43c887bb0f96 0x17e2159c1b10002 0xd425789ed18e6 0x24cc36e87210642) (w 0x1eec25989171002 0x6c41e982b306be 0x6c414583ae8363 0x188436741b18efe)) (q (w 0x4fe000813f0362 0x6c63a08c510f75 0x10241f4844b0e65 0x6c43eb42b38002) (w 0x10241f4844b161e 0xacc000813f057a 0x2364070819c8363 0x5043eb82f30f96))) (q (q (w 0xaf462683e90812 0x386000813f0362 0x50407085330f89 0x409f83e90812) (w 0x1cfc05f875681c3 0x50429985608283 0x1b3c45285771166 0x296c1f48c55025e)) (w 0x4fc15e80e10c42 0x18002 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139547602976170069),(9,10367493555622657843225),(10,515044718053547161499015979150),(11,6789217063577542893701),(14,1121523314164293729),(20,1121513417351659673),(25,11843201538727361036295),(26,69825498415157),(32,13825794191),(34,9076838540037124710535),(39,1261021641035620359),(40,1261038134985170951),(44,9445872502354197463197),(46,83572547723273),(49,9150274186628532469809),(52,62870046267194771252543621),(58,1148544913941913775),(60,1121523314164293758),(61,66498484090639526938181777),(62,8707894651362471149736),(65,4422080338314117699579800034803847),(84,100067639189659),(85,117661972979867),(86,562996686222671901),(91,8781690611767021191318),(99,9371986446864738533545),(102,26296165952668867930267652),(104,25389360799403214108672004),(105,707149264137011332),(134,4685896367176086364180),(137,4685936917164583174191),(156,140754199961781),(161,170427993727014),(162,136903762042976),(170,279256165802983460),(174,25703202876),(175,1441203012210237461),(177,227806659927749087301724176396),(178,102265387180181),(181,562984041838952484),(185,3579091739247999762454),(190,136901614051380),(200,762589200042650528713487319046),(201,5071174397523272421231499501068471),(203,1387164214124453908),(213,572025878327296055),(220,143617668984422448746939432964),(222,4686022490505305563183),(223,3800421137435417001991),(224,10847144917140509089798),(235,9445872513899808006341),(238,792375319181330021054232731685),(239,153933305774097),(240,11843025890646184722440),(241,2793753),(242,436899747228860438),(243,210015244730455),(249,9335083926778918805640),(252,37478951172067865758367772),(276,1062190940680720776838831611925),(277,9076838540037728813191),(278,1035927981732978822),(283,270242367599198216),(289,175930249420817),(290,1031424932129742981),(295,105015240130704),(299,1139534415213011077),(336,1121531561441042585),(337,855785096552431766),(341,3579091736498750930966),(363,136903627808952),(364,1108009767241474203),(365,855784545856987271),(378,15385147558008279416877),(380,1261054627659587589),(381,103915996954781),(385,9445872477612233072813),(387,139100905914525),(389,1135011022027194523),(390,1135011021691650204),(394,4685878361574743728172),(402,999917878961954963),(405,140200551833772),(406,77380661434362018496241847),(408,17047216310),(409,76775866172376166591283348),(410,77380661434351570652618924),(411,391843407708160029),(414,187470893776944),(420,1040432131384615062),(421,1878069770868924493),(423,279253416688271382),(426,1121531561642467481),(433,12618036870511105556559),(435,15053002578593220976646),(441,1531274456545771591),(443,945860547475350475112071094334),(446,1148554809681158351),(447,3726679202636423700500),(450,224306412503116),(460,9445872495206566863053),(468,75564874335436931207626906),(470,33551012273072582468943916),(474,9445746396616225054880),(484,1585335794821341201),(490,1531292599561445461),(491,3136320334185749331972),(504,115465033918161135642271766),(505,3394583752915957235732),(510,8449626718586067517589),(523,12544222866021097775172),(529,140754200355032),(531,14966907031),(533,999917878962077846),(536,1387154318519672857),(559,824251651548455047),(560,68723168157734),(567,270242368672964628),(580,139103053717710),(582,1153060607526084765),(592,9445872513899338244253),(593,1031448573240713380),(599,193520556793941),(604,193520556703823),(607,7748194943148349920961368431214636),(638,218259904036963),(652,75263897376242568776720536),(653,38387896242242555199545369),(656,1121531562246447257),(660,130857387475110),(662,1031423831812808851),(664,15436030053),(677,9408979025201693409462),(692,77380661434359820144066734),(698,15385134050509878386741),(716,9408965508355497320620),(725,1153058408301519001),(727,1139547610023633080),(731,1711436585125765173),(733,6247229764068414440926157362839558),(748,810733700538114069),(754,76473007717346079250292900),(761,1720444884026613847),(763,9445854463212917866550),(766,1157563659545469103),(767,175930249486384),(768,9482775003198496850098),(775,77380661420849021262217422),(776,860291444757594268),(778,1153061708313116862),(779,1720444885033214014),(788,213856219611140),(789,170430141227046),(790,216055242866692),(791,218254266122244),(792,761192459464155270),(793,213858904293420),(794,222652312633348),(795,224851335888900),(796,7748447747163028619411),(797,216057927548972),(798,175925887311889),(799,8523395679381877997718),(800,1585320401457242129),(801,3547445),(802,9224480046622218576019),(805,77682892871240829436764310),(807,1585336894333083677),(810,3449113),(811,3514649),(812,3547417),(813,8707894651362471190696),(814,3350811),(815,1148557009912430780),(816,3547421),(817,222105577119788),(819,3514655),(820,3547423),(821,972895731307806868),(822,3219749),(823,3252517),(825,30829748429675369062522886),(827,141304358969440),(828,213861052039244),(830,217707194990636),(831,191870819483724),(832,222105241501740),(833,224854020571180),(836,139104932528254),(837,153942902382614),(838,136903694672025),(840,2140029502323630850052),(841,136903627563161),(843,1860056471401062438),(845,3547447),(846,1148557009912176828),(847,8523251547150365327510),(852,3547457),(853,222657145061452),(854,7140255016100645645090805313363993),(856,3449161),(857,138548934582325),(858,762589200042650530362150666244),(859,217709342736460),(860,1950091627557322772),(862,170430141227058),(864,562997787881807901),(865,4612100396326377136148),(867,4686035998007800537158),(871,1153058408905384089),(872,9664077865),(874,136905774579814),(875,307037240588872628475169177628),(877,1040455772025577638),(881,968391031027835033),(882,1040455772025577641),(884,115767265224433358701256726),(891,9445872513899875238061),(892,7969822190145161576581),(893,9445872513899271258316),(894,9408668240540568223894),(897,8120664112),(898,828761849185280148),(901,8120680508),(902,69827108970525),(904,30239120105480),(905,77380661434359819607163062),(910,17047142463),(914,9445872502353861918877),(915,92368640614409),(917,1540282755446104086),(944,571987391796158472),(954,12544348967910376710169),(961,170430141227061),(970,4612068857384486019092),(1007,21475328055),(1008,1540287703718486098),(1009,3579091732647842619412),(1010,3579091739243838603272),(1012,1878069772278399068),(1013,10330559516384411435016),(1014,1720444885033271351),(1016,1288081174165659662),(1017,1720444882952806462),(1018,3468379737509561810952),(1019,17047216301),(1020,828759099466383400),(1021,11363577188362718978073),(1022,11363577188362450542617),(1023,9408812373322977894598),(1024,3383639),(1025,3383607),(1026,2547993),(1028,3416445),(1029,3121505),(1030,7564052382712138514580),(1031,130857387319462),(1032,1261055728110739476),(1033,71636714075510014758789289),(1034,1153061708313116883),(1035,66498963579883003948712076),(1036,2810137),(1037,1265563178176757782),(1038,1860056471401062422),(1039,12655038443398636167190),(1040,959353042293014660),(1041,1121523316177813670),(1042,1396149973036736534),(1043,1396163717401862197),(1044,1153061709319864540),(1045,626466879220458553219195666579),(1046,9408839395470833500310),(1047,99516071190662),(1048,117657945956485),(1049,3383679),(1051,77077544414117043620905126),(1052,1148557009912430812),(1053,1153060609405583580),(1054,69827109249049),(1055,8302025742199402438809),(1056,3800443658184345960468),(1057,74357239914028594649227462),(1058,4095636601008770613294),(1059,1148557009912299708),(1061,3137889),(1062,4685968444013859700798),(1063,1148554809278398648),(1064,1148557009912512728),(1065,3121461),(1066,4686035991410394767380),(1067,3416405),(1069,3579091739247999860758),(1070,3514721),(1071,23689936956),(1072,9076694401758298259591),(1073,169878707732528),(1074,3449173),(1076,3137857),(1077,1148557008301686972),(1078,170436516831285),(1079,6825997952935096811548),(1080,6936804533563708219540),(1083,136903694672041),(1084,3320765255823988736044),(1085,1139511872942481555),(1086,117110136283270),(1088,544968543817842724),(1089,990910129817165977),(1090,170436517593175),(1091,4685936918815998140457),(1092,46732935602201),(1093,1153060606586691772),(1094,9335025395928627650708),(1095,1711436586065690677),(1096,833250047327371304),(1097,105015844151461),(1098,3416373),(1099,4612068869479248314397),(1100,25692699239112873404039188),(1101,3579051200253008257044),(1102,1071983718196240553),(1104,3514709),(1105,140204713124024),(1106,1153058410314768553),(1107,544983389372448788),(1108,1720444883154198590),(1109,950360688727212182),(1110,9335052421375286984858),(1112,9445872502354264948909),(1114,139654017376430),(1115,115465033918152339079282710),(1116,118207768879236),(1117,69826371133488),(1118,7932928714643804045462),(1119,100615582834820),(1120,154487894016080),(1121,3210012724991399206937),(1122,38387490413869084560539692),(1123,117108257235078),(1124,21476286524),(1125,1071983720276615343),(1126,572025877991956535),(1128,63477573991950504935607605853692813334),(1129,1396185707164614694),(1130,27649359932),(1131,136904701575352),(1133,2810165),(1134,563017030878871612),(1136,563017030140936221),(1137,138554371514557),(1138,9076816018191838306482),(1139,1540284404713799750),(1140,83023128215684),(1141,1108012517093875847),(1143,14362140743),(1145,3449175),(1146,4686035992510108131383),(1147,21475876912),(1148,9445881522749001547998),(1149,3137847),(1150,15384967400829514850329),(1151,1031448573710205077),(1152,1135033015347019972),(1153,9298226478423836270728),(1154,5213205735017699780030608983892137),(1155,139100905971886),(1156,1022420481855627428),(1157,1022418282630906004),(1158,4612235510914550038588),(1159,9187519004481194483847),(1160,9298190461723391656069),(1161,1387141674270367780),(1162,828762948898160788),(1163,12618144956902162448454),(1164,99517816225964),(1165,1139536614974398628),(1166,1121500773102297238),(1167,1139536614974136484),(1168,1396149973036736550),(1169,140754200223957),(1170,4686022487209388245054),(1171,572010484829126678),(1173,1153058408234655928),(1174,9224412492627606724791),(1175,153937466564628),(1176,1040457422433755271),(1177,3514711),(1178,1153058409308151977),(1179,226505905651804),(1180,12214525975),(1181,8449437547608159715461),(1182,9408668240540165546134),(1183,117112149426308),(1184,572017632124321840),(1185,3579091739247999860806),(1186,1396185707164639270),(1187,9335160511064878760114),(1188,1860157076916592695),(1189,436900847075967036),(1190,8523251547150365401238),(1191,1387177408264028180),(1192,14094753694022032130095),(1193,279256165802983444),(1194,572025877991931926),(1195,97318457376933),(1196,563000536660877337),(1197,1711437685778513980),(1198,3394583752915957219336),(1199,140204578291884),(1200,1148557008301310109),(1202,860285939145416724),(1204,27917795388),(1205,1031448573777313925),(1206,896308691333734425),(1207,1531279404817883156),(1208,1265580222016356412),(1209,1531279404817883218),(1210,37783433323425292444385340),(1211,1121500773102297223),(1212,114860497212360430753120276),(1213,13909259409475521249300),(1214,9335065929974743187604),(1215,193522570109020),(1216,1867944),(1217,1144052860663316653),(1218,1148557008704381150),(1219,15385147574503235821645),(1220,3579051193653321211912),(1221,1031427681043259561),(1222,75264155684703895750516870),(1223,1040433780048076967),(1224,1108016365720871110),(1225,210015244755031),(1226,8120680496),(1227,1121496924677243028),(1228,563003285439946777),(1229,141304358969468),(1231,1867817),(1232,141303955308668),(1233,1711436584052219964),(1234,15385147558010427047996),(1236,1531332181376016466),(1237,1031448573240516772),(1238,2531609),(1239,851279296895164548),(1241,14020966716625669029933),(1242,1139527816062607517),(1243,9261373529272213880982),(1244,176473294143496),(1245,279249566853939220),(1246,572010485097603134),(1247,1540278906014556182),(1248,153934379556886),(1249,6715430092779323318406),(1250,108312969494662),(1251,1396149973036507155),(1252,8117540287063797440645),(1253,1585336894333083733),(1254,153937332346899),(1255,4685909895568832045081),(1256,1396161518378606614),(1257,3394583749619435642900),(1258,1153060607593251003),(1259,1788082989398564889),(1260,1396185707164639257),(1261,208915598639163),(1262,1261021641035644935),(1263,1720444882952527919),(1264,118209782145156),(1265,1396146124343336982),(1266,21475229743),(1267,66522131365896),(1268,1783478784793124940),(1270,210015244501051),(1271,990910129817288852),(1272,21475860539),(1273,1720444884026376251),(1274,4021840617514677665836),(1275,222105241526313),(1278,279256163923705876),(1279,1860056472475123774),(1280,4685909891718528237593),(1281,1026939476591943827),(1282,1144052852139499615),(1284,1824027674583752780),(1285,1783495277937418316),(1286,1589840494832894014),(1287,1121517267924459668),(1289,1585335794821480533),(1290,1585335794821480477),(1291,1153060607123431581),(1292,279256165937201174),(1293,74357461319984127709347974),(1295,3579091739247865643028),(1296,77380661420850670529659086),(1297,1144052860663341242),(1298,8523395679932774531204),(1299,1720444885033402462),(1301,139654017458350),(1302,170427993702425),(1303,130307430326404),(1304,1396172513025081391),(1305,75264709141078651300274302),(1307,1148554810150936802),(1308,1153058408234393753),(1309,193520556818449),(1312,1139547610023387289),(1313,9335065929974743072916),(1315,609131788111892360949530787975),(1316,1540298698834763798),(1318,4612122919274464043068),(1319,65289927187904617560219783),(1320,436899747228958745),(1321,609136020532996765652402487430),(1322,9187514495383337353363),(1323,65289927187891973176492167),(1324,7969822190145161560199),(1325,140754200355000),(1326,1121527164602957921),(1328,129757876101284),(1329,1121527164602982497),(1330,129757876101316),(1331,127008961830981),(1332,9076770979996407218326),(1333,9187519006128649724039),(1335,1860034480363323414),(1336,8449437547608159789189),(1337,7969961830873688367239),(1338,563003285842878486),(1339,1711543788650594349),(1340,12617964804669589348377),(1341,3088695),(1342,115457101791187840623108118),(1343,544969643463712790),(1344,9224480049372071608498),(1345,1387141674270367764),(1346,3579051193654126551065),(1347,990910679573217413),(1348,544986138151632964),(1349,7268863942938726662278),(1350,10330568524684251570196),(1351,21475287088),(1352,12655038445049581330454),(1353,436899747228958775),(1354,3375225),(1355,544983389372465174),(1356,175930249560117),(1358,8523368657784919343254),(1359,1067452079008948356),(1361,9335178530960543547549),(1363,1950091627557437460),(1364,9076770979996205965462),(1365,1121518367436087446),(1366,140204713124056),(1367,77380587629357580984950932),(1368,972894631594926228),(1369,9408879927867479834831),(1370,4611965271844411818006),(1371,68723168157718),(1372,140204444491992),(1373,1121523315909140633),(1374,1720444884832075831),(1376,9076798002144061571207),(1377,1121518367436087431),(1378,2547999),(1379,423368604898246681),(1380,76775866384068991396659335),(1381,9076770979996205637767),(1382,71637304344289428509073540),(1383,1396185707164614678),(1384,1396185707164639254),(1386,140754200232147),(1387,8707894651363545030829),(1388,314473646016437487651898409001),(1389,1387138925356883988),(1390,9335025395928627650713),(1391,1130525566757953671),(1392,77380587633858428141805723),(1393,2302073),(1394,990910679572709523),(1395,16913375373),(1396,127008962543780),(1397,1139534415481462938),(1398,1441221703773904944),(1399,9408852908469007302810),(1400,1153061706366836926),(1401,9224493560170953719986),(1402,138554371571901),(1403,819738705199677573),(1404,9076798003793396162695),(1405,1139547611433017560),(1406,1711436585126035509),(1407,636377653938286083874718392489),(1408,96723142196017547772608572),(1409,193520556802135),(1410,609136020754362200886062203014),(1411,9076798003793396162710),(1412,8449559153044570308740),(1413,8523224525001905701000),(1414,7932955736241568268438),(1415,1148557009912266936),(1416,9445854497300731592857),(1417,9335065929974743187652),(1418,1148557009039925461),(1419,8523224525002509721750),(1420,193520556802065),(1421,7969880750134456926341),(1422,1144037465621381325),(1423,136903493345433),(1424,1837521980522930254),(1425,846777347407683732),(1426,1031424932129874068),(1428,15237433991081509568534),(1429,139654017433777),(1431,8523251547150365376678),(1432,1148548762367180998),(1433,1837528577726980174),(1434,1153058410315129045),(1435,1040457421293019305),(1436,1842018980395655174),(1437,15385147560759206117436),(1438,1884281),(1440,9445872513898734149806),(1441,1139532205316579349),(1443,66522131382292),(1444,1860056471401291838),(1445,8449563661043385147557),(1446,1139536614974202029),(1447,619042261483807790925434208406),(1448,828759099802173573),(1449,140204444491960),(1450,131406002446470),(1451,9187519004480455884934),(1452,609136323133382032338839715974),(1454,140754199961769),(1455,127001042673703),(1456,21475876924),(1457,1819630175345106985),(1458,77380661308244735987212448),(1459,1139534415213011092),(1462,1535760461839237140),(1463,9445872513899271258321),(1465,9408979012556504359090),(1467,1540287703248683030),(1468,68916889244808478203216004),(1469,1867897),(1470,1720563082667417655),(1472,1711436586065559597),(1473,1396185709312139302),(1474,14094852773213029195801),(1475,153937466564616),(1476,193520556818509),(1477,977398225181523992),(1478,9371972915174934093956),(1479,136903760969752),(1480,7822122094977765023765),(1481,30829305680793252013326340),(1482,8744747577974843482260),(1483,8781690619463803961513),(1484,67103352950438941372235908),(1485,103915929854108),(1486,9076838540038265684103),(1487,1040455773166313607),(1488,1783478785128718412),(1491,32989040230422),(1492,3320796782121629925382),(1493,5111721883152247919017177722159257),(1494,1071983720276615337),(1495,117661570228361),(1496,1108016365720846471),(1497,130857387212871),(1498,103367843486942513972305945),(1499,116561924366485),(1500,1396207697866973206),(1502,13909236883231651323929),(1503,9187491977934352736390),(1505,224854221955118),(1506,38388006922700398239588400),(1507,1112492474403037348),(1508,126457663250599),(1509,4686035996358532849689),(1510,37783433354955438108090450),(1511,11363649245956354228265),(1512,1531279404348096532),(1513,810742502202318997),(1514,1261038133911388179),(1515,1387177408666705956),(1516,4021840609816753848364),(1517,121332028120386471392262094857),(1518,1842018978516606982),(1519,117661570228375),(1520,887275652884635668),(1521,1585320400853270605),(1522,1540401503373287479),(1523,14647097629632178044934),(1525,846853755896435892686703214612),(1526,1837518131829506119),(1528,9076838540037124972679),(1529,1387137825308483604),(1530,9408695262138332397718),(1531,1783494178157273166),(1532,9335079443514820132892),(1533,26575626284),(1534,76473007717332334281031812),(1535,609138741169542762573115752582),(1536,1540278906819895303),(1537,139103322218702),(1538,5192928284427612446227116366004372),(1539,1387176309222187044),(1540,8264952076524132671509),(1541,114859316620739711664037924),(1542,98966247743509),(1543,810733705034899477),(1544,1040457421158785193),(1545,680110070025592902),(1547,51177306289147568795227908702914912262),(1549,9445872513898734067886),(1550,810731501649297431),(1551,8523224525001905586323),(1552,175925887344677),(1553,631425893117061775570681274525),(1554,9371648620262064889941),(1556,6678523091085048389780),(1557,9372054001961546399910),(1560,628948804112468715316786282646),(1561,572025877991931929),(1563,1139536614974136489),(1566,9408879933363091505321),(1568,761192459464155268),(1569,92919001399433),(1570,27203967239144241109311494),(1571,8449626715836214706308),(1572,1121523316176773159),(1573,9113723013287768400036),(1574,1148557009911980201),(1575,6789217066326523355284),(1576,4685909891720541560857),(1577,9298190461723324547204),(1579,1121497472553697376),(1580,1261055726097432583),(1581,127006881923183),(1582,226501073223700),(1583,9408915964910768808070),(1584,626466879220458553219195666564),(1588,135805055565988),(1589,77682892790150197620842646),(1590,74356280539203979342659716),(1592,5071218964876397398796687138766994),(1596,127004733988935),(1597,9445872513898734010525),(1599,1040457420286337199),(1600,76473782489603825087250604),(1602,1265544484197007380),(1603,1884201),(1604,609138741169542762573115752581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715444,get4 s2715444 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715444 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a070c90710e1 0x9040fc40018002 0x4fe2a0876a825f 0x304c34f41418002) (w 0x232c295823b06b6 0x67627f859d039e 0xc8426183770815 0x7e615a893c8363)) (q (w 0x200438486590d59 0x168c383885d0dfe 0xdd448b42b387a6 0x1bfc32c8801026e) (w 0xf4c2d188a70e12 0x241c4ea820085e7 0xdd629887c486cb 0x30f21bbc57f0bd5))) (q (q (w 0xcac597858704c6 0x2dec000437b8396 0x136e11d80c6875f 0x168c37f880111cd) (w 0x2cdc1ad800107a6 0x459e83af0282 0x1cec0818bea8a0f 0x215c38486590a0e)) (q (w 0x168c37f88010e02 0x31a283cc0d0002 0x13fc61b819d06f6 0x50415a83af0002) (w 0x42838b3d018f 0x7dc16f85ba833b 0x141e5f2879086f7 0x1bfc40087090d36)))) (q (q (q (w 0x40ce85318b46 0x15843c1878a8ac3 0x168c384869b0efe 0xab20cec001033a) (w 0xb74128886b09b6 0x2ba40c7827304e2 0x229c1f6834308ca 0x72c2ce8bad07a6)) (q (w 0x2cdc1ad8a9701ee 0x1c2432183af0282 0x42d1870110ae 0x26140d8874684e3) (w 0x13fc0ce8271018a 0x102c25488330b3a 0x31c2d186ff1002 0xebc0a08b3706b6))) (q (q (w 0x2a5c60e800107a6 0x459b80c706b6 0x24ba063c3af0282 0x6762d187090cb2) (w 0x31e00080c71679 0x168c384869b1109 0x31e00080c70363 0x31c0008be11821)) (q (w 0x2cf4138c141075e 0x141c3dd45618002 0x1bfc40087090d36 0x15840578b250b46) (w 0xebc06381410002 0x2bc59287908a0f 0x1f5c1288ace8ac3 0xd6c1828c23050e))))) (q (q (q (q (w 0x42405f8a790eb2 0x2bc0d283d30e82 0x5041d780c70ac2 0x1c2434d86ff1002) (w 0x428382710b46 0xaec62181f284e3 0xebc0a082710a5a 0x60008b3d018e)) (q (w 0x206a063c3210219 0x4c2086c92f0206 0x3f61ed80fd1036 0x65c13981990d69) (w 0x65e3108b348283 0x6663e987a10f76 0x17e45c483c30629 0x20cc25985f30fc6))) (q (q (w 0x4dc32c86e70ca2 0x8fc43c427180be 0x804235846f0596 0x17ac458875905ba) (w 0x2e241e184650e4a 0x1d425a87e309ba 0x9c44d087d70b7a 0x196444a86e717e6)) (q (w 0x1e4402f81370ca6 0x298c2ac84ff0b96 0x26042c780010332 0x1d043bf876b0fa6) (w 0x36c1f0888c8333 0x25ac011840684e3 0x1bdc41442cb86a6 0x6740cc43158b7a)))) (q (q (q (w 0xd3428841998e82 0x130c52443af8a9a 0x14643d143db83ce 0x30c2235c0010812) (w 0x11be0e582b70c96 0x4c432c86e71605 0x2342283c4650206 0x4c432888011066)) (q (w 0x16f40818b5d0fb6 0x16741bb85eb096a 0x11c37243778396 0x8640d94519931a) (w 0x26ea2b0c1eb16a2 0xa941878561047a 0x15fc2c384ff0bda 0xadc23780f70a32))) (q (q (w 0x1f4c0e5859d0812 0xdde0cc850706ee 0x141e13785730219 0x8bc100456d896a) (w 0x161c59782cd0ae7 0x11bc0f585190422 0x15b22ddc1cb056e 0x24ba1bbc37705ba)) (q (w 0xdde1bb868f0cae 0xcfc551823d0ac1 0x195c17486a70ea6 0x6cc2dd813113fa) (w 0xa9418788310fee 0x3dc2bf858709fe 0x2d744518c310a32 0x11ac1bb87bd056e)))))) (q (q (q (q (q (w 0x6640e5859d0812 0x2d721bbc7910efe 0x2254283446b8c42 0x2d62283c1310ca6) (w 0x1f6a2b0c1cb0b3a 0x17ac43585b103ce 0x15b600087a30922 0x16f430984a90a0d)) (q (w 0x2d844fe87db061e 0x20cc353856d05ba 0x40c49786510cae 0x15b623587810b3a) (w 0x24bc0868b490ca1 0x18743ed83210986 0x65a086c46b0ada 0x1e4c3c3846b8b1e))) (q (q (w 0x6640008377021a 0x13fc0d3896a821b 0x4360ce810c8333 0xcd21bbc4db1759) (w 0x124430e8961062a 0xb84176868089b7 0x436086874085c3 0xbb619582630559)) (q (w 0x2ef22b6c25504dd 0x29f42d185591766 0x200c5dc81091066 0x2d7c1f845b18212) (w 0x1af22ddcbb51652 0x94c49786511006 0xb9c61082728be7 0x4362f9810c8ce3)))) (q (q (q (w 0x42440088330b75 0xc6446145bb8966 0x436086877e8be7 0x1d0233dc9a10b51) (w 0x127c63d410d821a 0x149c1dd838c8d5b 0x10144c7834d0a56 0x15dc2c085c10b7e)) (q (w 0xd341c646bb89fe 0x14c1b087f48d7b 0x1b2e41e87d28d8b 0x1b12375c13f0fa5) (w 0x24cc1ed46c5820e 0x2b4434d87230d32 0x20041ed46f58212 0x11bc5ae43db9066))) (q (q (w 0xf6e08183da88df 0x2e3237bc46b0f75 0x1345978b0b1062 0x146409a858709fe) (w 0x102415b81cb08de 0x11bc07b86cb0be2 0x1b2c1ed86510f22 0x1c6e259893687b7)) (q (w 0x2602398c6f70d95 0xfc42ac873394c6 0x40c41988010966 0xfc4328868a87e3) (w 0x1cc41ed86cb0206 0xfc600087a087b7 0x1c8c5be43db87b6 0x1dfc37a83da8d17))))) (q (q (q (q (w 0x1eec26d879087b7 0x2f41ed87d70eb2 0x6c43e944db821a 0x43d084db0516) (w 0xc5419a86ac8363 0x28b219ac5bd093e 0x2f43ac44db84a6 0x40c25a840c8d97)) (q (w 0xf442d186ff1002 0x1364204844f111a 0x4340d886cb015e 0x6c600087a10fa6) (w 0x1d621e8c3db0fad 0xcd630d80bd066a 0x13521edc5f30f15 0x1ab226ac3870712))) (q (q (w 0x16f430d8a630aca 0x1c4c1ed84d50df6 0x127c2f582dd05fe 0x16f430d83350eb2) (w 0x2f4204846b07a2 0xfc40d8858f021a 0xc220d8c77f021b 0xf6420642ff859e)) (q (w 0x18a432680ce8613 0x6c60d88740819f 0x2e2426f864f13d1 0x2c5c4b282a2866b) (w 0xf460e582b5117e 0x9bc0c8857112a1 0x1bfc35486431066 0x242d1802b0e12)))) (q (q (q (w 0xf443e987d70ed6 0x35c057875905d2 0x39e0d880e301ce 0x102415a8a470ac1) (w 0x1b443b541918b3a 0x16140c8813e87a3 0x10043e984430b12 0x307a0c8c4910886)) (q (w 0x1eea1edc2b50232 0x39e07381b10322 0xdac29783c10095 0x39e073877e8323) (w 0x1d32127c7f7049d 0x20cc206cb7d0e1a 0x11ae2d186ff1002 0x11ac3af8adb0f2d))) (q (q (w 0x11ae2d187090c86 0x1a2a26ac253154d 0x135617484d50da6 0x11ac3ed879310de) (w 0x76c0d880af01c6 0xd4c5bd45f3858a 0x64435e8b7a8c53 0x18a400481cd00ce)) (q (w 0xf842c2857b1486 0x6c4221897d07be 0x39c16285f30fa6 0x103441387968323) (w 0x13543ad42c58e3a 0x38c23587db0f26 0x20cc162440d815e 0x1c2437f869b1002))))))) (q (q (q (q (q (q (w 0x18c19b42c58b46 0xb143c980090eb6 0x5241f08b1b030e 0x10344be8a43028e) (w 0x6c422180e70322 0x45440e8a9480c7 0x1e043c281918986 0x39c03182c58ee6)) (q (w 0x94c1748ba680c7 0x38c23587930eb6 0x4aa19bc0f7015e 0xcdc4be83e10812) (w 0x112095c1b10886 0x15ec2c2812b008e 0x110c073833712fa 0x39c16280630362))) (q (q (w 0xd6458940638f76 0x4ae16088d681cf 0x2f3a031c6f700c5 0x188421142c590c6) (w 0x2522206c447066f 0xf7c2c5446b9006 0x96c04b8ac689ab 0x2a1c51783fe812f)) (q (w 0x321409b45e78bce 0x18a62c083fe8be7 0x14462888bd30809 0x39e2488a8701cd) (w 0x2bbc41f8add05fd 0x110c248886b07be 0x205441f861085ff 0x13d40c383b715e2)))) (q (q (q (w 0x133e2678443076a 0x159c0e8836b0a5d 0x193e04d80f28c9b 0x39a2d5c4450b55) (w 0x2dbc1cc80e78b02 0x15dc0cb43998922 0x1ab62208aae8d17 0x1a2e248868b0bd5)) (q (w 0x4e18c8013125d 0xe12365cc870ed5 0x2d8a37ac3c70786 0x11ec27042e185c2) (w 0x8fc19f447b878e 0xb8617083170def 0x45440f86e9116d 0x1b7458146e9864e))) (q (q (w 0xc7c37b46fb88d6 0x18a631485ea863f 0x17e233fc67f0905 0x2cc31b43298652) (w 0xde420846f78182 0xde623d8ba109be 0xf341cd83970a15 0x14b462081f28737)) (q (w 0x162a0f9c7410576 0x30f417e825f1026 0x3ca296c5bd0b2a 0xcac1bb409d813a) (w 0x11c1a481b105b6 0x13fc1dd8c3706de 0x2cf45bd8bad166e 0xb6e204813f0a62))))) (q (q (q (q (w 0xe321a4cad70a21 0x21ac30e84cf05fe 0x2c542a7854d0922 0xdde12a837a85ff) (w 0x17b21bdc31b0b61 0x9ec0f844cf873e 0x254067451183da 0x14c62848286812b)) (q (w 0xb6c3dd45b18bda 0x6c417f80628e1b 0x1c345bd8b3d05b6 0x1af40e6822a80c7) (w 0x15ec1f083df0012 0x66427f897d1486 0x7b2115c44301d2 0x804475880f0466))) (q (q (w 0x6443a342db931e 0xc6c1bd88d48323 0x1e4416e81910fae 0x97c16d80088323) (w 0x16c216dc57d04c2 0x124459286bb0322 0x1c34286852d0456 0x18c0d28c1105b6)) (q (w 0x13fc09f8199186e 0x162a17fcb3d16f6 0x14342ee81910b3a 0x13fc61b81a505b6) (w 0x1f5c1bd8c5c8323 0x1e4405781f30212 0xbfc1fc81911316 0x304461b81990a5a)))) (q (q (q (w 0x8ac27f81a50a1a 0x2dec386813f00c6 0x18cc3424063967a 0x2a445244191848e) (w 0x7ce25981090a36 0x17da115c4c30dd1 0x296a16dc2b70c96 0xbfe40782a30c0a)) (q (w 0x2ae21bdc2eb11b9 0x2f24151451b8876 0x16c6078893a8a5b 0x17de3808809111d) (w 0x2bea325c43f161d 0xc841bd46bb8876 0x1ba619085f886f7 0x223a0dbc1b70371))) (q (q (w 0x11c406741b98a86 0x11c631786b717ee 0x7521c9c3930a91 0x75629385250092) (w 0x28c167816702ad 0xf3a386c5eb02cf 0xdc2389c3890716 0x59c0ab842b000e)) (q (w 0x2baa0abc5eb059e 0x121c2df84f915c2 0xdc614f852682cf 0x2c1a38ec0010f5d) (w 0x55e0ab859b0e1a 0xf3c0c4871d15d6 0x13d42df83890716 0x55a386c48709f2)))))) (q (q (q (q (q (w 0x121c27c85bf0716 0xf3a0abc16715d6 0x13e41c4838b0316 0x5920b3c48709ea) (w 0x25f43bb846305fa 0x121c2df806307be 0x13e42df85eb0f42 0x62e3868157090e)) (q (w 0x25f4543809d08c5 0x62c13587a107be 0x16fc0b387130312 0x1c3424384f909ea) (w 0x118c1678164813b 0x121c2df83df12fa 0x1c843f9841282cb 0x5fc332866711e6))) (q (q (w 0xc9c261811506be 0x1e9c3c3879f029e 0x16342c9858f08c6 0x1e643d185a70af6) (w 0x55c04e85eb02ca 0x1c3424384f90b7e 0x2d4403781f0813b 0x143410b807c829f)) (q (w 0x5961d9838c82af 0x26da04ec4c70139 0xc09341678aee 0x158c1b48b30824f) (w 0x289c63c840a82ff 0x4d400581308317 0x1fc4562862a8017 0x284c068802d0062)))) (q (q (q (w 0x1b7404b800b026a 0x12d423580130ca2 0x276c33e40138212 0x163c4c8402d94ee) (w 0x3462c48ab0812f 0x26542d18a7b13c5 0x9640188690864f 0xa4414a800b026a)) (q (w 0x1a6c4e38659064e 0xd2005c5a30e12 0x8ec05b432785d2 0x102e0fd81cf0d3e) (w 0x252a209c2eb0069 0x4a2231c4b508fa 0xadc58544f98136 0x199600d89028c57))) (q (q (w 0x63c2b881b90a25 0x6e6175827304de 0x72c0f7845f0c61 0x2dda318c3db056a) (w 0x194444a88010862 0x10c605e81310ca6 0x1d9a333c2eb1101 0x6540b5467d933e)) (q (w 0x2e45f3469184a6 0xc8e19189f28d3f 0x101a386c8db14f1 0x2ae445a47138926) (w 0x1cc62c788230a4e 0x10a20cbc593032d 0x174239ac5910876 0x186c491473f88da))))) (q (q (q (q (w 0x1d2e1298ab48e93 0x1d5605a80c30c69 0x14ac29282390ad5 0x1d5e21b84028473) (w 0xffa3b1c05f0fd5 0x124c1ff4769886a 0x11a425888788edf 0x78c5e8477188f2)) (q (w 0x2eaa0f1c3d3151a 0x63c3334773888a 0x1c4e22187128ef3 0x13523bdc56f081d) (w 0xe7426744d58b86 0x2cc31644cf8afe 0xf4c38687fc8efb 0x22544048c0a8e1b))) (q (q (w 0x88c18887708f03 0xd0419d84e109be 0x1e0e23a87dc8ee3 0xd523c2cad50801) (w 0xd743fa478d887e 0x11e4270478f8962 0xbac2f947b5878e 0x244c4d681348be7)) (q (w 0xf0c15547c18212 0x8c3ab47c38962 0x1af2011c3dd004e 0x289421784570772) (w 0x10a21dcc59b07ba 0x115e2cd8525077e 0x1d5e1dd83bf0855 0x210a022c0451435)))) (q (q (q (w 0x1c0a3e3c59b06d2 0x1b6a106c20d0412 0x28c0b747db89fe 0x94c33340a38136) (w 0x41c027824682df 0x1a0431d86350d0e 0x13e1a0833b0446 0xc2e0b8830b02f1)) (q (w 0x6e23eec4c7160d 0x1c2438086431012 0x1c4e07187128fcf 0x1fae1f080dd0801) (w 0x13fc36a8a33012d 0x94c05e89528dab 0x1fc612989528fdf 0x534200801b127d))) (q (q (w 0x61c249871314b2 0x21e44fb89e48e27 0x12bc1e383c30d56 0x1b9c4ed8a7709c2) (w 0x195c32c88090d4e 0x15223f9c4750ca6 0xf542da85cd1702 0x11d41e383c30d6e)) (q (w 0x173640488570dde 0x1aa453b8bfb067d 0x27dc2e684e10dce 0x173623a880913b6) (w 0x1b7c27084af0de9 0x3fc31a86370b9a 0x275c4e682f91382 0x1a0217cc4750fe6)))))))) (q (q (q (q (q (q (q (w 0x10ba2e6c31f1412 0xe2c25346818236 0x23ec5c144a7870e 0xf2c46081de8ddf) (w 0x4ae21f812a83bf 0x108420588b5016d 0x1bd600180f28817 0x19923f9c61f0845)) (q (w 0x69c286850f073e 0x1ff61b68a728ccb 0x27c216845d0b15 0x2942c5409f8136) (w 0x1004201845b0772 0x13fc2cd83dd013e 0xee65718134814b 0x115a201c0050149))) (q (q (w 0x14c317442d86d2 0x16c1dc445780ae 0xecc40a87fe8773 0xf74214445b876e) (w 0x1ba222ec591086e 0xe1c58e46e98976 0x105e1a284168fff 0xaa2403c36d1539)) (q (w 0x204e2cf82650246 0x205656188e91555 0x183a37ac0070de9 0x81c005460f8b86) (w 0x206e30382a28017 0x184c5a0823b11f1 0x2054507481d8b7a 0x20561ee8437150e)))) (q (q (q (w 0x186225cc3c30971 0x20220fc41b083e 0x2060468091030a 0x30da048c23b0ad5) (w 0xe841ab481f89fe 0x3043be40218042 0xb3410885728efb 0xabc00b89968423)) (q (w 0x1d4200bc1a30396 0x15ce3bb8739017a 0xc4e18e83130c65 0x974141829f0c71) (w 0x232c11d82ac863b 0x1b6a31cc59d039e 0xf9400384ff16aa 0xb3414e82828eef))) (q (q (w 0x311c287482784ba 0x13fc0c9894d04f6 0xf941f08581000a 0x1ddc29340a7814e) (w 0x167405080a7104e 0x48c1b740a789fe 0x149c15683bb0247 0x162c16a80070db6)) (q (w 0x167427f825d014e 0x253413f88fe8327 0x64c18e80dd0136 0x162c16c82d105aa) (w 0x97427f859d014e 0xa1c06e88fe814f 0x8040d4850d0436 0x29c12e84ff039e))))) (q (q (q (q (w 0x162c30580908327 0x97404d80a1055a 0x64c29386db0776 0xa1a168c59d09fe) (w 0xb560d4850d0436 0xb5410081230c71 0x1b6c29383bb05a2 0x167400380a70326)) (q (w 0x24ea053c25d09fe 0x22091c1ad11fe 0x48c636852b03a6 0x29c12e84ff0b3a) (w 0x1ea402e89888247 0x1d9c39c87990ea2 0xdac31c856a8327 0x74c36d8527008e))) (q (q (w 0x2427f825d0b3a 0x241c14342d1814e 0x6b441888ff0c72 0xac412e84ff05a2) (w 0xbf410041238246 0xd4416a82870aae 0x6b4287850d11fe 0x149c46581d30012)) (q (w 0x29c12e84ff0b3a 0x2ac48383a88563 0x2dcc2de85650656 0x97427f8b4d0246) (w 0x2d2c28641238562 0xf9c1c485571202 0x13fc2ce895f0b16 0xb4609180a704ba)))) (q (q (q (w 0x13fc0d488ff05a9 0x22d436d42d984ba 0x2415884ff03a6 0xb4616c82d1014e) (w 0x143c28683510aad 0x48c27f82d1035a 0x2f7c36d412385b2 0x48c0e785670c72)) (q (w 0x48e158825d09fe 0x240d6896b0011 0x13fc29381d30563 0xb462ce8123014e) (w 0x143a18ec1ad0011 0x162c0d482d507f2 0xab445a860b0656 0x74c36d80470c72))) (q (q (w 0x29c12e84ff0562 0x48e168859d0246 0xb4627f80a70561 0xea62ce836d17e1) (w 0xa1c28682fd0aad 0x2401289c506a2 0xc74287402589fe 0x73c16c8201004a)) (q (w 0x29c12e859d0a56 0x13fc09183a905a2 0x162c2ee8556804b 0xd44143838d07c6) (w 0x6b4287850d11fe 0x9742ce82d90012 0x13fc1d482d1014e 0x96091802506d2)))))) (q (q (q (q (q (w 0x15aa053c3e3128d 0x17b2091c5c90716 0x13541c642d18936 0x1bf419942d98ac6) (w 0x2218ec25d0e0a 0x1ce2199c0d901d6 0x1d9a26ac7370002 0x17b236dc7650002)) (q (w 0x17923b2c5e909d6 0x20742f4839d135e 0x15342de860d0c0a 0xebc4d782d08bcb) (w 0x1794297836d07ce 0x2dcc156832b103e 0x74c01284ff0b3a 0x11221d7c54d0b7a))) (q (q (w 0x2982168c76505a2 0x1a7416844498a9a 0x85461e42d18b7a 0xdb422482d1135e) (w 0x14ac2a6802509fe 0x13fc2ce83af04c6 0x14aa168c38d03a6 0x13fc2ce82d1008e)) (q (w 0x182c15642d183a6 0x3243ca43af8b16 0x74c3ed4449815a 0x1af428545e58012) (w 0x68417682008bd3 0xbb62ce8ae900ea 0x1fc0ba84f1074d 0x5642a886f50692)))) (q (q (q (w 0x22ac131832b080a 0xbb416488610546 0x167422686bd091e 0xdb4023802509fe) (w 0x1d6203fc1d3071a 0x1dfc3d087d5015a 0x1ebc1e98896815b 0x1e840bac7d50eb2)) (q (w 0x55c40b80ac8693 0x184c2a884e709c6 0x160c13182970402 0x296c03a83af04a2) (w 0x24d451b83e701ea 0x167403f84410c3e 0xe340e9802509fe 0x1794023836d05a2))) (q (q (w 0x2a7c532407f8012 0x55e35e80ad95d2 0x1fc227844b08de 0x1794023836d004a) (w 0xbfc430407f8012 0x11c0e9859d0572 0x179403f86eb052f 0x68422f42d18012)) (q (w 0x1fc16881f983f2 0x1fe00485e5008e 0x11c14b81f90dd5 0x235c37541f98012) (w 0x2b601280ac85a3 0x303c1e988990efd 0x56440681930f42 0x63c4d7808d0686))))) (q (q (q (q (w 0x143432d892d04a2 0x28dc55c85fb0c02 0xf9c27f82c90846 0xe7c1cb802501ea) (w 0xe3405682d10742 0x10c01f836d00fe 0x1bd2056c1f90012 0x162406883ff093a)) (q (w 0xcac2a88a6481eb 0x2b435e80f5055a 0xe340e980250b3a 0x7e4004804700fe) (w 0x2b635e82ec80ff 0x98c28681a11879 0x167417683af073e 0x2b41f38bad09fe))) (q (q (w 0x74c1b6804700fe 0x2ba203fc009071a 0x13fc35e85e9159a 0xe941d08a64815b) (w 0x22d40ff85c881eb 0x64e131889282b3 0x174c111839110f1 0x29dc4ed83410676)) (q (w 0xa440e0829283f3 0x2d4061862e8383 0x8242e742ad97ee 0xfba104c2ef0672) (w 0x16443c642c996da 0xbb628a86d485a3 0x1a2a17fc6210d59 0x11043b743398c42)))) (q (q (q (w 0xe5e1f286808723 0x11221d0c4d308b5 0x13fc39842f785ee 0xe9e1ae87c2874b) (w 0x118a1c7c38f0dad 0x1674292444985e2 0x22c1188084889b 0x2f843f340938126)) (q (w 0x2e5418542318b46 0x25ec2d1430b95ce 0x1d6428980c9031e 0x1dfc23284970746) (w 0x1bac5bd8b3d1822 0xc03f40c98b42 0x13fc59b8561000e 0x144a227c389070e))) (q (q (w 0x61c185445b8ef2 0x116c11880af181a 0x94c0ba80c90faa 0x30443bf844f0f22) (w 0x16843758b7b167a 0x305a064c4090002 0x80c180877f04a6 0x5e416e82cf187a)) (q (w 0x15042d086eb02e2 0x2cf45bd84ff0a02 0x1d020bac0af0f22 0x61c39489390772) (w 0x200460081750312 0x229c38486ff0c86 0x5d63c883d30b46 0x5d43ac84811511))))))) (q (q (q (q (q (q (w 0x3241a18021073a 0x43ea83d307d2 0x1bac5bd8b3d089e 0x3042064c4090b42) (w 0x1c043bf88571352 0x168437585a305ee 0x5d62408b3d16f6 0x15840bcc00318a5)) (q (w 0x45454b420389fe 0x324101879106b6 0x43758b7b167a 0x8c62d0840907d2) (w 0x1dfc0d283331851 0x1684375825104a6 0x45414942cf96f6 0x6d40e681c7059e))) (q (q (w 0x80c3c882310a56 0x5d438487590d36 0x16543ea80c90b46 0x1bac5bd8b3d09fe) (w 0x168400083e90812 0x23343c840c987a6 0x168437584090ac2 0x1f5459e8b7b09fe)) (q (w 0x69462341758002 0x62a101c4ff1822 0x20cc0ba81cd0986 0x1f5c2d186ff1002) (w 0x43758b3d0faa 0x32606483d30b42 0x17420bac1fb0619 0x2d820c5c5b508a6)))) (q (q (q (w 0x2f72118c99310d2 0xb3e09b8135020a 0x12dc505838508ae 0xc061e38be285ef) (w 0x14c31b8bdd17a9 0x252a029c2cf00ae 0xbac12982f50cc6 0xfac00880cd0c6a)) (q (w 0x1b7c08b810f10ae 0xf4c5098a1f10b6 0x1c038401188ea 0xafc46b4071800a) (w 0x165c2668ac0819b 0xc6c0ae8abc821f 0x36e06d8ae4822f 0x4ca0aec2bd11ad))) (q (q (w 0x6da02ac0550186 0x9642b8828d0412 0x18c3cf413384b6 0x2b7c58241b78002) (w 0x96e2c08577070e 0xc6c14881330529 0xa36175870a8267 0x257a167c3d317a1)) (q (w 0x20643b1430b8aca 0x8e2186c3d316ee 0x1aa40ee439d86de 0xe1c0bc41dd8d36) (w 0x5e627f82391436 0x80a1dcc36f1435 0x112a101c4ff0cca 0x97445e444f825a))))) (q (q (q (q (w 0x117e02f87e488b7 0x118e2a2847f1799 0x96617182591431 0xa42019c1090065) (w 0xa464018801137e 0xb8e19084bb1249 0x125e5d788eb1435 0xc02237c51908dd)) (q (w 0x14c1c244c38dbe 0xb6c2108b3689e3 0x130a16dc5f10516 0xf644a144c38696) (w 0x11f427043d98956 0x8044af892c8a33 0x10cc29186188a8b 0x4d407f8bdc8a47))) (q (q (w 0xe1435b8457026e 0x12bc18084b9139a 0x7e60fc84e081ff 0x27720ecc03d03b1) (w 0xe2c30744af820a 0x1d6405f87408973 0x137c10383ac817f 0x277c45489ed1712)) (q (w 0x20cc42e8b610dd2 0x1c2437f87070d52 0x184a1d6c321132a 0xa222b0c5950b86) (w 0x33a1fec90907fa 0x2864007810b0222 0xc64129816b12a6 0x42e18c87f0819f)))) (q (q (q (w 0x2a44259872b1431 0x190c0ee89128223 0x1796403800883bb 0xfb2306c11f100d) (w 0x3b441043ed88ea 0xfc603183f081db 0x183e2cb84d1160d 0x19aa30cc69b13a1)) (q (w 0x2e8432046359516 0x17645c84641870a 0x3243a745d98efe 0xec151465b8ea2) (w 0x82c1394663807a 0x6de0db87ac8417 0x155a164c3d30591 0x13fc574850d069a))) (q (q (w 0x223c42982728ccb 0x19ae0d7866484e7 0x1a061b68045100d 0x1a2e2b581fb00f9) (w 0x6b403e46ad8a9a 0x24042ab83570a1a 0x7ec0e8836f070e 0x13fc0ea85270a4a)) (q (w 0x21e41e187e28dab 0x1fea36bc31f0b9a 0xc044e586d705be 0x225435386e717e6) (w 0x4dc32986570cb2 0x1d1a36bc05f018a 0x1ba63bf84450826 0xc9619286450f31)))))) (q (q (q (q (q (w 0x1bae27f83a90f5d 0x24441a983a314c9 0x1e84385c4ff0596 0xc9437580090e57) (w 0x29742fd86030b1e 0x1364211862309fe 0xc96012877f1332 0x943bf89990e55)) (q (w 0x1cc64cc87a08e57 0x29aa3b1c0250efe 0x1d8c322800912da 0x21dc2c783250e56) (w 0x188c27f8a5d0bf6 0x22192c4d90846 0x13fc2c786450e16 0x1d0419287d48e57))) (q (q (w 0xfa45c743258d1a 0x188c52d4763864a 0x1d8c22582b9052e 0xa5e19284d914d6) (w 0x296c15386050c45 0x13642c782b90232 0x46613284ff14ba 0x55e2e1837d02ad)) (q (w 0x46422586450dd2 0x942c782970012 0x1f5419284ff09b2 0x48a08cc4ff08de) (w 0x13fc2c7864502ae 0x9433581fd03f6 0x29ac4b686ea82af 0x4b422581570012)))) (q (q (q (w 0x297426c846f0232 0x1f208cc32509fe 0x7421941578aae 0xe1c2b583af0c12) (w 0xf9431c858b18a6 0xea44f0800904ca 0x29742c78119086e 0x184a00ec32509fe)) (q (w 0x106420a82a70b4a 0x15144af832b0b12 0x46627f858f00ea 0xa5e3a087310fa9) (w 0x1dfc192843f086e 0x78431e42a7804a 0x1ca4175805d0da2 0x69c0c787d50ed6))) (q (q (w 0x6d4012877f15d2 0x8e42a283e7088a 0x73c1a88a650aa2 0xc1c3836f0a56) (w 0xa9c1c484ff0b1e 0x176192801d000a 0x255c02e80410119 0xa9c1b7852b039e)) (q (w 0xe6c57481a70032 0x163c1c380f506a2 0x7400184d909fe 0x1061db83cc8033) (w 0x13fc00c8911052d 0x176012877f003a 0x21941f583d30f5d 0x1e8423a8afd0e2a))))) (q (q (q (q (w 0x150c02e843f0faa 0x24441a189c50a1a 0x943bf80191202 0xc002832509fe) (w 0x1d42a24019803a 0x11bc16d840a803b 0xadc0e58877166e 0x85432f405d89fe)) (q (w 0x2ab408c891f0a9e 0x1b5c3b541e189fe 0x856012877f00ba 0x1f5a153c29f0ead) (w 0x1d043d081e1042a 0x6401281b10f5e 0x1c743d041e18f22 0x784346843f042b))) (q (q (w 0x220f0c7910032 0x17542ef86450596 0x10b42b581fb00fa 0x10dc49183a907ba) (w 0x163c27f802500ba 0xc960d887ae85b7 0xb6a1cdc0250032 0x78458f839b0e92)) (q (w 0x1e4400c84ff14ba 0x9941f28af28033 0x78627f83a9138a 0x6bc1c380030739) (w 0x299457489010432 0x9ca16dc4ff0b1e 0x1f5c60682eb0b66 0x8c3ea877f0f42)))) (q (q (q (w 0x2ba40c78219035e 0x943498a650a86 0x188421d809c8047 0x29942a6838d0f76) (w 0x1094586409d86d2 0x151419580790b12 0x27401185f100ea 0x2994574821909fe)) (q (w 0x180c14f842a8047 0x14ac08c842311ae 0x1e627f858f0a4a 0x8e40a282a711ad) (w 0x8c295852500f2 0x163c5328ae90432 0x7ec0ab402389fe 0xe3430080a7116a))) (q (q (w 0xa7c4118369084a 0x163c21188d70536 0x235c1b8802509fe 0x163c4f08351028a) (w 0x188a03cc02309fe 0xe3204ec0a70fba 0x188426b411986a2 0x162c03e81fd0b92)) (q (w 0xd5c51283e5073e 0x27435e81190012 0xea421188d70532 0x149c03c8023004a) (w 0x163c2928369146e 0x22d204ec14509fe 0x7840fd81670bf6 0x9427f850d00fa))))))))) (q (q (q (q (q (q (q (q (w 0x7ec45a41678846 0x188455c81570472 0x1d5c0b3839f0f76 0x1e404e81450846) (w 0x9427f858f0046 0x314a011c7910032 0x1cac2c583e7000a 0x29ac14c838b00f3)) (q (w 0x22d41d2856b0246 0x18840ab81fb03fa 0x9446b84ff0b1e 0x6c4311409d8846) (w 0xe7c04e41678f52 0x1dfc2ec85f2813b 0xe1c3958c5283c3 0x22d42b5812314d6))) (q (q (w 0x1f401381fb03fa 0x59c310809d0a1a 0x94346842309fe 0x2762b8888e804f) (w 0x9e2118677004d 0xe241f3801d05b5 0x1427f89010e16 0x945328219035e)) (q (w 0x18843d4401d95d2 0xbac11841678362 0x7f42e48078835f 0xdbc1c3838b02ae) (w 0x149451b81d30532 0x59c00e80270a4e 0x163c346842311ae 0x1dfa00ec02509fe)))) (q (q (q (w 0x9e1768025035e 0x2efa03cc98315e5 0x205c1a441d38776 0xa6452d84f309d6) (w 0x48c1f38af304a2 0x314c5db81fd000a 0x73c1c3838b02ae 0x13fc2c7852b0472)) (q (w 0x9416d80210efe 0xe7c0ab40218882 0x8445a81fb00fa 0x1eec01284ff05b6) (w 0x863ea801d004e 0xc629838900fd 0x28dc1be81d3000e 0x1582013c44109fe))) (q (q (w 0xbac164407d8992 0x63c3bf87a1181a 0x1544285850d0686 0x187c220861312be) (w 0x1e84360872e8247 0x55c39381e082af 0x5c41cf850d031e 0x1c40508b090116)) (q (w 0x21405583e7000a 0x138c30484e70b16 0xe3407a812309ca 0x29ac14c829d00fa) (w 0x2d4c30f80270a56 0x28dc03a87bb0882 0x13fc2c7802106fa 0x643ea8023003a))))) (q (q (q (q (w 0x1ebc3c880250efe 0x111c3dd40218046 0x64011801d0042 0x43d440218f22) (w 0xc942238b1f0f42 0x94011801d0042 0xdea00cc7910032 0x1164579401d8b66)) (q (w 0x17400c40218b8e 0x108423740198f22 0xa94011c5870dca 0xadc2c78c6b0c0a) (w 0x9e5ae88770396 0x163c15280230545 0x8e43b81cb056e 0x1e6c604834707e5))) (q (q (w 0x1762328bf90e76 0x1c607b80c51375 0x1d0403888bb0f4d 0x17b4252815b00ba) (w 0x8443fb86230aaa 0x5c5a8877f047a 0x1a4c21b873513c2 0xc3c5ae88770396)) (q (w 0xefc1c583870ab2 0x3dc2c2857f0122 0x22d43728587162e 0x6401380230476) (w 0xc943114017856e 0xfec1078c8080bb 0x188c02e80e10502 0xf4c619405d8896)))) (q (q (q (w 0x1f5a038c7ab0f92 0x1afc4008833170a 0x1d0403887af059e 0x11043d08871015e) (w 0x84402e86210faa 0x1b942bf8587002e 0x8ec0488387116a 0x21dc0118559004e)) (q (w 0x1f600c8b5d056e 0x28c607833d059d 0x18ac01d80870012 0x20c412787f70366) (w 0x8c108823d061e 0x1dfc175887709e6 0x2c5c5ae86210faa 0x11043d082b70b0e))) (q (q (w 0x1cf2042c7af10ee 0x1104042879d00e2 0x21dc5ae86210faa 0x84402e807d00e3) (w 0xe1c43b8b5d056e 0x1b942c3857f0122 0x9c011823b116a 0x21c200bc0170032)) (q (w 0x1fdc10081b3059a 0x7c401d80090136 0x72c00b8b5103d6 0x22d43728587162e) (w 0x6401380230476 0x7c0344017856e 0x4740f88009049e 0x18c41ed813b027a)))))) (q (q (q (q (q (w 0x1b942c38b17002e 0x24445a8a2b0782 0x72c15b80270476 0x93a00bc02310ee) (w 0x31b40f8801f0116 0x18c41ed813b027a 0x15cc4dd401f8396 0x1c431181b10e72)) (q (w 0x2d7411e8023061e 0x18ac04480870146 0x1fdc04d8b230366 0x3dc4188129049e) (w 0xef400f80230422 0x11c210836f0766 0x163c15b88770046 0xf4c4aa87d6804f))) (q (q (w 0x1f545bc87af0f42 0x54047887b02da 0x21ec3114015856e 0xa0c00a84f3031a) (w 0x2404d87f70366 0x9c5a881eb029e 0x72c15b858f003e 0x3dc2c2802316ba)) (q (w 0xdbc1de83b3070e 0x5602388770842 0x18ac0f5824b00dd 0x194a00fc1cb056e) (w 0x1f5417581350f02 0x7943d740238e76 0x9c0c78022804f 0x7c10781f1009a)))) (q (q (q (w 0xf6c225840508ca 0x72c15b800906b2 0xdbc1c3835b10ee 0x20c40cf8630803f) (w 0x1c1400f877e8047 0x2d4c01180090136 0x3dc00a85991146 0x11c210857f0b0a)) (q (w 0x149c05b880f084e 0x72c43b8017113a 0x5600c858f056e 0x1e4200bcc590281) (w 0x16140224015802a 0xda426587c70856 0x8e13582c2803f 0x2e1a013c09d04dd))) (q (q (w 0xbac5b0405d80be 0x1be5ee8bec80d3 0x5600a80191301 0x1f5200cc9e10bc9) (w 0xf4c54940719332 0x215c1e9837280fb 0x94c4a740858ca6 0x2264448014810f)) (q (w 0x23e13080dd050d 0xc22048c205009d 0x10dc1ff409b8956 0x22e42f2409d87ba) (w 0xd3457a83fc8143 0x28e27f850d15d2 0x1a8413680910681 0x1a6440188950cae))))) (q (q (q (q (w 0xbac06080b30d2a 0x223c59985d08123 0x2024400877b0d06 0x194c32882050962) (w 0x4d43e082370fea 0xa4c5c980310072 0x230c18b83110122 0x2cc129810905d6)) (q (w 0x540ed87d50182 0x4b4135810d0a2a 0x4c423586508063 0xc401cc0150212) (w 0x1a141e582468063 0x196437386330ee2 0x1a9c19d8311062e 0x2460ed80150cae))) (q (q (w 0x195c40486a71365 0x11ea055c2ef0ca6 0x1adc2a385d31016 0x2c4055813508ae) (w 0xe9c00982ef08fa 0x2ae00a810914ea 0x13a05bc31104b1 0x2dc0ed83410122)) (q (w 0x4d2048c0150212 0x195442e862f06f2 0x1a9435380331002 0x2ec05880910d42) (w 0x4c00a810905e2 0x1f5400a80390156 0x1f5c018877f189a 0x11d437d80148063)))) (q (q (q (w 0x1d0415087a08067 0xce2c780330073 0xe2048c2eb019d 0x23343eb40398b1e) (w 0x1d0400a86cf0c3e 0x2ae3dd87af0072 0x426a8abb0f51 0xe41f480ab0faa)) (q (w 0x1f52019c7af0066 0xe401980ab8e3a 0x17041338af28067 0x2de00281268073) (w 0xce019812b0e81 0x174a05dc11f0011 0x33e40489a514ce 0x3860fd856b03a9))) (q (q (w 0x1522091c3190029 0x1bc40fa823f058a 0xe541d886ab108a 0x173c3f685f508a6) (w 0x12441cc84fa824f 0x1c8c093895a8253 0x94c2d981dd0e32 0x1fcc3eb412785d6)) (q (w 0x111c00a8515024e 0x48c3dd840d0faa 0x49e019876b0e82 0x1d6205dc0bb1449) (w 0x14843bf412b90aa 0x1eec2c781270277 0x35c05041278e82 0x2861ee8a0f150e))))))) (q (q (q (q (q (q (w 0x289209ec6350efd 0x2205dc0bb0236 0x1a0421686bd013e 0xf7404e8a0f0596) (w 0xa2c2c785a11716 0x27e27f8033002a 0x53e2b289190c01 0x28da0abc4a315d1)) (q (w 0x54145858f17fe 0x33622280cc82db 0x5c61458939156d 0x112400880cd0f41) (w 0x5c43bf84b50632 0x543d78741024e 0x150c23a85d28023 0x1a8c28687a11012))) (q (q (w 0x2ec19d818f0e16 0x180c12982eb02d6 0x108c16886230efe 0x172c26c84ff14c6) (w 0x10fc09380150632 0x1dfa066c0110e82 0x1f14348816b85a2 0xc643a0876b019a)) (q (w 0x4600880150066 0x4421f899b0845 0x4455687d4819b 0x2ff42a681d682e3) (w 0x186c45182bf18c2 0x5b43ea80030b7a 0xcc27f8171088a 0xcc06689810022)))) (q (q (q (w 0x97c010838c819b 0x241c60d82010d3a 0x228c2b282c3169a 0x298c1be85bd0c36) (w 0x33439e874509fe 0x49c01980150516 0x85c48f40218022 0x8f4368808d0102)) (q (w 0xf400188bb0103 0x1f1427f88231436 0xeec1db87d50ed6 0xa2c2c785590782) (w 0x1f5c00a80110066 0xe1c3a081270042 0xf453187c4807b 0xe8c3b9403d824e))) (q (q (w 0x1af42f483dd0bbe 0x13fc09384d9013e 0x23621f84230812 0x2341c686ad0f49) (w 0x84008803305a2 0x298c27f803d0e82 0x1e62046c1270f8a 0x5401087d70456)) (q (w 0x11141aa80ac813f 0xee4001838d013e 0x54145858f011a 0x13fc01e87410066) (w 0xd54345408d8f8a 0x2aa04fc4ff0b1e 0x27a046c08d0022 0x136401986230a9a))))) (q (q (q (q (w 0x108c0938a630042 0x2341c68741087e 0x2bca01ec03d0f8a 0x15ac1ef81ff04d2) (w 0x5414585bf18c2 0x23627f83890716 0xd54046822b0f65 0x1d0401087d70022)) (q (w 0xc003812714c6 0xe2c3e284ff0772 0x541458033007a 0x12cc3d7408d8b1e) (w 0x10402180811282 0x11143ea86db0472 0xee424b8003011a 0xcc26c828b0b1e))) (q (q (w 0x843eb831b0022 0xe241c58741002a 0x298c2ac84ff007a 0x9a2008c1270f8a) (w 0x177c0ff80a11056 0x163c04f80a70ad6 0xf41c4838b0042 0xa2c0938a6309fe)) (q (w 0x108c1688033002a 0x1f143a08011087e 0x4421f84230c46 0x49c26c80210e82) (w 0x8630d881c8023 0x4428080331301 0x1a6c02a81328023 0x1b4c350870f0ca2)))) (q (q (q (w 0xc6c0848a790522 0xf441a7403387a6 0x106080803d8636 0x1c6a021c2f1022d) (w 0x29743dd40558b76 0x16141ee836f0776 0x2063f580091392 0x163c4e485851435)) (q (w 0x2040ae80150516 0x1ffa040c7eb0012 0x27429783590c06 0x163c1ee845d1596) (w 0x5744c0408d8006 0x14342ea8622813f 0x9dc13f860115e6 0x163c2d684230802))) (q (q (w 0xfe429840a189fe 0x9fc57440a78b12 0x29c2f640ad880e 0xb64100862305fa) (w 0x2b41fc834d05aa 0x74405085810b12 0x27c27f80971046 0x2042c785ad0846)) (q (w 0x235c35e80ac814f 0x2041b583df013e 0x28429340cd814e 0x124066809f09fe) (w 0x2062c78081014e 0x7ec200827f0cc9 0x12435e83a507be 0x1fac27f82b106d6)))))) (q (q (q (q (q (w 0x12619b88d7015a 0x9fc13b80790cc9 0x1d4203cc8d70802 0xf2021c5b30086) (w 0xf604180430212 0x93401e81890081 0x1e42c483f905aa 0xedc2ac81b509ee)) (q (w 0x208c564838b0c9a 0x1f5c0248239012e 0x23ac19b8ab90faa 0x235c056834d121e) (w 0x542c784ff0562 0x2040ae87eb0022 0x1e61b685288093 0x1dfc0ae80491301))) (q (q (w 0x2bcc0ff8a228093 0x245ff826103aa 0x13fc00a828b0b1e 0x54126803c8103) (w 0x2ec42ac88eb0022 0x10201ec58f09fe 0x6a4286821d0116 0xe941e081b5007a)) (q (w 0x2043268bb111d6 0x24041fb86bd0f8e 0x1f5c04f84ff0e16 0x163c30f84ed09de) (w 0x12140ae8011002a 0x12443ea8493091e 0x1063dd803d8846 0x14341fb82751501)))) (q (q (q (w 0x163c2eb85df14ca 0xe8c2f4408189fe 0x9d40a782d907be 0x4d2041c4ff0352) (w 0x17c178810912e2 0x543ea87590f5e 0x20c28685430022 0x20427f84650b1e)) (q (w 0x984540408394c6 0x20c56183dd0012 0x10453186030bf6 0xf431184a70b1e) (w 0x27c21180810e16 0x12446b815d0ed6 0xdf435e40418efe 0x13fc21189010c46))) (q (q (w 0x19f437d87ba8103 0x158c51b85851566 0x57400a84230c46 0x122c24e8081071a) (w 0x119401e8041093e 0x314a01ec77f0092 0x10627f86d51912 0x2704328808514dd)) (q (w 0x1ebc23a83d30212 0x5400887bb0f42 0x1f543bf815d0ed6 0x12601e8215007a) (w 0x78a040c03d0f41 0x5e43e28463188a 0x12f4019835b06c2 0xa2c2c788f51796))))) (q (q (q (q (w 0x16cc0ae876b002a 0x1f543bf8ab90fae 0x4401e8049066e 0xce3d7808107a6) (w 0x1802022c0450855 0x2ba2024c4251386 0x2894040c1ad0232 0x122041c37d0c1e)) (q (w 0x180c022808306da 0x44096858f146e 0x108c00a828b02ba 0x5640ea404589fe) (w 0x9841f28af30bfa 0x1f7404080091732 0x54145801f0846 0x13fc487858f02ba))) (q (q (w 0x17240ff81d48093 0x9841c48af302b2 0x5e427f800918a6 0x20e2c780150516) (w 0x14341c480e10aad 0x109404181ad0102 0x5e400f890f0092 0x163c27f80450c46)) (q (w 0x108c0ae80150516 0x1dfc0ae803d1302 0x27c3bf401f8066 0xe141e1884c8067) (w 0x1164de805305ee 0x17e419f82410b99 0x195c41986a70646 0x112024c31b0ca2)))) (q (q (q (w 0xc6c02489c101f6 0xc7c191812e808b 0x1aa4419833f0676 0xd1437386dd150a) (w 0x15643d080450602 0xcc2e5801114c6 0x1f5c00a831b007a 0x18843dd801f155a)) (q (w 0x5743b5801f0846 0x40409a401f8efe 0xa546248a788067 0x1c8c38f869b11e6) (w 0x44084831b157a 0x1864391403d802a 0x42418d8abd007a 0xf602180150022))) (q (q (w 0x5e2021c4ff02ad 0x9d4579830b02b2 0xe241f380430352 0xaf45ff80070082) (w 0x163c00a828b09fe 0x125413d85ee8093 0xe32040c91b0a9a 0xd942f585670b7e)) (q (w 0x121c2ed8c708107 0x299413a827b0106 0x2d34040835715d2 0x2ffc00380030092) (w 0x163c27f80150516 0x85436a4049857a 0x163c15e85a50092 0x112c3bf80150516)))))))) (q (q (q (q (q (q (w 0x12600f8011025a 0x2bcc13c88170079 0x10c003815907ce 0x74c2ac838901ea) (w 0x16cc0bc86d50082 0x13ac3eb87d50406 0x296c5a9862109e6 0xa2c2c7844b0092)) (q (w 0x1dfc008812d002a 0x51400f403d803e 0x4201ec03d0083 0x10e020801f089e) (w 0xb3c53c8c0100dd 0x215c1a5880107aa 0x1261e986530ca2 0xf4c16782ad12e5))) (q (q (w 0x2602037c36106ba 0x25d416e8283057a 0x14fc0e082510ae2 0x1d54317867517ee) (w 0x145405780c3016a 0xd741e981090efe 0x1bc364869b06c2 0x12440880150022)) (q (w 0x2af2024c0150022 0x16cc5e584c1108a 0x313c5a9821f0fae 0x14543b580bf057a) (w 0x1dfc008812d002a 0xf54167853f015e 0x24cc42b834b0e42 0x424024840f0d9a)))) (q (q (q (w 0x1ebc00a801107a6 0x14fc45287668093 0x1243ea86210002 0x10c3e2877f0b1e) (w 0xf63d08041007a 0x1062b184d311f1 0x7c01e84410f75 0x10e27f8904807b)) (q (w 0x1f52024c3cb0e51 0x285c00a815b0026 0x4409684090896 0x1dfc01e84d9003e) (w 0x540ad801280df 0x26d43ea803d0022 0x112c3bf806f0b4a 0x7c008812d0812))) (q (q (w 0x285a009c03d09b2 0xe02037c9b50b4a 0x1ac4029805106ce 0xd1437386e10cb2) (w 0x1141c18301078e 0x17c53185590f42 0x4428a876b133e 0x1dfc037803d002a)) (q (w 0x212c55e4051803e 0x1e8402285b30602 0x298c21b85590faa 0x5400f899f0f5e) (w 0x1443b58011007a 0x12341c640518026 0x1f52037c61b0d3a 0x1be3d0806f05f2))))) (q (q (q (q (w 0x159417d87af086e 0x1dac4cf8a6306fa 0x4c01e801f0efe 0x14602887d70022) (w 0x1e2040c0cf0ca5 0x27fa03cc009039a 0x4dc31f86510952 0xdb40f8804d0076)) (q (w 0x2e7c2254083839a 0x188a042c0ef0666 0x21ec004408b860a 0x7c45d7862306da) (w 0x159c2b28b510a56 0x21462781c70466 0xa0c2b2808a810b 0xc644dd408b989e))) (q (q (w 0x3dc01d81f1047a 0x13643118603169e 0xf0407b804a8077 0x8f40f48b2b1376) (w 0x1f5c140831b0106 0x112c01d861b060a 0x22c05780ef0666 0x161c2c2851f0a3a)) (q (w 0x542ac80850afe 0xaf426c801f025a 0x1442c7877f114a 0x112a01dc011007a) (w 0x3bc07580d900f2 0x7c3bf8011025a 0x1eba025c03d09b2 0x2e5c1828623083e)))) (q (q (q (w 0x313c382828303fe 0x29742bf85870096 0xf426c801f0076 0x1dfc45282bd0026) (w 0xcc2009c0510b1e 0x1954019403b8c0a 0x144419d804d0d4a 0xa0c0e3822f05ba)) (q (w 0x29740258587189e 0x163c15e88a50076 0x1dfc00880150516 0xce009830f007a) (w 0x1ccc01e403b9302 0x3d40bb404b8066 0xb4c57982d907ea 0x163c077832f04be))) (q (q (w 0xbec00f80150516 0xec27f877f0476 0xee02580130c16 0xbec019806f0ed5) (w 0x12c00985630476 0xf4008803b0efe 0x5414580130662 0x11ec04d86aa8027)) (q (w 0x1a9c373875905c2 0x194432b86591002 0x4c02f89c10f1e 0x540088109007a) (w 0x4da019c7af0ed6 0x2fc23a82f10102 0x4b43d087590faa 0xf4008805f0026)))))) (q (q (q (q (w 0xe3413a88e48077 0x1f5c1be88a30a96 0x2ba453280450a9a 0x117c1a183450952) (w 0x1d6405f84771312 0xa2c2c7803b0f42 0x7c21b8013025a 0x298c2ac84ff00be)) (q (w 0x1dfc0088033133e 0xce3b5803d002a 0x1a84328815f0261 0xc6c08485bb00aa) (w 0xdfa01dc7590f5e 0x1f143d080bf08ee 0xec21b812d0eb2 0x4401e80130fae))) (q (q (w 0x112a01dc01f002a 0xec27f804315fe 0x7c008812d0c46 0x229415e803d09b2) (w 0xee019858f0efe 0x7c0d280a30405 0x58a021c77f057a 0x192438b8a7700e6)) (q (w 0x22841e186a307ae 0x3ec082805708ae 0x77c4b7889b1676 0xbc426183f312ba) (w 0x266c05f8477068e 0x4b400a87c50f42 0x1ebc21b858f114a 0x442f880310086)))) (q (q (w 0x1dfc019803b189a 0x1d6400f803d0026 0x283426e40138026 0xc617487ee803f) (w 0x4c135810d0f5d 0x2762019c011025a 0x16fc540403b8d36 0x15341c6403d87be)) (w 0x9a401e80438bd2 0xe61f08038807b 0x1f5c18d80310eb1 0x8b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(5,36572293714357489647165462),(8,16711999512),(9,16711999540),(10,16711999542),(11,6247675434875301252513026816548884),(12,69823436044574058253271172),(14,69827377856565),(15,4685968444013859799102),(16,9408979025203304317148),(17,833265997897203765),(18,127008962437301),(19,114859316620748507757060116),(20,1121513417351659673),(22,14611532850166615474222),(24,279253417023741977),(25,139104932913366),(26,69825498415157),(28,76473745609631424956555411),(29,1950128461331210265),(30,344406633770663774481723515931510571434130),(32,77380661434359820211380431),(33,9335083949871146377422),(34,1144000070950494233),(36,9664471121),(39,53174799121505360246841867837464788996),(41,1842126184927125529),(44,9445872502354197463197),(46,153937466695705),(49,139102516093015),(52,175930384293941),(56,1134960438115999769),(58,1148544913941913775),(61,66498484090639526938181777),(62,436899747228983351),(63,5172586446448372684998147017162884),(67,1387177408398270484),(68,1121523306512949273),(70,2865984717634721655692633450528996985243484295),(71,959370086870974611),(72,4612064351036213788696),(73,62871743399174749788635270),(74,25388475337674377253666820),(78,1121517267924459716),(82,571997517233665424539738333316),(84,100067639189659),(85,14362312789),(91,100065759912069),(93,8523395679932774555780),(99,572008833749524500),(100,123703179010133),(104,972894631259168916),(105,707149264137011332),(109,990910679572783251),(115,76473819383094722090934476),(118,117108525670534),(126,423386195406520339),(127,1585421006972559385),(133,32989040254996),(134,76473081297118850762317849),(135,9408852906269715611783),(136,38386973832962032418611222),(137,4685936917164583174191),(140,1031444175261311109),(145,16711999551),(148,77380587534781988810170528),(149,5755956176875237818388),(156,140754199961781),(157,1121531562246217780),(158,534855084593248318369779728436),(159,1376377),(160,93091014622874453569339398),(161,170427993727014),(170,279256165802983460),(178,119860794851527),(179,636377653938295084474554318944),(181,136903627317300),(183,563016477566214180),(185,3579091739247999762454),(186,138551150108828),(190,136901614051380),(191,1148544913740849359),(197,1711436584253612092),(200,2140043014223769698320),(201,860288146155643045),(203,1139547610023633079),(204,1040457422299537541),(206,66526292156436),(213,572025878327296055),(215,69827377684533),(216,1139537711398584407),(219,1139537163924217958),(220,114859317089171251877290004),(222,4686022490505305563183),(223,3800421137435417001991),(236,1035927981531652233),(238,15975159623998408925225),(243,210015244730455),(249,4685936918815998140441),(252,7708187255893969360901993266790460),(260,14020966716627682312237),(261,11363685274753373151252),(262,8121065517),(264,12819341489),(276,1062190940680720776838831611925),(277,8523538487),(278,1035927981732978822),(280,69827377684540),(284,9372054001961546662086),(289,175930249420817),(290,1031424932129742981),(299,1139534415213011077),(301,9261301474976778084557),(312,1139529467276009619),(326,68727597416501),(331,1135023664531251253),(337,855785096552431766),(341,3579091736498750930966),(344,8449626716384896630918),(345,36573585126071832366473241),(363,136903627808952),(369,69827176439900),(377,38387859321727312323616788),(378,15385147558008279416877),(381,103915996954781),(383,1139547610023633044),(384,193520556744781),(385,9445872477612233072813),(387,139100905914525),(390,31133049971380634846961686),(393,26105864236),(394,1153061709319733421),(398,9076626847213997441172),(401,1720444884026351671),(403,69825498357789),(404,1720444884026638383),(405,140200551833772),(406,77380661434362018496241847),(409,99516339626118),(410,14611406643272297988125),(412,1139547610023633084),(433,12618036870511105556559),(442,15436906617),(443,93090977724882706120196102),(450,224306412503116),(455,37480131907821365780660252),(456,9187491975735597891741),(457,1639370194458026028),(459,9076770979995400216723),(464,9445881502405955821775),(467,53332153065494),(468,1040455773166428295),(470,1697926886628008030),(474,9445746396616225054880),(484,1585335794821341201),(492,436899747497435206),(502,12544348973407935283220),(504,16979533911),(510,69219010019235597269770404),(513,69823915677937673894011027),(521,69827377766453),(523,1531277205324841037),(529,140754200355032),(534,8523413694331284504783),(536,3800421121490753363990),(550,1071983720075411639),(555,218254735982601),(557,7932928714644005372054),(560,68723168157734),(568,2535531480880623379406947543465988),(580,139103053717710),(592,9445872513899338244253),(599,1261038133911388167),(604,9445881518899636977883),(607,7748194943148349920961368431214636),(615,1139535514053419196),(621,170427993727001),(632,84628128169806164329422873),(636,963853893275656326),(638,218259904036963),(643,28412966764657727445843988),(652,1585335794821365789),(653,140204444491991),(657,42374213577181429352227435052864430230),(662,69520835582720337681768598),(674,77077544414123640489361580),(688,9445881510652762874046),(692,77380661434359820144066734),(694,1387141674538803220),(698,15385134050509878386741),(725,1153058408100192409),(727,1139547610023633080),(728,8449568153646822473861),(731,1711436585125765173),(755,633901773896604304574244364498),(763,1697925787183579189),(767,175930249486384),(774,8523368657784918974599),(775,1148538315999994006),(776,860291444757594268),(778,1153061708313116862),(779,1720444885033214014),(788,77380587498748243787415740),(790,216055242866692),(791,218254266122244),(795,224851335888900),(797,216057927548972),(800,1010278768699956879145222897681),(801,3547445),(805,9408979025201223631001),(807,6641530511650326749316),(810,3449113),(811,3514649),(812,3547417),(813,8301998720048258031644),(814,3350811),(816,3547421),(817,855785096552194183),(819,563016477431971876),(820,3547423),(822,3219749),(823,3252517),(824,1441321209106374676),(825,30829748429675369062522886),(828,213861052039244),(829,1121531559494533244),(831,37480131907821365579317276),(836,139104932528254),(838,136903694672025),(841,136903627563161),(843,1860056471401062438),(845,3547447),(847,1787975784867209222),(852,3547457),(857,138548934582325),(858,762589200042650530362150666244),(859,217709342736460),(860,1950091627557322772),(861,1139547611433017559),(862,1031444175731146949),(865,4612100396326377136148),(866,51682885181447),(867,4686035998007800537158),(869,1884328),(881,968391031027835033),(887,1724948482110185510),(890,810733705035423879),(891,1842001386330562566),(892,7969822190145161576581),(894,9408668240540568223894),(897,8120664112),(902,26297272838395678129823769),(904,30239120105480),(905,68010047306130619840536724),(914,9445872502353861918877),(927,14020088513048997437500),(933,562984041973194774),(944,571987391796158472),(948,8302025743299115630788),(954,12544348967910376710169),(958,1769943792292634630),(960,15385147558008749203492),(961,9372080965826292457557),(962,9445854483007281995924),(986,193522435891277),(995,8523409190731657134287),(1005,1040457421293019302),(1007,21475328055),(1008,1540287703718486098),(1012,1878069772278399068),(1018,3468379737509561810952),(1020,828759099466383400),(1022,8523368657785120546951),(1024,3383639),(1025,3383607),(1026,2547993),(1028,3416445),(1033,968375087236694163),(1034,1121518367771648213),(1035,66498963579883003948712076),(1037,77682892754121400601854102),(1038,9445881522749001416924),(1039,1139537714687090857),(1042,1396149973036736534),(1046,9408839395470833500310),(1047,99516071190662),(1049,3383679),(1051,77077544414117043620905126),(1052,1148557009912430812),(1053,1153060609405583580),(1054,69827109249049),(1056,3800443658184345960468),(1059,1148557009912299708),(1062,4685968444013859700798),(1063,1148554809278398648),(1064,1148557009912512728),(1067,3416405),(1070,3514721),(1071,23689936956),(1078,170436516831285),(1084,3320765255823988736044),(1086,117110136283270),(1089,990910129817165977),(1091,4685936918815998140457),(1092,46732935602201),(1093,1153060606586691772),(1095,1711436586065690677),(1096,833250047327371304),(1098,3416373),(1104,3514709),(1105,140204713124024),(1108,1720444883154198590),(1110,9335052421375286984858),(1119,100615582834820),(1122,38387490413869084560539692),(1123,117108257235078),(1124,21476286524),(1129,1396185707164614694),(1131,136904701575352),(1136,563017030140936221),(1137,138554371514557),(1141,1108012517093875847),(1143,14362140743),(1146,4686035992510108131383),(1147,21475876912),(1150,15384967400829514850329),(1151,1031448573710205077),(1155,139100905971886),(1156,1022420481855627428),(1157,1022418282630906004),(1158,4612235510914550038588),(1161,1387141674270367780),(1162,828762948898160788),(1165,1139536614974398628),(1166,1121500773102297238),(1168,1396149973036736550),(1169,140754200223957),(1171,572010484829126678),(1173,1153058408234655928),(1176,1040457422433755271),(1177,3514711),(1184,572017632124321840),(1185,3579091739247999860806),(1186,1396185707164639270),(1193,279256165802983444),(1194,572025877991931926),(1196,563000536660877337),(1197,1711437685778513980),(1204,27917795388),(1205,1031448573777313925),(1209,1531279404817883218),(1211,1121500773102297223),(1212,114860497212360430753120276),(1215,193522570109020),(1219,15385147574503235821645),(1221,1031427681043259561),(1226,8120680496),(1228,563003285439946777),(1229,141304358969468),(1232,141303955308668),(1233,1711436584052219964),(1237,1031448573240516772),(1242,1139527816062607517),(1244,176473294143496),(1246,572010485097603134),(1253,1585336894333083733),(1254,153937332346899),(1255,4685909895568832045081),(1257,3394583749619435642900),(1264,118209782145156),(1267,66522131365896),(1271,990910129817288852),(1272,21475860539),(1274,4021840617514677665836),(1280,4685909891718528237593),(1281,1026939476591943827),(1282,1144052852139499615),(1287,1121517267924459668),(1289,1585335794821480533),(1290,1585335794821480477),(1292,279256165937201174),(1296,77380661420850670529659086),(1302,170427993702425),(1304,1396172513025081391),(1308,1153058408234393753),(1309,193520556818449),(1312,1139547610023387289),(1315,609131788111892360949530787975),(1318,4612122919274464043068),(1319,65289927187904617560219783),(1320,436899747228958745),(1321,609136020532996765652402487430),(1322,9187514495383337353363),(1323,65289927187891973176492167),(1328,129757876101284),(1329,1121527164602982497),(1332,9076770979996407218326),(1336,8449437547608159789189),(1343,544969643463712790),(1344,9224480049372071608498),(1345,1387141674270367764),(1347,990910679573217413),(1348,544986138151632964),(1351,21475287088),(1356,175930249560117),(1364,9076770979996205965462),(1368,972894631594926228),(1371,68723168157718),(1372,140204444491992),(1381,9076770979996205637767),(1388,314473646016437487651898409001),(1393,2302073),(1398,1441221703773904944),(1402,138554371571901),(1403,819738705199677573),(1404,9076798003793396162695),(1405,1139547611433017560),(1406,1711436585126035509),(1408,96723142196017547772608572),(1409,193520556802135),(1411,9076798003793396162710),(1414,7932955736241568268438),(1415,1148557009912266936),(1416,9445854497300731592857),(1420,193520556802065),(1423,136903493345433),(1424,1837521980522930254),(1436,1842018980395655174),(1437,15385147560759206117436),(1438,1884281),(1441,1139532205316579349),(1443,66522131382292),(1447,619042261483807790925434208406),(1449,140204444491960),(1451,9187519004480455884934),(1456,21475876924),(1458,77380661308244735987212448),(1459,1139534415213011092),(1469,1867897),(1476,193520556818509),(1479,136903760969752),(1481,30829305680793252013326340),(1485,103915929854108),(1486,9076838540038265684103),(1488,1783478785128718412),(1491,32989040230422),(1492,3320796782121629925382),(1495,117661570228361),(1498,103367843486942513972305945),(1505,224854221955118),(1506,38388006922700398239588400),(1507,1112492474403037348),(1512,1531279404348096532),(1515,1387177408666705956),(1516,4021840609816753848364),(1517,121332028120386471392262094857),(1530,9408695262138332397718),(1533,26575626284),(1537,139103322218702),(1538,5192928284427612446227116366004372),(1539,1387176309222187044),(1542,98966247743509),(1554,9371648620262064889941),(1557,9372054001961546399910),(1573,9113723013287768400036),(1576,4685909891720541560857),(1579,1121497472553697376),(1581,127006881923183),(1583,9408915964910768808070),(1588,135805055565988),(1599,1040457420286337199),(1603,1884201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715444 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca025c0890021 0x10dc3d0405185be 0x1e84025801280ab 0x316a019c033086e) (w 0x242fc8acb06da 0xf7440a8a870952 0x15e3eb80330b1e 0x234c34d87230f5e)) (q (w 0x94c30d87d70636 0x4c135810d002a 0xcc1388011025a 0xcc211406f893e) (w 0x1eba037c06f00e7 0x4b4135810d013a 0x23203cc0130022 0xb7c4a9408186da))) (q (q (w 0x133c04087ae8107 0x434004807906b2 0x4c008812d04d6 0x127c019827109b2) (w 0x2d5a03cc50100e6 0xc543858507ba 0x6545c940818066 0x254c0aa80fb0182)) (q (w 0x87c129831b1432 0x1e401582dd060e 0x5428a80810012 0xcc13880110026) (w 0x1cc30d87d7093e 0x1be3d0806f036a 0x1bc039861b0089 0x11600a80110026)))) (q (q (q (w 0x127c02b803b0e45 0xc6c018875304e2 0x188430d81670fae 0x5402287a100e6) (w 0x4c1358011025a 0x29435e40318066 0x66401dc09d0012 0x10b416184891262)) (q (w 0x1edc1ee84ff11ae 0xa2c039862102ce 0x9ac008812d002a 0xf2022c0330026) (w 0x15ac1b781ff000e 0x2201ec4ff0472 0x30ac10081cd0072 0xa2c2c7803d0ace))) (q (q (w 0x13fc009826b002a 0xea01cc199103e 0xf7421689310912 0x298c16181990072) (w 0x186c3e284ff11ae 0x54145804500e6 0x4c1358011025a 0xc601887a10066)) (q (w 0x6d4339821f1855 0x12c01840338a2a 0x42018c7d50026 0x540098253145a) (w 0x4c54c86a11006 0x1d2a008c0310246 0x40455b40138636 0xc622b8134802b))))) (q (q (q (q (w 0x6e201cc2bd0efd 0x44365403b8686 0x163426484b8807b 0x1a6c49040458022) (w 0x15e25d83ac8097 0x1dfa01ec03d0ed9 0x11a41ec406f81de 0x1e617586c280e7)) (q (w 0x1dfa040c91d0efd 0x29344a1408584c2 0x22e15c8a468113 0x2362da84691219) (w 0x19c204bc857082d 0x814603409b817a 0xb9c1068341111e 0x1b2438c8978813f))) (q (q (w 0x28e140877e8143 0x1dfa052c2850efd 0x3a43bf40a78506 0x2d6143877e815b) (w 0x3ca05fc2890efd 0x3643bf40c384d6 0x33e06a877e819b 0x1dfa06ac0dd0efd)) (q (w 0x9f43bf40d981ca 0x386078877e81bb 0x1dfa072c2bb0efd 0xabc3bf40e98346) (w 0x3be12e877e81d7 0x1dfa078c25f0efd 0x9ac16340f3834a 0x3ee17d877e81eb)))) (q (q (q (w 0x1dfa054c26b0151 0x1b8c3bf41058272 0x45e181877e821b 0x1dfa091c9070efd) (w 0x242c3bf41279212 0x4ce501877e825f 0x1dfa09ac9770efd 0x28e43bf413994e2)) (q (w 0x53e417877e828b 0x1dfa0aac9150efd 0xa43bf41579106 0x5665e3877e8053) (w 0x2e6a0aec2450efd 0x9ac606415f84d6 0x59e4c5877e82c7 0x1dfa0b6cc4b0efd))) (q (q (w 0x26d43bf4171980a 0x5e6135861082ef 0x193a0c4c26b0361 0xc743bf418d84d6) (w 0x656158877e831f 0x1bd20ccc3330efd 0x16c43bf419f84d6 0x96012877e8347)) (q (w 0x1dfa0d2c45b0efd 0x23c3bf41a987fa 0x6b643e877e811f 0x6c63d180110f3d) (w 0x6c60d880010f59 0x1c4a0d9c12f0a1d 0x2c407e41b98886 0x3f62b788e08163)))))) (q (q (q (q (q (w 0x9e44a8809004d 0x1f520e0c5b3097d 0x15f405241cf8002 0x74e32d875a83a3) (w 0x75612982e91431 0x174444783950a91 0x4464341d785d6 0xe241e6809283bf)) (q (w 0x37c03b88170716 0xe0c280050006 0xcb2002c0570b45 0x214202bc5bd0c0e) (w 0x4fc01e40778b22 0xc6408a81d4807b 0x862c680208127 0xbac062803b11f9))) (q (q (w 0x814489403b9012 0x1c04321803a822b 0x59201dc5a30e12 0x160421484f504b6) (w 0x248401b8824827f 0x5962c88afa806f 0x2bf459d85050f01 0x756404847505d6)) (q (w 0x18a42f5888b01cd 0x57c2f540e78922 0x1f520afc5bd0ad2 0x59c01e41e18bfe) (w 0x78e2da873e82cf 0x14aa0f2c42517e9 0x1c020f4c52718be 0x2a242d1856f0fd2)))) (q (q (q (w 0x11c40df84fc83ff 0x256c0f186b70a06 0x261c2ba8913111e 0xbac2d988951012) (w 0x2e4065825307a6 0x78e47a82eb12d2 0xfbc44782090725 0x1a8c38c86ed17a2)) (q (w 0x225432186791142 0x2a0c236847f0d1e 0x16cc47a81e300f2 0x2020f1c3d305d6) (w 0x7e2040c13509f2 0x1c0440487090d52 0xf209ac70710ba 0x162405340f381e6))) (q (q (w 0x33c04280a4814f 0xfc053842e819f 0xf2053c11f0292 0x46c52a406780ce) (w 0x6e208dc43f0022 0x7bc01e41b981c6 0x26c11186b483df 0xbc35486430676)) (q (w 0x279c5a387030e12 0xbe05e82e90b46 0x29fc01b800f0129 0x1344269838c812b) (w 0x2360c5808c8137 0x73a022c61f0089 0x6dc0d841f98eea 0x80e36381ce8363))))) (q (q (q (q (w 0x2882020c5950081 0x164c04542058022 0x44618d81108117 0x7a2013c2eb004d) (w 0x12cc11441e98b2a 0x8362ca85228413 0xf209fc577027d 0x92c01e420f8582)) (q (w 0x85e15b803c842b 0xf210ec2490079 0x1ac01e406d80da 0x196032803c80d7) (w 0xf2074c0e90079 0x3ac01e4229856a 0x70e0e1803c81d7 0xf20e2c1c50079))) (q (q (w 0x73401e41c7838e 0x72e0e5803c839b 0xf20d0c1a10079 0x72401e41a7834e) (w 0x396072803c8393 0xf201cc0390079 0x7c401e41eb83d6 0xf60f6803c83e3)) (q (w 0xcea011c1db0045 0x16b20edc9950016 0x164421f81ed841e 0x168c2b885f6845f) (w 0x11e432042338cce 0x18dc343802d048e 0x304059877d0c5e 0x88c175808d0282)))) (q (q (q (w 0x85c2d4402d9532 0x20240c58134811b 0x217427083ab0e02 0x68401e41358e0e) (w 0x1b440980088283 0x3435c418b8452 0x168c01789e70e12 0x2bf2006c0bd05d2)) (q (w 0xf743b4402f88ea 0x2f6247834d0f5e 0x10240c480630361 0x9bc007819a8313) (w 0xb9412a8bd7001f 0x14b20d8c66d0c76 0x167c1ee8a691552 0x51c52780d2846f))) (q (q (w 0x34e37c81210296 0x8da0a3c2dd017d 0x22c00442378242 0x7b2045c58907c2) (w 0x294c53442398b1a 0x13fc0d3896a8477 0x91601c85ac847f 0xa2086c3530219)) (q (w 0x3a405f402981e6 0x85c2d640d981b2 0x8ee1ee823a8493 0x2920c5c1cb0315) (w 0x394099808501e6 0x1fe411681ee8267 0xaa40c981f0845b 0x70c10041938546))))))) (q (q (q (q (q (q (w 0x1bf419582630546 0xc6c0f181ce8497 0x556079815483c7 0x149a126c2e50ad9) (w 0x72c3ed424f8396 0x64e0c981ee84b3 0x96e152821103d5 0x1060208c031039)) (q (w 0x159410081a11355 0x158430a85c5071a 0x34212ec4ff0c26 0x1432061c2650186) (w 0x22068c54f0342 0x1fe212fc06700da 0x97a10cc2130432 0x3a4052426184ca))) (q (q (w 0x72409281a484d3 0x4040ed412581d6 0x2f6401341db8632 0x66c1194027849a) (w 0x27c45fd8bd90cde 0x1c044048643013e 0x3042d187090d52 0x1a1c12383c9004e)) (q (w 0x1c0c19d82230362 0x190c04f870710ba 0x1c2435487011012 0xe32013c2eb0b46) (w 0x76c3a0419b89a2 0x13602687f88363 0x215c40489a307d9 0x81c028423388ea)))) (q (q (q (w 0x2a3c110833b006e 0x1a6c35481430632 0x1e4428a85a30e12 0x62c0c94051967a) (w 0xea40e581210452 0x16543a0814389fe 0x14459e8b7b0317 0x15142c481e4840f)) (q (w 0x1d427f80d10656 0x1c4068c1cb0fb6 0x81c5bd87bb167a 0x8a43a0407180a2) (w 0x7a447580470326 0x72c2ca84ff0fb6 0x266405541e596f6 0x14403881e50f76))) (q (q (w 0x4642874051967a 0xc6441240718c1e 0x69c038869b01ee 0x168c21e80bb0e12) (w 0x13fc0bf87910e82 0x2dec02884cd167a 0x2ee444879080e3 0x14406487af00e2)) (q (w 0x62c01d87d480e3 0x2dec0388b3d01a2 0xee02880c90f5e 0x143447f85e1017d) (w 0x2fa028c4ff01e6 0x143c47f839f15ea 0x1c627f80f30a1a 0x2cf43c8802516f5))))) (q (q (q (q (w 0xd0c0ff40d18076 0x3cc286850f0a86 0x66c0b8418b89fe 0x1440bf88ff1236) (w 0x28a028c4ff01e6 0x1445bd40a381e2 0xec59e80e50faa 0x2c1a028c0d10516)) (q (w 0xd5c2688af915ee 0x143c0bf891b071a 0x2dec2ca84ff01e6 0x1442d084510516) (w 0x1f5459e803b01a2 0x3460c58b7a80a3 0x14423a803b167a 0x342028c0ab0f76))) (q (q (w 0xec59e805108ea 0x187402040518f76 0x832020c4cd0b2a 0xf4448832f016e) (w 0x84c10c85c307c6 0x6c08c81fb03fa 0x5fc1cf855706ae 0x94079850d0a1e)) (q (w 0x14402084cd09fe 0x2de5bd8b3d0076 0xa4c18780f70419 0x168c384869b051e) (w 0x9442c18589036a 0xd5c00d80b5007a 0xe7c2ab82130436 0x3cc286850f11fe)))) (q (q (q (w 0x2dc5bd8b3d09fe 0xec59e84cd0082 0x14406487af00a2 0x11c0c9401b8f42) (w 0x13fc3ed81e9007e 0x1ea01dc1cb0b2a 0x150400d403f830a 0x10609388fe8037)) (q (w 0x202459d83930ba5 0x29c09e404788ea 0x10e40ab80ad0bc6 0x1ee04a816e80a3) (w 0x21a02dc05b17b5 0x1ac004407b80f6 0x8a411b406580ca 0x11f409a406b8872))) (q (q (w 0x1c1c42e82f1142a 0x3bc0758268810f 0x22b4021409593c2 0x16f42448a810152) (w 0x84c0f5404389fe 0x99c10081a10a1a 0x182c07a80091502 0x149c21c836d0aca)) (q (w 0x3dc0da882d0866 0x1c2434d88251242 0x8fc1ee85970b42 0x168c18784ff0036) (w 0x5fc021862704ba 0x16843c88b7b09fe 0x6c59e83dd0b2e 0xe3420180088087)))))) (q (q (q (q (q (w 0x1f1c5bd80bd047e 0x10240218435021e 0x10e00d8b3d07ba 0x2fd41b682650011) (w 0x72c2cb89e10866 0x182c1328b4e814f 0x29c1d485270012 0x2dec11f84ff13c2)) (q (w 0xf742cb80430396 0x252021c01b167a 0x204c0d2800901c2 0x2560e580eb024a) (w 0x24053c1cd1739 0x1af42e18a81010a 0x3cc27f817f0a1e 0x2cf40218b7b047e))) (q (q (w 0x10e00d83dd0b2e 0x2a60fb89f50b6d 0x63c05280e913c1 0x49407580ef035a) (w 0x10e2a08042816b 0x2de00d84390e81 0x126c1ff834d16f5 0x38c01f40bd8036)) (q (w 0x1acc39684650e8a 0xcec51d84dd05ba 0x1c2438386a910ba 0x2f43df83190b46) (w 0x12a400d83dd0f22 0x134c268838d099a 0x136a01fc0b70086 0x2de2d187090d36)))) (q (q (q (w 0xa8a01fc03f0f22 0x8a4090806b0396 0x20dc301831480d7 0x2c342c38263089a) (w 0x126c02b841b083a 0x2f626984d1071a 0x3b44f080c31619 0x2f42008a870ffa)) (q (w 0x15c0358b3d0396 0xe3400d83dd0936 0x15e02184d309a2 0x1f52035c6bd13dd) (w 0x2dea01fc03f00ae 0x2b8c09880af00d6 0x13441c6849b0202 0x1d0400d804309a6))) (q (q (w 0xe3424d81570f22 0x6c02184d309a2 0xfc05a803f0faa 0x1ea01fc5970036) (w 0x21c34d86430632 0x1eec1f485a30e12 0x10c266803f0f22 0xfe3c880b70036)) (q (w 0x1af428781a10a89 0x6c5bd807509fe 0x134c26883dd167a 0xfe00d8043007e) (w 0xf7421c80ad1561 0x1c2435481b080af 0x2543c8806b8b46 0xe3401f8057167a))))) (q (q (q (q (w 0x6c02184d309a2 0x2640a9403f8a82 0x1e9a021c1830302 0xc9c3a74057984a) (w 0x21e01f87d680f7 0x256462832910f1 0x3fa041c2550105 0x1a94353865510ba)) (q (w 0x1d04107864a8133 0x201451840b59112 0xf140c8405380a6 0x12dc42681131282) (w 0x88402540b78636 0x157c2fc89410e46 0x10a025c31b096e 0x250439182250cd2))) (q (q (w 0x12ec0fa855d012a 0xf0c2ad884c8087 0x2d43eb4095896e 0x21e40298740816b) (w 0x231405b822f1642 0x4423984670f96 0x2d401a82e705be 0x2f0a029c79104a6)) (q (w 0xd4590865d0086 0x119c0ad80950106 0x1f5c0b1832108e6 0x85c34988a30f96) (w 0x10e3e9801100a6 0x1b6426f8bc310bd 0x120c25b83c30096 0x642025c31b0cfe)))) (q (q (q (w 0xcfc51d82e705be 0x1c84354885d0676 0x14e25688a90e46 0x213436e85170d2d) (w 0x179a05ac31b1712 0x26842de809b0942 0x20541ee85cb0fae 0x2d402540b7886e)) (q (w 0xc6c04a8053071e 0x2dc3c882530226 0x440ad85cb0f96 0x85c23288150952) (w 0x10c3e987a105ae 0x57c2a981788087 0x84423861b0136 0x862c880111072))) (q (q (w 0x15a025c4770eb1 0x12c232802100f6 0x8ea010c0430fa6 0x8bc025c18d033e) (w 0xf7421b8a0f150e 0x1f4c00885910042 0x2e9a010c4650086 0x206c49540438202)) (q (w 0x1e44029c21713c2 0x10dc1ee8a870fae 0x283c0768acb102a 0x15e1ee8591086e) (w 0x15a03dc2eb0215 0x283c057807b0826 0x14c0e4823a80af 0x42c3af874d13c2)))))))) (q (q (q (q (q (q (q (w 0x10dc2c88011006a 0x10dc1ee8a8700ae 0xbac50780af102a 0x14e3ea846508fa) (w 0x14c02bc4750f41 0x10a029c0210fa6 0x14c3ea404384a6 0xae406940218042)) (q (w 0x443e54053887e 0x1f1204dc7d300f7 0x14ec01040b58a6a 0x48402940218136) (w 0x283c543804a80a7 0x164400883dd086e 0x248c31087ba8097 0x2bec3dd409b8f42))) (q (q (w 0x8404d40b78b22 0x12a417580c68137 0x2bc3dd84cd0fae 0x2f63ea8815141e) (w 0x13d41d0813f0409 0x11630f8045099a 0x2d9205ec0bd0f41 0x26c05e40c38c3e)) (q (w 0x1e2a04dc02108ca 0x1eea05ec2171112 0x2ec3a040c78042 0x164435d80c68177) (w 0x2d8402f89b881a3 0x34e1758741018a 0x34c29d851b0fa1 0x26c06887d50022)))) (q (q (q (w 0xc6456c40d3818e 0x2a2070c79104a6 0x90438c88790a6a 0x2f140de81dd098a) (w 0xbac3c880e10632 0x11b400887cb0b66 0x14e0c3805308fe 0x14c3eb843b0185)) (q (w 0x26c23280d3030e 0x14e06380d10faa 0x20cc44a820b0381 0x2d8404186a10d46) (w 0xbac0b18321003a 0x11200ec0110f96 0x1e5a022c43b0022 0x1d1c062810b0492))) (q (q (w 0xbac2c8801d008a 0x37c004401d8876 0x97c0a5814d023e 0x740c3820f0236) (w 0x11fc063843b00a6 0x119404d80d10faa 0x11602587a0803b 0x12e008853b0f71)) (q (w 0x10ec2c88afb0fa9 0x12043ac40538f76 0x119402280530107 0x2d2022c01d0042) (w 0x27426584c70d7a 0x443e587a1102a 0x97c52b40538f76 0x2c4406b88c709d2))))) (q (q (q (q (w 0x16443d08815141e 0x1eec029820f087e 0x164402581ec80a7 0x10fc0b2404b887e) (w 0x26c04187d48137 0x7402280530096 0x763e9802108ca 0x1e9a010c0570fa9)) (q (w 0x3e402d40458f06 0xcfc0988137044e 0x7c37386a90cb2 0xc8425d897f05ce) (w 0x25c43c404b806a 0x2542b786df0aba 0x137400f82e705be 0xd419082e3137a))) (q (q (w 0x6ec230401f8976 0x14e02a87d2806b 0x74029801f0f95 0x10ec3dd87d30022) (w 0x1efa029c7d70fa6 0xa2c05d405592b2 0x1e4410b88a280af 0x1f4c21b87a100ae)) (q (w 0x1f4c21b829700a6 0x164405e85a880af 0x10dc39d861b0f36 0x1cec3cd80550876) (w 0x10ec21b801d00ae 0x4464380530fa6 0x7402540538fa6 0x2bc5a18a0e8097)))) (q (q (q (w 0x1e82025c7d30096 0x1ec3eb804b003e 0x1e4200fc01d0fa6 0x24ac17582170356) (w 0x188c3eb82970faa 0x13643e9801d003e 0x1dc3e9401f8e82 0x1e4200fc01f00a6)) (q (w 0x16442d68217002a 0x1f4c029801f0faa 0x563e981df0e82 0x7e3e98053016e) (w 0x256c38c86a916c1 0x12e3ea87d705d6 0x740258ab90f75 0x7c00a80530fa6))) (q (q (w 0x761458022802b 0x5600a822f0fa5 0x7e004811f1551 0x563e981df0029) (w 0x8e0f581d90ff1 0x141a025c0311741 0x1b141d383850dee 0x15627f824e80a7)) (q (w 0x72c15482610325 0x250a02bc2290b3a 0x1f5a03bc47d01fa 0x1ee3dd8759064e) (w 0x1d04041c1030861 0x1f4c3d780110f96 0x1e4204bc759002a 0x543d7809b8126)))))) (q (q (q (q (q (w 0x2a62d587a0813b 0x25c054809d0eb1 0x1ebc03d861b0002 0x1eba03dc7d3002a) (w 0x12d403b4097802a 0x25c3e587d511de 0x1ec3e98011002a 0x1f2a03bc7bb0eb2)) (q (w 0x1ebc3e980110106 0x77c3e9407b802a 0x1f54520809a8107 0x8c462b40978fa6) (w 0x5404987ae8137 0xba426c809a8127 0x25c04987910572 0x5403d87af0e82))) (q (q (w 0x1f5a03bc0770fa6 0x1dc3ac407b8462 0x1c9410e803c80ef 0x211c16e8042807b) (w 0x443e581f30fae 0x1c840f340438faa 0x10441c789330b72 0x56c25981730556)) (q (w 0x164c33d83a7039e 0x127c0218791042e 0x40c0e787a10faa 0x1dc00887cb11de) (w 0x1f4c00a87af0f76 0x12449340438106 0x5340a4818501ee 0x24e071820f04be)))) (q (q (q (w 0x24c34688870f21 0x38c13887851342 0x127c0218741171e 0x1f2c3dd87d50f42) (w 0x1ebc0e780770022 0x4a2021c0150fa6 0xf2049c0e702d2 0xe441e7850900ca)) (q (w 0x20ec1da84fb0942 0x5a40e285770af6 0x24c19c80590b4e 0x110413886210932) (w 0x1e4201ec2ff01da 0x16bc01e801d032e 0x10c3e987d500ee 0x1ebc0e787a1025a))) (q (q (w 0x38c3a0401d802a 0x743d087d505fe 0x543d781cf0086 0x1eba00ec0770fa6) (w 0x14a01ec015096a 0xf404484790206 0x7447782eb00e6 0x1ebc3e980110f96)) (q (w 0xaaa01ec7bb002a 0x52400180f70092 0x36c200825f0116 0x244044879108ca) (w 0x2e3c0ad820f096a 0x38c00e82eb07d2 0x1f2c47780770e82 0x1eec3d787d30022))))) (q (q (q (q (w 0x1e42001c015007a 0xc01a80438d1a 0x1d0400e80110f96 0xfa401e87d3171e) (w 0xd610781b88007 0x1f5a009c1090025 0x1d0422080131572 0x213c03d4013806a)) (q (w 0x11040098791042e 0xc00a87af05d6 0x321c00e87d300ee 0xe02001c7d30022) (w 0x2e845d48061078e 0x1f841b18b190956 0xf4c35786cd0dbe 0x11a009c62d0c8e))) (q (q (w 0x1bcc00981d505ea 0x94c0df8b390d3e 0x2e44cc82eb07a6 0x1b7c58140138196) (w 0x68445f824a806b 0x25cc3e28513034e 0x2cec01783430a86 0x1e4401a88571012)) (q (w 0x80c3eb80790026 0x8400887cb11de 0x543d787a107a6 0xa5c3e9820f05d6) (w 0xc00e85cb0f76 0x6bc3d740138106 0x1e42017c01d002a 0x1f2c477870d011a)))) (q (q (q (w 0xc3d082eb0022 0x163400e80150f5e 0x1f4c01787d70c3e 0x40c186401d8026) (w 0x1f2c00187a1003a 0x543d787d30022 0x1d040f18042803b 0xbc11c87d6805f)) (q (w 0x7429d8741088e 0x4c3e587af0f42 0x1f4c00880150006 0x4e2ce80548007) (w 0x1eec3eb80050005 0x762a08002802b 0x2cc083804b0d89 0x9c1118017005a))) (q (q (w 0x7841758a99013e 0x190c32c86a90f6a 0x217438088090e12 0xfc3d785a30e0e) (w 0x62400187d5002a 0xc00a803f0f5e 0x5e0db87ce802b 0x14dc00185410029)) (q (w 0x563a087bb0006 0xf7c2a282150281 0x158c5d7800700fe 0x15412c81e900ea) (w 0x72c2ca84ff047e 0x360068002800f 0x12bc17382df0065 0x1a6c12988d31506))))))) (q (q (q (q (q (q (w 0x168c38486430cb2 0xa013c4ff0006 0x9c400c402d80d6 0x6621a83dd04ae) (w 0x2bc0628b670f41 0x4dc4e6805a805f 0x1e8410f88f70ce2 0x1e440e580191856)) (q (w 0xbc5bd84ff004e 0x543ea800d0eb2 0x196435487cb0b36 0x1f5c2d187090c86) (w 0x1aa40348003007e 0xfc3eb85a30e12 0xa006c01d0006 0x20f43d74019833a))) (q (q (w 0xddc02740278006 0x7a4394802b0486 0x1aa43e284ff000e 0x168c38486430cb2) (w 0x1ebc1f887d505d6 0x1f5c29e81cb0006 0x2cc0168791004e 0x1e843e580190182)) (q (w 0x343d780150192 0x1c2432c805d0006 0xc00687af0b46 0x1e3a080030a6e) (w 0x363c4803f0f2d 0x2bb200ac4570669 0x1eba00cc2e7022a 0x2dec0014027810e)))) (q (q (q (w 0x15c08e836e8057 0x4c12c81430776 0xac3e580070b3a 0x149c2ac8322805b) (w 0x251401b81b50066 0x1a6c32188330032 0xc6c38486ff0d52 0x13fc01387910b46)) (q (w 0x1ebc2cd8003007e 0x663e5802b005a 0x21b2016c2290075 0x7c2017c7090d36) (w 0x30ac1dd8baf18fe 0x16740e5801304b2 0x4e01684ff0452 0x4c001802f0b45))) (q (q (w 0x6401580070812 0x4e0018375000f 0x75c2b8800f0ccd 0x2fec189866f0dda) (w 0x5c175828d013e 0x1c2432186a90a02 0x4c2d187011012 0xc00c80070812)) (q (w 0x740018b3d0a2a 0x4cc0e8801e8007 0x10e405680f301ca 0x1e001810d07ba) (w 0x18341b483970011 0x1504003400f8b36 0xc3ea81570912 0x5f42c880508027))))) (q (q (q (q (w 0x1a00bc003028a 0x43400787cd0a76 0x10e41ee81570912 0x1f540098003002e) (w 0x1f5403187ae800f 0xa2009c007001f 0x2c7c3c840178006 0x1f5a00cc7d30456)) (q (w 0x1f4c222817d161e 0x4c00187af0032 0x442003c7d5000e 0x424500831b0016) (w 0x23c2ee8a808017 0x652009c003010a 0x13fc5308013014e 0xf740798b3d0b36))) (q (q (w 0x150400787d50006 0x4e0018244801f 0x1f4c00cc4370b22 0x3c3e9401d801e) (w 0x7600e81df001f 0xbfc2d780dd0671 0x1c3a0401f8006 0x48c11a825a8053)) (q (w 0x3bc0b381550102 0xc01c80f30b26 0x1fd436e80148057 0x1e445da81091002) (w 0x1f2c25980b106be 0x5dc01587bb0eb2 0xa400880070072 0x3c00f801d0f5e)))) (q (q (q (w 0x3c0ef80030faa 0x14ec01c8688800f 0x3c3ea80070006 0xc01c85a8800f) (w 0x4400387ca802b 0x238c2874007801e 0x3cc00385cb14c2 0x4bc05f8b3d0006)) (q (w 0xc07280ad01e6 0x1d043e985410fa6 0x21406a80a4801f 0x1c2435481da803b) (w 0x3e007801f8b46 0x1f4a00ec0030039 0xa63c8800f801e 0x7ac0f782110cc5))) (q (q (w 0xae00181c901d6 0x59c00e81a30012 0x7607780f301d6 0xa42a0802d8006) (w 0x3c00e87928053 0x1f3429d80030052 0xa40078793004a 0x77c00c400f8006)) (q (w 0xd3457a4019801e 0x15e4634801d8a1a 0x3cc01c801302b2 0xc00780070b96) (w 0x6cc097801c8053 0x7600180070b96 0x1c4200cc0190f5d 0x1d02017c1bb00be)))))) (q (q (q (q (q (w 0x232200bc00f002e 0x5d432b80230d4e 0x74057806f0262 0x4400385cb0212) (w 0x6a400b82dd0032 0x3c01c802901e6 0x3a003c7910006 0xb2003c00703be)) (q (w 0x1e007800703be 0x3e004806d0459 0x1d0c00d80050e8d 0xc00380e5002f) (w 0x48c05182008033 0x1fe40f78117038a 0x48a00ec00300ce 0x1b406c81ef038e))) (q (q (w 0x33c00e8009001e 0x3cc3ea800f8006 0xc26c86250032 0x8e59e87d2803b) (w 0xc00385cb00e2 0x1f4a00cc019003a 0x5c00380190036 0x140064017800e)) (q (w 0x1f4c2a08016800b 0x6c00587a6801b 0xacc62880448017 0x600d800b0002) (w 0xbcc2d182090e0d 0x6c00087870f2e 0x400f80048003 0x13c2000c007001a)))) (q (q (q (w 0x43e940059396 0x1e840b580aa8003 0x2e00180070e82 0x2006c0070f41) (w 0x1f43d740178016 0x5c2e58021045e 0x1e843c880010e82 0x443e5853b000e)) (q (w 0x10405f40178002 0x51a00dc2dd0033 0xc644e987df015e 0x1200ec0030132) (w 0x1a9c32a885d0602 0x6c19d40058d4a 0x268418d8095000a 0x1c0798039002a))) (q (q (w 0xc0e787af0b22 0x1e8400887cb005e 0xe400e4005800e 0x1c3d0847501e6) (w 0x400b8791000a 0x40088c870006 0xc00380188003 0x5e00180ee800b)) (q (w 0x4ea00cc00301f5 0xc082401b8006 0xa60018122803b 0x572016c0030271) (w 0xc0b6402f8006 0xd6001816a8067 0x332012c0030049 0xc0a740378006))))) (q (q (q (q (w 0xf6001817c8077 0xe201fc0030331 0xc07940398006 0x10e00180e48083) (w 0x33a022c00301d5 0xc0b340478006 0x12e00181548093 0x1c2027c0030249)) (q (w 0x2c01140038006 0x1bbc30b400b8a2a 0x1454117802280a3 0x1c019801a8047) (w 0x1eba00dc0430082 0x6c3e980c90046 0x1d0400087bb001a 0xd402887ae8037))) (q (q (w 0x1f4c01e8c570636 0x1d0400d81bb0a72 0x12005c0010016 0x10c530800f0bc2) (w 0x1f4c3a085410082 0x1600587cb0022 0x150400380430005 0x1d0400887d3000a)) (q (w 0x1eea001c00b0f96 0x7c00140018002 0x164421d8012800b 0x14007c7d30017) (w 0x17c3b040058002 0x1600180050376 0x1f2c008806b0fa5 0x16001812d000a)))) (q (q (q (w 0x9c3eb851b0fa5 0x160008409000a 0x73c1e9810912a9 0x5200dc0070f42) (w 0x1f5c2c6861f0a76 0x1f4c00887cb0036 0x1e8400287af0192 0x1e4400380030002)) (q (w 0x112c01980128003 0xe01c8041000e 0x1c39b802b0075 0x11402580490082) (w 0x167c12d40058002 0x70c00281cf0f5e 0x10400b87d50052 0x160008049008a))) (q (q (w 0x1f6401481c304b5 0x1240228041002e 0x1aa458040138002 0x168c5a3870901ee) (w 0x2bc02482dd002e 0x5600080450096 0x1efc3ae8a05139d 0x26840e180290032)) (q (w 0x2c00e825b1336 0x5c2cf80150026 0x402480450082 0x73c3d7800d000a) (w 0x11c0044005801a 0x40228041005e 0x124020802b0e82 0x13409b400b8002))))))))) (q (q (q (q (w 0x1c0c384823d0cb2 0x12416e80410b46 0x4022804b015e 0xc435b40138016) (w 0x58422a817b02a2 0x146450987b50786 0x28432986df0cc2 0xfc01082330eb2)) (q (w 0x12416e80070f76 0x172c022804b015e 0x13c002800d0016 0x3e009800f0002) (w 0x1ef41e9847514a1 0x4b400140158f62 0x34009800f002a 0x22001c0050016))) (q (q (w 0x12c00b802d006e 0x1f82004c001008a 0x20040b0884102f6 0x7e436486bf0cc2) (w 0xac00481d30902 0x1c3d887cd07a6 0x12416e8041004a 0x4022804b015e)) (q (w 0x4c0078003000a 0x4aa003c00b001a 0x1ebc3eb803f07a6 0xc0038b530056) (w 0x104002800d001e 0x11402580af0092 0x40128c870002 0xe29987ca8003)))) (w 0x2dea002c0010f89 0x12000c7d30002 0x80110006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2715444 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),Z3242⟩,⟨(R Z298 u69 69),(R Z1336 u122 122),Z2348,Z3524⟩,⟨(R u15 Z518 15),Z1543,Z2541,Z3859⟩,⟨(R (R u15 Z748 15) u16 16),(R (R u36 Z1840 36) u44 44),(R u121 Z2940 121),Z4047⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),Z2205,Z3302⟩,⟨(R u65 Z441 65),Z1381,Z2375,Z3614⟩,⟨Z548,(R u32 (R u15 Z1563 15) 32),Z2636,Z3885⟩,⟨Z922,(R u101 Z1938 101),Z3052,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1193 32),Z2261,Z3337⟩,⟨Z473,Z1440,Z2399,Z3708⟩,⟨Z606,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 (R u36 Z2667 36) 52),(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z959 u17 17),(R u101 Z2000 101),(R u121 Z3138 121),Z4140⟩⟩,⟨⟨Z162,(R u121 Z1271 121),(R u101 Z2322 101),Z3458⟩,⟨Z497,(R u32 Z1503 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨(R Z694 u16 16),(R u36 Z1774 36),(R (R Z2829 u53 53) u56 56),Z4017⟩,⟨(R Z1010 u28 28),(R u121 Z2100 121),Z3199,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1080 21),Z2170,Z3251⟩,⟨Z396,(R Z1340 u122 122),Z2361,Z3563⟩,⟨Z522,(R Z1547 u96 96),Z2586,Z3864⟩,⟨Z818,(R u101 Z1891 101),(R u121 Z2944 121),Z4055⟩⟩,⟨⟨Z87,(R u21 Z1140 21),Z2217,Z3317⟩,⟨(R u65 Z449 65),Z1391,Z2382,Z3619⟩,⟨(R Z560 u79 79),(R u15 Z1573 15),(R Z2643 u116 116),(R (R Z3914 u56 56) u120 120)⟩,⟨Z927,(R u37 Z1959 37),(R (R Z3100 u116 116) u122 122),Z4124⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R Z2270 u100 100),Z3375⟩,⟨Z478,(R Z1446 u96 96),Z2411,Z3715⟩,⟨Z615,(R u36 Z1727 36),(R (R Z2776 u53 53) u56 56),Z3943⟩,⟨Z970,Z2026,(R Z3155 u117 117),Z4147⟩⟩,⟨⟨Z178,(R Z1282 u81 81),Z2332,Z3467⟩,⟨Z501,(R u32 Z1512 32),Z2471,Z3769⟩,⟨Z709,Z1808,(R (R Z2855 u117 117) u120 120),Z4027⟩,⟨Z1027,Z2117,(R Z3206 u122 122),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3259⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),Z2367,Z3570⟩,⟨(R u15 Z529 15),(R u32 Z1554 32),(R Z2592 u122 122),Z3874⟩,⟨Z894,(R u37 Z1908 37),(R u121 Z3028 121),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1158 85),Z2221,Z3322⟩,⟨Z460,Z1423,Z2387,Z3654⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1602 u79 79) u96 96),(R u52 Z2649 52),Z3922⟩,⟨(R Z932 u81 81),(R u37 Z1972 37),Z3105,Z4130⟩⟩,⟨⟨Z149,Z1235,(R Z2275 u100 100),Z3432⟩,⟨Z484,(R u85 Z1482 85),Z2420,Z3722⟩,⟨(R u15 Z619 15),Z1757,Z2798,Z3951⟩,⟨Z981,Z2064,(R (R Z3181 u58 58) u64 64),Z4153⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1312 u28 28) u58 58),Z2339,Z3495⟩,⟨Z505,(R u32 Z1516 32),Z2479,Z3816⟩,⟨Z719,(R (R Z1814 u97 97) u100 100),(R u57 Z2925 57),Z4033⟩,⟨(R Z1040 u116 116),(R Z2142 u58 58),Z3211,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1109 85),Z2200,Z3263⟩,⟨(R u1 Z417 1),Z1369,Z2371,Z3578⟩,⟨Z541,(R u32 (R u15 Z1559 15) 32),(R u52 Z2604 52),Z3879⟩,⟨Z903,(R u101 Z1933 101),(R u121 Z3038 121),Z4114⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),Z2253,Z3328⟩,⟨Z469,Z1430,(R u15 Z2391 15),Z3666⟩,⟨Z594,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2656 52),Z3930⟩,⟨Z944,(R u101 Z1995 101),(R u57 Z3117 57),Z4134⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1248 57),(R u101 Z2307 101),Z3439⟩,⟨Z491,(R u85 Z1493 85),Z2435,Z3749⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1761 u97 97) u100 100),Z2806,(R (R Z3957 u56 56) u120 120)⟩,⟨(R Z988 u81 81),(R u57 Z2076 57),Z3188,Z4165⟩⟩,⟨⟨Z287,Z1322,Z2343,Z3517⟩,⟨(R u15 Z513 15),Z1525,Z2484,Z3830⟩,⟨Z723,(R u36 Z1825 36),(R u121 Z2936 121),Z4041⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,(R (R Z3236 u59 59) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,(R Z2167 u122 122),Z3245⟩,⟨Z333,(R Z1337 u122 122),Z2354,Z3525⟩,⟨(R u15 Z519 15),Z1544,Z2548,Z3860⟩,⟨(R (R u15 Z749 15) u16 16),(R u37 Z1873 37),(R u121 Z2941 121),Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),Z2207,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u65 Z443 65),Z1388,Z2376,Z3615⟩,⟨Z554,Z1566,Z2639,Z3886⟩,⟨Z923,(R u101 Z1939 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4121⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1196 32),Z2262,Z3339⟩,⟨Z474,(R Z1441 u96 96),(R u15 Z2401 15),Z3710⟩,⟨Z609,Z1712,Z2753,Z3937⟩,⟨Z967,(R u36 Z2016 36),(R u121 Z3143 121),Z4141⟩⟩,⟨⟨Z172,(R u121 Z1274 121),Z2325,Z3460⟩,⟨Z498,(R u32 Z1504 32),Z2462,Z3762⟩,⟨(R Z697 u16 16),Z1782,Z2849,Z4018⟩,⟨Z1017,(R u121 Z2102 121),Z3200,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3252⟩,⟨Z401,Z1341,Z2362,Z3564⟩,⟨(R u15 Z524 15),(R Z1548 u96 96),(R (R Z2588 u116 116) u122 122),Z3866⟩,⟨Z821,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z4056⟩⟩,⟨⟨Z88,(R u21 Z1145 21),Z2218,Z3318⟩,⟨(R u65 Z450 65),Z1392,Z2383,Z3620⟩,⟨(R Z564 u79 79),Z1592,(R Z2644 u116 116),Z3915⟩,⟨Z928,(R u37 Z1960 37),(R Z3101 u122 122),Z4125⟩⟩,⟨⟨Z139,Z1220,(R Z2271 u100 100),Z3378⟩,⟨Z479,Z1447,Z2413,Z3716⟩,⟨Z616,Z1729,(R (R Z2777 u53 53) u56 56),Z3944⟩,⟨Z971,(R u36 Z2029 36),Z3158,(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨Z179,Z1288,Z2333,Z3488⟩,⟨Z502,(R u32 Z1513 32),Z2473,Z3780⟩,⟨Z712,Z1810,(R (R Z2856 u117 117) u120 120),(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z1037 u116 116),(R (R Z2138 u44 44) u58 58),(R Z3207 u122 122),(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1106 85),(R Z2196 u59 59),Z3260⟩,⟨Z405,(R (R Z1365 u28 28) u59 59),Z2368,Z3572⟩,⟨(R u15 Z530 15),(R u32 (R u15 Z1556 15) 32),(R (R Z2593 u116 116) u122 122),Z3875⟩,⟨Z897,(R u37 Z1911 37),(R u121 Z3029 121),Z4062⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),Z2222,Z3323⟩,⟨Z462,Z1424,Z2388,Z3661⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1603 u79 79) u96 96),(R u52 (R u36 Z2650 36) 52),Z3923⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R u57 Z3106 57),Z4131⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1239 57),(R u37 Z2278 37),Z3433⟩,⟨Z486,(R u85 Z1487 85),Z2425,Z3724⟩,⟨(R Z643 u5 5),Z1758,Z2799,Z3952⟩,⟨Z982,(R u57 Z2067 57),(R (R Z3184 u58 58) u64 64),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1314 u28 28) u58 58),Z2340,Z3500⟩,⟨Z506,Z1517,Z2480,Z3817⟩,⟨Z720,(R u52 (R u36 Z1821 36) 52),(R u57 Z2928 57),Z4034⟩,⟨(R Z1041 u116 116),(R (R Z2143 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1111 85),Z2201,Z3291⟩,⟨(R u65 Z434 65),Z1370,Z2372,Z3579⟩,⟨Z542,(R u32 Z1560 32),Z2613,Z3880⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),(R u121 Z3039 121),Z4115⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),Z2255,Z3329⟩,⟨Z470,Z1434,(R u15 Z2392 15),Z3668⟩,⟨Z598,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u52 (R u36 Z2657 36) 52),Z3931⟩,⟨Z945,(R u101 Z1996 101),(R u57 Z3118 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1251 57),(R u101 Z2310 101),Z3446⟩,⟨Z492,Z1496,(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨Z671,Z1765,Z2823,Z3958⟩,⟨Z989,(R u57 Z2080 57),Z3192,Z4166⟩⟩,⟨⟨Z288,Z1325,Z2344,Z3519⟩,⟨Z515,Z1532,Z2487,Z3835⟩,⟨(R u15 Z737 15),(R u52 (R u36 Z1830 36) 52),(R u121 Z2937 121),Z4042⟩,⟨(R u85 Z1060 85),Z2156,Z3239,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R Z2168 u122 122),Z3246⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1338 u122 122),Z2356,Z3545⟩,⟨Z520,Z1545,Z2560,Z3861⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),Z4049⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1132 21),Z2211,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z446 65),Z1389,Z2377,Z3616⟩,⟨Z558,Z1571,(R Z2641 u116 116),Z3895⟩,⟨Z924,(R u101 Z1941 101),Z3097,Z4122⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1199 32),Z2265,Z3341⟩,⟨Z475,(R Z1442 u96 96),(R u15 Z2402 15),Z3712⟩,⟨Z612,(R u36 Z1723 36),Z2770,Z3938⟩,⟨Z968,Z2020,(R u121 Z3144 121),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨Z173,(R u121 Z1277 121),Z2329,Z3463⟩,⟨Z499,Z1507,Z2466,Z3763⟩,⟨Z698,Z1785,Z2850,Z4023⟩,⟨Z1020,(R u121 Z2106 121),Z3204,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3257⟩,⟨Z402,Z1352,Z2365,Z3566⟩,⟨(R u15 Z525 15),(R Z1550 u96 96),(R (R Z2589 u116 116) u122 122),Z3868⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3026 121),Z4057⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1156 85),Z2219,Z3319⟩,⟨Z455,Z1393,Z2385,Z3651⟩,⟨Z565,Z1597,(R Z2645 u116 116),Z3916⟩,⟨Z929,(R u37 Z1961 37),(R (R Z3102 u116 116) u122 122),Z4126⟩⟩,⟨⟨Z141,(R (R Z1230 u96 96) u120 120),(R Z2273 u100 100),Z3412⟩,⟨Z480,(R u85 Z1475 85),Z2414,Z3718⟩,⟨Z617,Z1755,Z2796,Z3945⟩,⟨Z972,(R (R Z2058 u100 100) u120 120),(R (R Z3179 u58 58) u64 64),Z4151⟩⟩,⟨⟨Z181,(R (R Z1310 u28 28) u58 58),Z2335,Z3489⟩,⟨Z503,(R u32 Z1514 32),Z2475,Z3810⟩,⟨Z717,Z1811,(R u57 Z2923 57),Z4031⟩,⟨(R Z1038 u116 116),(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122),(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1107 85),Z2197,Z3261⟩,⟨(R u1 Z408 1),(R (R Z1366 u28 28) u59 59),Z2369,Z3574⟩,⟨(R u15 Z531 15),(R u32 Z1557 32),Z2594,Z3876⟩,⟨Z898,(R u37 Z1913 37),(R u121 Z3036 121),Z4063⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1166 85),Z2250,Z3325⟩,⟨Z463,Z1428,(R u15 Z2389 15),Z3663⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z1604 u79 79) u96 96),(R u52 Z2651 52),Z3924⟩,⟨Z936,(R u101 Z1986 101),(R u57 Z3111 57),Z4132⟩⟩,⟨⟨Z155,(R u57 Z1242 57),(R u37 Z2291 37),Z3434⟩,⟨Z488,(R u85 Z1488 85),(R Z2430 u79 79),Z3742⟩,⟨Z650,(R (R Z1759 u97 97) u100 100),(R (R Z2802 u117 117) u120 120),Z3953⟩,⟨(R Z983 u81 81),(R u57 Z2070 57),Z3186,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R Z271 u5 5),Z1316,Z2341,Z3505⟩,⟨Z509,Z1518,Z2482,Z3820⟩,⟨Z721,(R u36 Z1822 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩,⟨(R u21 Z1044 21),Z2144,(R (R Z3233 u59 59) u64 64),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1112 85),Z2203,Z3293⟩,⟨(R u65 Z437 65),Z1372,Z2373,Z3602⟩,⟨Z546,(R u32 (R u15 Z1561 15) 32),Z2632,Z3881⟩,⟨Z920,(R u101 Z1936 101),(R u121 Z3040 121),Z4116⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2256,Z3331⟩,⟨Z471,Z1435,Z2394,Z3670⟩,⟨Z600,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u52 (R u36 Z2661 36) 52),Z3932⟩,⟨Z954,(R u101 Z1997 101),(R u121 Z3132 121),Z4138⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1265 121),(R u101 Z2316 101),Z3449⟩,⟨Z495,Z1500,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758⟩,⟨Z678,(R u36 Z1770 36),Z2824,Z3959⟩,⟨Z990,(R u121 Z2093 121),Z3193,Z4167⟩⟩,⟨⟨Z290,Z1326,Z2345,Z3521⟩,⟨Z516,Z1533,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3854⟩,⟨(R u15 Z743 15),(R u36 Z1831 36),(R u121 Z2938 121),Z4043⟩,⟨(R u85 Z1062 85),Z2158,Z3240,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),(R Z2169 u122 122),Z3247⟩,⟨Z391,(R Z1339 u122 122),Z2358,Z3546⟩,⟨Z521,Z1546,(R Z2566 u58 58),Z3863⟩,⟨Z816,(R u101 Z1889 101),(R u121 Z2943 121),Z4054⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),Z2214,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z447 65),Z1390,Z2379,Z3618⟩,⟨(R Z559 u79 79),(R u15 Z1572 15),(R Z2642 u116 116),Z3900⟩,⟨Z925,Z1957,(R (R Z3099 u116 116) u122 122),Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u56 56),Z2268,Z3352⟩,⟨Z476,(R Z1443 u96 96),Z2409,Z3713⟩,⟨Z614,(R u36 Z1726 36),Z2773,Z3939⟩,⟨Z969,(R u36 Z2022 36),(R u121 Z3150 121),Z4146⟩⟩,⟨⟨Z175,(R u121 Z1280 121),Z2330,Z3465⟩,⟨Z500,(R u32 Z1511 32),Z2468,Z3764⟩,⟨Z700,(R Z1791 u33 33),Z2851,Z4024⟩,⟨Z1023,(R Z2112 u97 97),(R Z3205 u122 122),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3258⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),Z2366,Z3569⟩,⟨Z528,Z1553,(R (R Z2591 u116 116) u122 122),Z3873⟩,⟨Z883,(R u37 Z1907 37),(R u121 Z3027 121),Z4058⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),Z2220,Z3321⟩,⟨Z459,Z1422,(R u15 Z2386 15),Z3653⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1600 u79 79) u96 96),Z2646,Z3918⟩,⟨(R Z930 u81 81),(R u37 Z1962 37),(R (R Z3104 u116 116) u122 122),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z146,(R (R Z1232 u96 96) u120 120),(R Z2274 u100 100),Z3417⟩,⟨Z481,(R u85 Z1481 85),Z2416,Z3719⟩,⟨Z618,Z1756,Z2797,Z3950⟩,⟨Z980,(R (R Z2060 u100 100) u120 120),(R (R Z3180 u58 58) u64 64),Z4152⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1311 u28 28) u58 58),Z2336,Z3491⟩,⟨Z504,(R u32 Z1515 32),Z2477,Z3813⟩,⟨Z718,(R (R Z1813 u97 97) u100 100),(R u57 Z2924 57),Z4032⟩,⟨(R Z1039 u116 116),(R (R Z2141 u44 44) u58 58),(R Z3210 u122 122),(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1108 85),Z2198,Z3262⟩,⟨(R u1 Z411 1),Z1368,Z2370,Z3575⟩,⟨Z532,(R u32 Z1558 32),(R u52 Z2601 52),Z3878⟩,⟨Z901,(R u101 Z1932 101),(R u121 Z3037 121),Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2252,Z3327⟩,⟨Z465,Z1429,Z2390,Z3665⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u52 (R u36 Z2655 36) 52),Z3929⟩,⟨Z941,(R u101 Z1987 101),(R u57 Z3112 57),Z4133⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1245 57),(R u101 Z2304 101),Z3437⟩,⟨Z489,(R u85 Z1490 85),(R Z2432 u79 79),Z3746⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1760 u97 97) u100 100),(R (R Z2803 u117 117) u120 120),Z3954⟩,⟨(R Z985 u81 81),(R u57 Z2074 57),Z3187,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z284,Z1317,Z2342,Z3510⟩,⟨Z512,Z1519,Z2483,Z3823⟩,⟨Z722,(R u52 (R u36 Z1824 36) 52),(R u121 Z2935 121),Z4040⟩,⟨(R u21 Z1046 21),Z2148,(R (R Z3234 u59 59) u64 64),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1129,Z2204,Z3296⟩,⟨(R u65 Z440 65),Z1375,Z2374,Z3613⟩,⟨Z547,(R u32 Z1562 32),Z2633,Z3883⟩,⟨Z921,(R u101 Z1937 101),(R u121 Z3041 121),Z4117⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2259,Z3333⟩,⟨Z472,Z1436,(R u15 Z2398 15),Z3707⟩,⟨Z604,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 (R u36 Z2663 36) 52),Z3933⟩,⟨Z956,(R u101 Z1998 101),(R u121 Z3137 121),Z4139⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1268 121),(R u101 Z2320 101),Z3454⟩,⟨Z496,(R u32 Z1501 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3759⟩,⟨Z690,(R u36 Z1773 36),Z2826,Z3960⟩,⟨Z1001,(R u121 Z2096 121),Z3198,Z1001⟩⟩,⟨⟨Z293,Z1328,Z2346,Z3522⟩,⟨(R u15 Z517 15),Z1536,(R u121 Z2516 121),Z3858⟩,⟨(R (R u15 Z747 15) u16 16),(R u52 (R u36 Z1837 36) 52),(R u121 Z2939 121),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),Z3241,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
