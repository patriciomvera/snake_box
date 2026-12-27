import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1597547) (lf 286725) (lf 286725)) (lf 7449600047) (lf 15101206735) (lf 2056403)) (node (lf 7674638256168252850316) (lf 136902151184565) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 794657) (lf 69823350956079) (lf 1859683) (lf 3277149)) (node (lf 1035923583015338118) (lf 14027382981) (lf 16712016041) (lf 14362632278))) (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 11215908654132681343016) (lf 6107619411) (lf 16712130791)) (node (lf 5704425477) (lf 12819325107) (lf 139103053766869) (lf 3195157)) (node (lf 123708011454609) (lf 35738289143840) (lf 9003074085041039229124) (lf 3252619)) (node (lf 101716705222823) (lf 876623) (lf 16980484325) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 126459138850916) (lf 11208351879) (lf 11208351879)) (lf 12953460881) (lf 121510330671253) (lf 16980599003)) (node (lf 2147647496) (lf 33538661785629) (lf 53332690034775) (lf 3178801)) (node (lf 55528894341157) (lf 1614019) (lf 131407143297191) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 17114718415) (lf 123157382692916))) (node (node (node (lf 86321394720901) (lf 17047576702) (lf 86321394720901) (lf 86321394720901)) (lf 32988905898004) (lf 2040021) (lf 1139548160517701820)) (node (lf 121506840682645) (lf 139101174472877) (lf 140202833862875) (lf 3227975)) (node (lf 8412526040113556504708) (lf 125908377182341) (lf 136904835916005) (lf 126454307012636)) (node (lf 7315234853) (lf 7449731143) (lf 1007699) (lf 15772155968)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 15101206733) (lf 9224480056518695862450)) (node (lf 5570207763) (lf 1116998273120764072) (lf 53332555767837) (lf 3227907)) (node (lf 4362346525) (lf 516143) (lf 8634112179769926238370) (lf 3211625)) (node (lf 57727112241189) (lf 1712325) (lf 909419) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 14362173526) (lf 10000375941) (lf 10000375941)) (lf 11879702697) (lf 14295916691) (lf 16577781975)) (node (lf 46732801122309) (lf 1548349) (lf 123709890928797) (lf 3227941)) (node (lf 417827) (lf 106115557171377) (lf 9003074083391570215076) (lf 85771570872336)) (node (lf 6789194545579406164104) (lf 1794253) (lf 16980484269) (lf 125355600674856))) (node (node (node (lf 1140924423) (lf 138553766936676) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 51682885648454) (lf 16846119099)) (node (lf 2147647496) (lf 95509714830349899919622172) (lf 69825498701911) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 8781695141208057757862) (lf 139647641436176)) (node (lf 1433763) (lf 15906513101) (lf 140203773452463) (lf 15772057652))) (node (node (lf 918828892453707908) (lf 103915996881045) (lf 6376104027) (lf 69827243532351)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 140202699579599) (lf 3195211)) (node (lf 2751782919) (lf 47834057990151) (lf 1908967) (lf 138548935098396)) (node (lf 15906250925) (lf 4058707078566841466894) (lf 679987) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 1843409) (lf 16712114357)) (node (lf 3556941843) (lf 1531963) (lf 68725718556749) (lf 3326211)) (node (lf 53330676293661) (lf 140200686117039) (lf 59930430971973) (lf 3195245)) (node (lf 57727649128485) (lf 1712265) (lf 1958123) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 106114751766697) (lf 51132995624981) (lf 2056315)) (node (lf 117110136283283) (lf 33539064504349) (lf 139103053717709) (lf 3211559)) (node (lf 1466531) (lf 869299194305052832) (lf 57731273252903) (lf 105562780467216)) (node (lf 8560118009301034123400) (lf 1925327) (lf 9298226494919463764140) (lf 136350717116456))) (node (node (node (lf 9740061023700435124228) (lf 136354877866086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550840499) (lf 14967038151) (lf 68727664902204)) (node (lf 119857237680274) (lf 139101174472891) (lf 8523620447) (lf 3350935)) (node (lf 125906229469349) (lf 11953868503918561476612) (lf 1908841) (lf 98966515908636)) (node (lf 1925307) (lf 15906611405) (lf 15906513073) (lf 12885450816))) (node (node (lf 113809185431687) (lf 9002839869819446395028) (lf 14832853203) (lf 69827176415294)) (node (lf 51679194202126) (lf 1564735) (lf 53332690051105) (lf 3342667)) (node (lf 6912532487) (lf 14430101703) (lf 15638257833) (lf 12885426211)) (node (lf 15906349229) (lf 14027448463) (lf 2007267) (lf 15033172035)))) (node (node (node (node (lf 1409359877) (lf 14227955796) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 1728595) (lf 16443547861)) (node (lf 1946329093) (lf 8254890043) (lf 105181121531399715726917660) (lf 3227913)) (node (lf 53330676293649) (lf 35738356162593) (lf 468429893160960036) (lf 3244399)) (node (lf 468400752277372936) (lf 630851) (lf 68726792429645) (lf 17046986878))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 50583239802900) (lf 8523833435)) (node (lf 117110136283269) (lf 68723839311925) (lf 9298167940976811344076) (lf 3244331)) (node (lf 55528357437477) (lf 565315) (lf 4058752127208773959718) (lf 117657408552976)) (node (lf 385059) (lf 1679437) (lf 13503584176538449985582) (lf 12080144436))) (node (node (node (lf 9731907717) (lf 16644923512) (lf 9731907717) (lf 9731907717)) (lf 33538661720085) (lf 1843415) (lf 139104127525053)) (node (lf 51129505521685) (lf 106115557138605) (lf 69825364418639) (lf 3293509)) (node (lf 125905692565637) (lf 15369674949) (lf 66527500738601) (lf 116558702215196)) (node (lf 4094042157) (lf 5436465223) (lf 130857723101360) (lf 123158187999296))) (node (node (lf 2951695242168969052168) (lf 507954) (lf 9224371956933029675162) (lf 1148555360443678910)) (node (lf 4362346525) (lf 4362592303) (lf 53332622835744) (lf 3293521)) (node (lf 127004935774343) (lf 14430036103) (lf 16712016101) (lf 1597603)) (node (lf 4228259887) (lf 8781650092566125265038) (lf 2023651) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 1712335) (lf 2056371)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 68725718605909) (lf 3162371)) (node (lf 4362346513) (lf 8523358271) (lf 6913040483) (lf 3293533)) (node (lf 1384489) (lf 1630405) (lf 1908905) (lf 15033720928))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 11215841098488869093392) (lf 5839151123) (lf 16712130775)) (node (lf 5704687637) (lf 12819325083) (lf 121510733455517) (lf 3277077)) (node (lf 123156108116112) (lf 35738289045536) (lf 9003074085041039229092) (lf 3187075)) (node (lf 128104984289447) (lf 12175328519692063703106) (lf 15906676941) (lf 116559507521576))) (node (node (node (lf 11208417415) (lf 15301697636) (lf 11208417415) (lf 11208417415)) (lf 7084346957107568115856) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 262164) (lf 68723570810925) (lf 69825498701915) (lf 3211569)) (node (lf 55528894275589) (lf 1630403) (lf 135805189808295) (lf 15771762704)) (node (lf 1433773) (lf 7315497029) (lf 17114718383) (lf 125356405981236))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 99517816152213) (lf 2040033) (lf 9335178535360133824700)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 140202833862871) (lf 3293511)) (node (lf 1368103) (lf 8412670172895966150788) (lf 15638257893) (lf 10469859356)) (node (lf 7315365933) (lf 5302181903) (lf 1007667) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 1712333) (lf 16980582645)) (node (lf 369322658980069395) (lf 136352328261812) (lf 68725987057741) (lf 3252619)) (node (lf 6509830173) (lf 8523341871) (lf 1876069) (lf 3228009)) (node (lf 26940786663433) (lf 14027366537) (lf 876643) (lf 1335403))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 106114751783057) (lf 14698602707) (lf 2039929)) (node (lf 83418980840616371454885892) (lf 35738222026805) (lf 139103322218701) (lf 3260709)) (node (lf 811043) (lf 106115557171361) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 8560118009301034123428) (lf 1925325) (lf 15906480301) (lf 126455112319016))) (node (node (node (lf 2751537159) (lf 139653278580836) (lf 2751537159) (lf 2751537159)) (lf 3557187603) (lf 6308946002) (lf 2072701)) (node (lf 10404369013426366930962) (lf 95509714816837451367415836) (lf 6510338135) (lf 3195197)) (node (lf 99517413531813) (lf 55531042086981) (lf 9076843046387410583718) (lf 10469269532)) (node (lf 1532079) (lf 14832738501) (lf 9372022478413690945710) (lf 136351522422836))) (node (node (lf 1171471) (lf 6936804533563976614036) (lf 6376087635) (lf 69826438225983)) (node (lf 6375858209) (lf 139100905906333) (lf 1008928926708973774) (lf 3244363)) (node (lf 6912548903) (lf 56630687883271) (lf 15638257833) (lf 139648446742556)) (node (lf 12684992677) (lf 14027448519) (lf 67076786634802) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 15101206673) (lf 16980549861)) (node (lf 5704425491) (lf 4228358203) (lf 51132995575837) (lf 3350935)) (node (lf 4362346513) (lf 105565935583406) (lf 59930162274341) (lf 3309933)) (node (lf 57727649128457) (lf 1908873) (lf 1925347) (lf 16912449571))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 11879686313) (lf 46734814781461) (lf 8523849851)) (node (lf 99516339626117) (lf 68723570860085) (lf 121510330736797) (lf 3309863)) (node (lf 1859747) (lf 869299194036617376) (lf 56631493189671) (lf 9664225296)) (node (lf 8560118009301034107016) (lf 1794243) (lf 1957999) (lf 138549740404776))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 12148170899) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 119859250946194) (lf 103916399665309) (lf 69825364451415) (lf 3178821)) (node (lf 125905424130181) (lf 11953940561512599404548) (lf 66527500755045) (lf 105563585773596)) (node (lf 1053944579064430754) (lf 15906480269) (lf 130857723298000) (lf 13087801408))) (node (node (lf 113811198713999) (lf 9002857884217955877012) (lf 16846135515) (lf 69826371108926)) (node (lf 51681207517198) (lf 4362592315) (lf 53332622934096) (lf 3178833)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 16712016101) (lf 12886237248)) (node (lf 15906218125) (lf 14966972615) (lf 2007251) (lf 15033983072)))) (node (node (node (node (lf 2483101701) (lf 15772319828) (lf 2483101701) (lf 2483101701)) (lf 35737416605737) (lf 5839167571) (lf 16443547829)) (node (lf 3557007381) (lf 4228341787) (lf 105181121517887267174711324) (lf 3326217)) (node (lf 106113677893777) (lf 35738221944865) (lf 486444291670442020) (lf 3285391)) (node (lf 468400752277356552) (lf 745549) (lf 68726792429613) (lf 98967321215016))) (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 106114751733905) (lf 46734747664404) (lf 8523833403)) (node (lf 954848892909928580) (lf 35738221912093) (lf 8265136760400524181660) (lf 3260715)) (node (lf 29139809902597) (lf 581699) (lf 468430992672604198) (lf 123154966773776)) (node (lf 876591) (lf 5436448837) (lf 17114718439) (lf 13087703092))) (node (node (node (lf 11342520453) (lf 16912449643) (lf 11342520453) (lf 11342520453)) (lf 32988906012708) (lf 2040023) (lf 1139548161054703836)) (node (lf 51131384602653) (lf 106115557138589) (lf 6376054863) (lf 3342661)) (node (lf 125906229436549) (lf 14295801989) (lf 1621353597059760168) (lf 117658213859356)) (node (lf 3288702989) (lf 6376005711) (lf 130857454665904) (lf 125357211287616))) (node (node (lf 114910844559501) (lf 409638) (lf 1810525) (lf 1148555360443547838)) (node (lf 6509830173) (lf 532543) (lf 53332488618016) (lf 3342673)) (node (lf 127005338427527) (lf 15503777927) (lf 136904835899561) (lf 14227767331)) (node (lf 7449485359) (lf 1712209) (lf 2023635) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 16643981379) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 15101206735) (lf 1859795)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 53332555767885) (lf 3187075)) (node (lf 6510092321) (lf 516155) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 26940786663461) (lf 1712327) (lf 16712016041) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 14430150867) (lf 17114783975)) (node (lf 29139004465157) (lf 16845889723) (lf 139103053766813) (lf 3277083)) (node (lf 303139) (lf 35738154827808) (lf 8707908163813707907236) (lf 3219847)) (node (lf 101716705222821) (lf 1695949) (lf 15906676909) (lf 117659019165736))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1761367) (lf 17114816731)) (node (lf 163848) (lf 68723570810909) (lf 6510338139) (lf 3309873)) (node (lf 88253503491431971867082756) (lf 1728707) (lf 9076870068535266394310) (lf 136349106503696)) (node (lf 1532077) (lf 7315628109) (lf 16040714415) (lf 126455917625396))) (node (node (node (lf 112710479126669) (lf 139654620758136) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447589) (lf 136354475983060) (lf 1139544861982818492)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 140202833862863) (lf 3342663)) (node (lf 3154452519) (lf 1630279) (lf 128108608659625) (lf 15771861020)) (node (lf 11879686309) (lf 7449862223) (lf 811091) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 15101206733) (lf 16712114405)) (node (lf 1220629) (lf 136351858458792) (lf 53332555702301) (lf 3260675)) (node (lf 35736342732817) (lf 1040447) (lf 59930162520133) (lf 3342697)) (node (lf 57727649128487) (lf 1908933) (lf 1007723) (lf 1925283))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (lf 12953460911) (lf 14698569875) (lf 16712130745)) (node (lf 99516339626131) (lf 35738222026781) (lf 123709890863261) (lf 3309861)) (node (lf 1351843) (lf 869299194305118384) (lf 1892455) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 1695939) (lf 139104127590605) (lf 11275165736))) (node (node (node (lf 2751537157) (lf 15435915366) (lf 2751537157) (lf 2751537157)) (lf 483379) (lf 5839142982) (lf 68726792364093)) (node (lf 102814874558611) (lf 106115557187765) (lf 69825498701903) (lf 3277117)) (node (lf 125905692598437) (lf 46734412128261) (lf 9076870068535266164902) (lf 10940022812)) (node (lf 1925295) (lf 15906480325) (lf 16040960209) (lf 138550545711156))) (node (node (lf 9961593105863934074886) (lf 9002857885867424759972) (lf 8255168603) (lf 69827176546398)) (node (lf 6375858203) (lf 7084401006900703232156) (lf 1843297) (lf 3260747)) (node (lf 56627600613383) (lf 12027664488512300269574) (lf 16712016103) (lf 11275624488)) (node (lf 11611185293) (lf 14966989007) (lf 2023669) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 1712273) (lf 16980549845)) (node (lf 29139004465171) (lf 4094124083) (lf 68725718556701) (lf 3178761)) (node (lf 6509830161) (lf 139650796044462) (lf 486445941139456068) (lf 3342701)) (node (lf 468400752277372964) (lf 1044949476048404616) (lf 2056427) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 106114751766673) (lf 51132995510293) (lf 8389615707)) (node (lf 117108525670533) (lf 35738221977645) (lf 139103053717661) (lf 3162411)) (node (lf 1351717) (lf 869298094524989600) (lf 495453140528414790) (lf 13087408144)) (node (lf 483373) (lf 1925339) (lf 69826438291535) (lf 139649252048936))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 12550824083) (lf 15101255893) (lf 563017030879117372)) (node (lf 1286173) (lf 139100906021045) (lf 6376087639) (lf 3195205)) (node (lf 99517413499013) (lf 14295867589) (lf 57731273498665) (lf 10469531676)) (node (lf 1417261) (lf 8707854109071898083468) (lf 130857723297968) (lf 116561118134336))) (node (node (lf 113261375774854) (lf 9002857885867424645268) (lf 14967070931) (lf 140203773386943)) (node (lf 1318945) (lf 4362592315) (lf 436900847076114464) (lf 3211601)) (node (lf 96218610196615) (lf 13893165191) (lf 1908965) (lf 548899)) (node (lf 1433647) (lf 16040845519) (lf 2007219) (lf 15301640259)))) (node (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 6107603027) (lf 16443416757)) (node (lf 5704491029) (lf 8254906427) (lf 139103322218715) (lf 3244301)) (node (lf 123705863938193) (lf 292768064666468384) (lf 486445941139210276) (lf 3309935)) (node (lf 97318121824421) (lf 876621) (lf 13429720636300764741676) (lf 105564391079976))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 12953460905) (lf 50583239688212) (lf 114248139091603012690067514)) (node (lf 954862087049461892) (lf 68723839311917) (lf 9298167940976811278492) (lf 3309867)) (node (lf 55528894308389) (lf 680003) (lf 128108608413863) (lf 125353990062096)) (node (lf 483363) (lf 6241787981) (lf 16040911055) (lf 116560312827956))) (node (node (node (lf 11342585993) (lf 16913358972) (lf 11342585993) (lf 11342585993)) (lf 32988906012692) (lf 1843413) (lf 1139548161054703804)) (node (lf 51131384569877) (lf 139101174472885) (lf 8523604055) (lf 3162439)) (node (lf 6641602578041397330052) (lf 15369543813) (lf 1621361843598311464) (lf 123155772080156)) (node (lf 7315267629) (lf 7449747535) (lf 129757943038128) (lf 126456722931776))) (node (node (lf 6493974569610265067656) (lf 507942) (lf 53332555817045) (lf 1148555359906676926)) (node (lf 270353) (lf 8523358271) (lf 15101304993) (lf 3178845)) (node (lf 783718705347707014) (lf 127008023109831) (lf 15638241449) (lf 14228414548)) (node (lf 4228243495) (lf 53331750395921) (lf 2023603) (lf 876611))))) (node (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 14027448465) (lf 1859763)) (node (lf 1204243) (lf 105565532881064) (lf 68725987057749) (lf 3195139)) (node (lf 2214830097) (lf 8523341883) (lf 15504023779) (lf 3342691)) (node (lf 22542605918217) (lf 1630345) (lf 893035) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 106114751783081) (lf 14698586323) (lf 17114783959)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 139103322218709) (lf 3178789)) (node (lf 319523) (lf 106115691389105) (lf 9003056068993060733092) (lf 3342715)) (node (lf 128105521160357) (lf 1679555) (lf 16980484301) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (lf 434227) (lf 52232641470535) (lf 17114816699)) (node (lf 262152) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3326257)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 9076870068535266394278) (lf 138548129792016)) (node (lf 1925293) (lf 14832771277) (lf 140203773452495) (lf 12080472116))) (node (node (node (lf 918828891648401540) (lf 139654889193596) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716973625493) (lf 1794139) (lf 2089087)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 140202699612375) (lf 3162443)) (node (lf 56628003282983) (lf 56630687948871) (lf 16712016103) (lf 136349911810076)) (node (lf 12685025453) (lf 7449731087) (lf 811059) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 12819226767) (lf 14027432081) (lf 16712114389)) (node (lf 1946329107) (lf 136352328261800) (lf 68725987057693) (lf 3293443)) (node (lf 53328528777233) (lf 140200686117051) (lf 55531981545509) (lf 3178861)) (node (lf 26940786647049) (lf 1613961) (lf 1941739) (lf 16643981347))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (lf 11879702673) (lf 1744981) (lf 1121531563521933496)) (node (lf 117108525670547) (lf 68723839311931) (lf 139103322218653) (lf 3326245)) (node (lf 1368227) (lf 869299194305118368) (lf 57731273482279) (lf 98965710602256)) (node (lf 8560118005452542083208) (lf 1794255) (lf 139104127590573) (lf 15771959336))) (node (node (node (lf 2751602697) (lf 15772467302) (lf 2751602697) (lf 2751602697)) (lf 417811) (lf 6308945990) (lf 68727664902236)) (node (lf 120409073885339) (lf 106115557187741) (lf 6510338127) (lf 3326269)) (node (lf 99517145063557) (lf 55531042021381) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 1532067) (lf 13758931085) (lf 16040960177) (lf 139650057355316))) (node (node (lf 96216999387271) (lf 9002857885867424759956) (lf 14967087323) (lf 69827176546366)) (node (lf 34087008157710) (lf 9298010295745849426076) (lf 53332690051153) (lf 3293515)) (node (lf 6912598055) (lf 12027736546106338197510) (lf 136904835915945) (lf 12080930868)) (node (lf 15906218149) (lf 16040730831) (lf 2056437) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622121) (lf 15101206673) (lf 16980549813)) (node (lf 46732801122323) (lf 4094124059) (lf 68725718491165) (lf 3211529)) (node (lf 6510092321) (lf 1581121) (lf 486445941139456036) (lf 3211631)) (node (lf 468396903785332744) (lf 647245) (lf 1941613) (lf 17046683683))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 12953460909) (lf 50583239802948) (lf 8389615675)) (node (lf 117110136348821) (lf 35738221977629) (lf 139103053652125) (lf 3195179)) (node (lf 29140078370853) (lf 1597507) (lf 495453140528414758) (lf 116557896908816)) (node (lf 876589) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 105565196386356))) (node (node (node (lf 11342520455) (lf 16643981419) (lf 11342520455) (lf 11342520455)) (lf 1482805) (lf 1761493) (lf 68726725247036)) (node (lf 51131384569883) (lf 139100906021021) (lf 8523604059) (lf 3227973)) (node (lf 125906229502117) (lf 15369609413) (lf 66527500754985) (lf 13087506460)) (node (lf 3288703013) (lf 1695823) (lf 1071986469257216176) (lf 117660629778496))) (node (node (lf 2951695233922430500872) (lf 4161159206) (lf 14967070875) (lf 1148555360443678942)) (node (lf 270365) (lf 69823350956091) (lf 53332622934048) (lf 3244369)) (node (lf 127005338443943) (lf 15503909063) (lf 15638241449) (lf 1335363)) (node (lf 3288719399) (lf 14966972559) (lf 2056439) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 5704933395) (lf 17114800375)) (node (lf 3556941829) (lf 12819341499) (lf 123709890977949) (lf 3244303)) (node (lf 123708011454621) (lf 35738289143856) (lf 130307497435301) (lf 3342703)) (node (lf 101716168335525) (lf 745551) (lf 13429788191944845393964) (lf 11274838056))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 14832803989) (lf 17114833147)) (node (lf 2214764553) (lf 68723839311901) (lf 1826911) (lf 3326251)) (node (lf 55528088969221) (lf 811075) (lf 127008828350631) (lf 126453501706256)) (node (lf 876603) (lf 7315529805) (lf 16040911023) (lf 117659824472116))) (node (node (node (lf 9887797121271134789636) (lf 17046683755) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 29140413874196) (lf 16711950549) (lf 1139548161054572732)) (node (lf 3394471143134332141580) (lf 106115557073053) (lf 8523604047) (lf 3211591)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 15638257893) (lf 125354795368476)) (node (lf 4094009381) (lf 6375989319) (lf 1007715) (lf 12885778496))) (node (node (lf 7674638247921714299016) (lf 106115288703145) (lf 68725987057755) (lf 1148553160883421374)) (node (lf 532513) (lf 4362592303) (lf 1013431976714698912) (lf 3244381)) (node (lf 1035920284480454790) (lf 8486466157489704943750) (lf 2040041) (lf 14362001443)) (node (lf 7449468967) (lf 1513254010252525584) (lf 2056419) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8231ec58d0c79 0x21ae07c886985f6 0x21b61b384c70891 0x9ae13585f504e9) (w 0x19c22fac0b3029e 0x21c6186886f8c66 0x10da439c41b0895 0x74a43ac64f0bc2)) (q (w 0x19c2187c30f0622 0x17bc33048778bc2 0x132c22746618cca 0x91c051825c8ccb) (w 0x14ec2f3827a90f3 0x21f605180c290f7 0xa43fc4d110e1 0x14aa440c04b009a))) (q (q (w 0x9da292c5250be2 0x51c0e0830b02ca 0x1a1434586a70d72 0x14ae00186830d12) (w 0x220e2fe86070a8d 0xedc034807100fd 0x17ec300867680e3 0x221e2f18278910b)) (q (w 0x17a422548898ce2 0x223612382789117 0x1854447c63f0cb5 0x224e20d84389123) (w 0x225620d84dd0895 0x223a44bc09b04b9 0x16843e1488f8c16 0x185c43148998f9a)))) (q (q (q (w 0x17dc32d489b8c22 0x227e2818534913b 0x22863e584610f79 0x228e3f184610fa9) (w 0x2242452c63f0cbd 0x1f943f387db0b42 0x1c9437448a78faa 0x22ae30b88a49153)) (q (w 0x106c22448ad85ba 0x22c62d08520915f 0x15f429048b386b2 0x22de2f0866c916b) (w 0x18fc32e48b98892 0x22f617e86709177 0x9ba45fc5531065 0x8c40e948c18bfa))) (q (q (w 0x206c18788209187 0x8f419a48c58efa 0x2326123825e918f 0x188e30f86231061) (w 0x232e308860b0f99 0x2072466c5a10cc1 0x1ef2467c60b0c2a 0x1bba468c6170c2a)) (q (w 0x7041d186bd0e0a 0x23562e181d291a7 0x2c446bc25304dd 0xf8c1f388b891b3) (w 0x22e611e832c87cf 0x197a46dc5c30ba9 0x237e30b88dd85ba 0x1afe0e086930d7d))))) (q (q (q (q (w 0xcb2470c8770891 0x238e16e814b061e 0x197a472c5e70a31 0xc8a473c2e90c2e) (w 0x7940e948e985e2 0x1e44403801691d7 0x23b62d38660900f 0x18fc47348ef896e)) (q (w 0x23ce30f862e91e3 0x6ca47ac2830c5d 0x4bc0d748f7847a 0x165c33048f9825a) (w 0x23f620d843a91f7 0x11e247fc6390ce1 0x17a421d49018c82 0x1af635e81c09207))) (q (q (w 0x1772482c4af11cd 0x112a483c5a90466 0x7bc2ea487790ee 0x6c2484c5830366) (w 0x9da485c583047a 0xd64293490d85fa 0x24463248608921f 0x13da489c5e904b9)) (q (w 0x22a438b4915820a 0x245e2db88a98746 0x22f248cc1350329 0x2436486891b8bc6) (w 0x41448ec3030645 0x248631f8676923f 0x1ae4491c7210d11 0xb9c0e949258006)))) (q (q (q (w 0xc0c437492785aa 0xc49186ea9253 0x91c12d49238746 0x24b639086ea9257) (w 0x1122497c5df0a2d 0x16b429049318992 0x24d612382769267 0xbae16b82eb03a5)) (q (w 0x1a4249bc13d0a31 0x179428a46918d26 0x4bc0be4693886e 0x148249dc0451273) (w 0x235a49ec4370692 0x4f40ca48d7815a 0x25063208608927f 0x12244a1c0a70871))) (q (q (w 0x251e2cb85d4928b 0x19da4a4c6330ca5 0x25362f7894b88a2 0x6844a7c3850bb5) (w 0x1884317854112a3 0x80c4a749538a7a 0x2556022812f02fa 0x1eda4abc54112a6)) (q (w 0x18bc1418285122a 0x1efa4acc4bf090e 0xddc25f8365115e 0x14f431089590c22) (w 0x114097820902fa 0x10e42f4827692b3 0x256405182f1090e 0xaa4198495982c6)))))) (q (q (q (q (q (w 0x191422884ea92b7 0x18841f989590cf2 0xeda4acc54109da 0x176c2ea83eb0b56) (w 0x74c0d083eb8686 0x191c104862f02fa 0x19fc2ca85ef0c8a 0x4bc31089590cee)) (q (w 0x25662a0853d008a 0x25762ed81e90ba5 0x20424afc2850625 0x2534317496188c2) (w 0x1146228867e929b 0xa1418982a51295 0x2534228820902fa 0xa96022812f12c2))) (q (q (w 0x182430685b10ba9 0x68418981c50542 0x16c2150c209050a 0xe14228c5d312ba) (w 0x11d4150862f0c1a 0xfcc27583a9076a 0x4bc104817d0cee 0x257c31742a1808a)) (q (w 0x5f415085ef0c8e 0x13b4022812f0412 0x5f2150c4450c96 0x253c23ac2030342) (w 0xa8433c85ef0c5e 0x14f43108045025e 0x74a150c53f0a82 0xa84152453f8c8e)))) (q (q (q (w 0x150429e862112b2 0x14f42a089548543 0x14f42a08951054b 0x254604680e69297) (w 0x2566097820302f9 0x18bc307887f1041 0xa8429e86211296 0x165c1c285d28c1f)) (q (w 0x14f431984870c9e 0x2743a8495f8a82 0x18444af87ce92c3 0x258e1fd84fa92bf) (w 0x251c4b2c6330c9d 0x18bc14181a10f9e 0x150429e862112be 0x184447a4947890e))) (q (q (w 0x257e2cb864e91eb 0xae443c49678a46 0xa4b5c7e712d3 0x253a4b6c68b0d12) (w 0x25ac29e8541047a 0x14824a3c94710fe 0x80c196494f8c1a 0x17a421c496b8412)) (q (w 0x80c198496f84be 0xf242d849718412 0x13da4b9c5d50bb6 0x178c13d497589a2) (w 0x25e602780c692ef 0xa8430789470549 0xa9621589108543 0x1c7a307c2b90ca5))))) (q (q (q (q (w 0xf0c32749478d7e 0x25f6046843c92f7 0x23224bfc17703a5 0x24940e049818146) (w 0x260e2f1825c924b 0x183e30782b90146 0x9da35cc6b90381 0xbc434049858bce)) (q (w 0x10e42f0864e930f 0x262e2ef85149313 0x74a375c6eb0745 0xb4c0e9498d859a) (w 0x1f843a982e585ca 0x26462f08652931f 0x7141894993886e 0x265e2d08522932b))) (q (q (w 0x97a4ccc3c70ba5 0x42c43e499b8146 0x25860518960933b 0x9ca4cfc10110f9) (w 0x1a2444049a1848a 0x16bc29146898d16 0x2206310862e8d17 0x45c4d1c10b0ea5)) (q (w 0x269e2f18670934b 0x1a0e34286830005 0x10e2342c30d04f9 0xd9422649a98912) (w 0xddc417841b1357 0x26be08b80c2935b 0x13da4d8c48909ed 0x40406149b38216)))) (q (q (q (w 0x14fe2ca853e936b 0x10da4dbc04f0e71 0x25dc32749b98692 0x26b615089ac92ef) (w 0x19e24ddc2fb04f9 0x4bc23a49bd8c7e 0x26b4305895688eb 0x5dc4aa49578a7a)) (q (w 0x251a4aac53d0a82 0x19c410085b705ee 0x182c4a949478cda 0x114097895502fa) (w 0x2556123827a92a7 0x26b622685e904f5 0x207a4dfc3610a4d 0x27c06442a18542))) (q (q (w 0x255c4a982a09383 0x254e03180808543 0x1ed24abc5e30ca5 0xa824e1c7a50992) (w 0x29c12e42a188c2 0x24d24e3c2c5138b 0x23421c49c985f6 0x273610f83249397)) (q (w 0x208a4c6c2d91319 0x19dc25f8463089e 0x252c317894d0bde 0x150429e83650c42) (w 0x118c41f453d8542 0x14f6150853d0a83 0x252e15f81090649 0x145a4a6c4dd1179))))))) (q (q (q (q (q (q (w 0x274612f89cf8bce 0x274e2ed83c90ba9 0x14d24eac20b00e9 0x224a4ebc44d0bca) (w 0x276e04e89d9892a 0xc3a4eec5730c5d 0x277e1978335046a 0x197430181e504d9)) (q (w 0x8b419949e183d2 0x279624a843893c7 0x279e31085670c5d 0x18842b085070a95) (w 0xb3c16f81d293d3 0x27ae11b8334859f 0x1bd436ac7250da9 0x9440af826c93db))) (q (q (w 0x47c19a49ef838a 0x27ce2f2853a93e3 0x27aa4fac4dd10e1 0xd942a749eb85b2) (w 0x20bc26e886693ef 0x27ee301826e93f3 0x14624f9c9f30899 0x9c13549fd8692)) (q (w 0x10c0be49ff804a 0x168432e417d8412 0x23ae10288ea9403 0x23aa01fc03f0a95) (w 0xcd4137827504a2 0x23ae2ff867884eb 0x278a501c6250a9e 0x181c13649e3861e)))) (q (q (q (w 0x16ec33b4a058be2 0x17c43038270940f 0x15d420885da9413 0x28361e980689417) (w 0x151a348c6910005 0x18a42a54a0f8c4a 0x14da508c5070abe 0x16842944a138a06)) (q (w 0x285e281853a942b 0x19e250cc6331299 0xb440e94a1b8a7e 0x29c4f24a1d85c2) (w 0x70c0e582ee943f 0x2886283854485df 0x19fc33d85c30a7d 0x9e4178867a9447))) (q (q (w 0x1b5a512c5e30c62 0xd4c496c3a3125a 0x196c2ff8528944f 0x180c2c7865c9453) (w 0xb74197826f04ea 0x19f42fb867e84eb 0xac0f6815e8cfb 0x275602089d48cff)) (q (w 0x19fa0bec12f02f9 0x4bc0bf467f825a 0x172e2c885ca82ff 0x14221bfc34306fd) (w 0xd041b14509868e 0x606097818086c7 0x57a2d8c58f0b61 0x4b40ae415f825a))))) (q (q (q (q (w 0x586096816082bb 0x16722cfc5870b3d 0x49c0b9459d8b0e 0xd4e19c835282e7) (w 0xdba1b6c33b06d9 0x4940a2436f8676 0x16e62c485b8828b 0x16da1a8c33906a1)) (q (w 0x162c28245b78b12 0x51e09281468a0b 0x263a0a4c1250291 0x1864487498f8ee6) (w 0x1a2e309868a921f 0x28a24dfc619137d 0xb9c4f04a298c26 0x2426119890893c3))) (q (q (w 0x27ba1f5c1c707d5 0x13641f349ef839e 0x238e09688e287cf 0x14aa038c01100e1) (w 0x1a3c001452b824a 0x1a1e34380028d1f 0x702001c68d0005 0x1adc0e0468d8d6a)) (q (w 0x70635d81c08d6b 0xe8a35bc6e70745 0x1bb41d146bb8dd2 0x1ba637783a28dcf) (w 0x14121d1c6f10745 0x1c9c31e45058e0e 0x1b7639186dc8c7b 0x1ada346c7230d19)))) (q (q (q (w 0x1c9435046b78e46 0x1b2e39286ca8d43 0x1a1a376c7250e21 0x1c9435a46878e4a) (w 0x1aee39286ba8d6b 0x1aa234cc7210d31 0x1c8436b46a98e42 0x1b8639086e08daf)) (q (w 0x1aaa377c7210e15 0x1c6c00146ab8e36 0x70638d81c08007 0x1b62373c71b0dcd) (w 0x1c1437146d98e0a 0x1bc638286f88dc7 0x1a3a37cc7050e05 0x1c14374468f8e0a))) (q (q (w 0x1abe36886ae8dd3 0x1b3a34dc6d10d35 0x1b4436346cf8da2 0x1b4640180168d8f) (w 0x5a1d6c3ad002d 0xd0400b4345868a 0x1c0e40080168683 0x5a19bc337002d)) (q (w 0xd1c00b43438686 0xe9e1d38016868f 0x5a1d9c3b3002d 0x1fdc00b47058f42) (w 0x1c2e3f580168e0f 0x5a388c7d3002d 0x203c00b471b9016 0x1c8e3f780168e43)))))) (q (q (q (q (q (w 0x5a392c7fb002d 0x1eec00b47278fe6 0x1cd639a80168f43 0xeda00bc757002d) (w 0x1de41db4015802a 0x2e00583b68eaf 0x1d5a008c011076d 0x1e3436843b78f1a)) (q (w 0x142609985088da3 0xcda381c78b0e05 0x4cc1a343378eee 0x14160958504868f) (w 0x1c1a382c76d0e09 0x1df438547078f0e 0x1c463b987108e17 0x1c8238dc7950e35))) (q (q (w 0x1e0439147218f32 0x1c963c487248e47 0x1e82393c7830e4d 0x1cac39a47578ede) (w 0x5e3a680168e57 0x238a39ac61713c1 0x14038477984fe 0x1e3609e89d080e3)) (q (w 0x14723d0c2fb1119 0x239412d47bb827a 0x92449247d3827a 0x97409d87eb8496) (w 0x5440347ef84c2 0x1fce42c800b0022 0x423fbc2fb04f1 0x197a3fdc4e109ca)))) (q (q (q (w 0x91c12e480183e2 0x54412982709007 0x203e18183209017 0x161c0ee83c311a5) (w 0x1752471c5170a32 0x27462b588e58b76 0x248433d82110625 0x15ac44149e18c7e)) (q (w 0xd2428a4a2b8b76 0x28be15f886a945b 0x9b2518c3490885 0x27bc1288a33805a) (w 0x1cd410281d313df 0x9d613a8335065e 0x248a39ac6d306a1 0x97251ac41f083a))) (q (q (w 0x260c32949039206 0x59c0b689249307 0x28de31f867a82cf 0x9d616e861704e9) (w 0x9bc01681ef02bd 0x198432f860304da 0x9444f7826e9473 0x8d411581d293df)) (q (w 0x66c02380848457 0x8d60c181350cfe 0x23fa51dc16b0a6d 0x2b438548ff8986) (w 0x3140c5827c947b 0x290604c80c8947f 0x13da521c16b1425 0xc344444a45898a))))) (q (q (q (q (w 0x291e318865e9113 0x652524c24d1249 0x10f2525c127024a 0x24c0614a4d8786) (w 0x1340258690949f 0x9e2528ca4f018e 0x11f421b4a53849e 0x11f426184f694ab)) (q (w 0x29663138a3694af 0x1fca52dc47d1489 0x17a413c4a5d89ce 0x2986321865e94bf) (w 0x298e16581c10d99 0x1472351c0030d45 0x4fc1a84a6586a2 0x30a533c5150a2e))) (q (q (w 0x1a2435c4a69811e 0xc8c17982f9018e 0x29a452583250576 0x29ae0f18a628d13) (w 0x19ca536c16b0a75 0x197a537c30d09a2 0x23c3474a7187a2 0x4400a871094e7)) (q (w 0x178c13b4a758016 0x29e60b4827a94ef 0x9e405081691491 0x28fe5298a3f04fa) (w 0x218400580110e41 0x18402c808494f7 0x29f623d843880b3 0x13e253fc04b018d)))) (q (q (q (w 0x145c3c24a8189a2 0x13ea541c1250256 0x194442d4a85890e 0xb1a543c5870b1a) (w 0xbc41984a898d92 0x2a362c6864e9517 0x194a547c24d0bd5 0x7ec3374a918c6e)) (q (w 0xce421b4a9383f2 0x7ec3394a95867a 0x25e41ff4a9783f2 0x167c38986f11533) (w 0x13ec27b83bf07b6 0x176254dc1dd0202 0x6ec1124a9d8b66 0x296c35b4a9f836e))) (q (q (w 0x1bcc37d86c7153e 0x2962550c31707fe 0x2a8e45d85a9061e 0xf6c1a589791541) (w 0x2a9652886fa9543 0x1f7c553ca510745 0x2a9655283ff043e 0x2a92554c28f04d5)) (q (w 0x2a0c54a8aa114b6 0xf6c54d86930696 0x2a6e08084fb09ee 0xffc37a8a5b0d75) (w 0x167c37686c29543 0x2a960ee83bf044a 0x2aae35b870f0b3d 0x2aaa556c04d032d)))))))) (q (q (q (q (q (q (q (w 0x2abe0ee8aab8b0e 0x7e40fb8a771525 0x89434686c094ef 0xffc35b86f29563) (w 0x1aec19f8a669567 0x2ad61ff86f50daa 0x2ad437d86c7153d 0x7742cf46c787fe)) (q (w 0x2a7c26286c6953f 0xf6c1ff86f50dda 0x63c06346c7862e 0xeec1df851d156f) (w 0x1b6a363c6c71573 0xce401083510d22 0x13dc4bc86c69577 0x62c13d46c789f6))) (q (q (w 0x299c2f38abd818e 0x1bd436a86ed153e 0x2ae61ed8ab907fe 0x87c55fc4570fa9) (w 0x13ec54d86c71572 0x2682363c10109ee 0x162c28b49a1826a 0x164410689269537)) (q (w 0x290c3ee4ab9825e 0x189c49085b30b76 0x16dc3374ac18fce 0x7e40fb827c9587) (w 0x2a362c38a8c958b 0x166c563c1d90cad 0x16641a586929593 0xf6c5468aa09597)))) (q (q (q (w 0x2a865658a9509f6 0x2a42566c6f107fd 0x15a42eb4a91855e 0x25e45504acf8b76) (w 0x193c2cc83fe9543 0x2ac436286370de2 0xf6c5648a8d044a 0x165c5674ad189f6)) (q (w 0x203429c85150ff2 0x14e619d8339067e 0xf6c54684c51565 0x2b3e27d83fb0a72) (w 0x16641dd898b0c9d 0x7ec0fb8ace9317 0x13ec4c5821515a2 0x1b643624acf8202))) (q (q (w 0x6e428c822506a2 0x2b3c00081250256 0x40427d898b1592 0x2a3456686bc8373) (w 0x2a4427d898b07b6 0x27b64f683fe844b 0x494095851906a2 0x6e410b82250002)) (q (w 0x13ec4c583db1592 0x1a8c05541b98202 0x2a844bc81b88d47 0x6e6363810109a2) (w 0x13da363c1351551 0x6e60dc8ac98202 0x2b360fd81f71425 0x2b3e33e85bb10a5))))) (q (q (q (q (w 0x2b4602680a10191 0x28d2569c5030a2d 0x2a5421c843d0696 0x185c16e8aa295ab) (w 0xf7c1f285349547 0xb7416d876895af 0x179c552851695b3 0x31c55e8ac5031e)) (q (w 0x2b6e1dd8350954b 0x145256ec5bb0bb5 0x2adc5564adf8a06 0x22ea556c70f0d06) (w 0xffa570c61705ba 0x2aaa571c39f0736 0x238c28b81b5078a 0xf041e2851c95cb))) (q (q (w 0x24c047849a95cf 0x1b9c4b6870115d3 0x10d428a4aeb8dd6 0x25e45524a6794ce) (w 0x197a576c4f9154b 0xb74577c2730c06 0x13445764af18c2e 0xb7447d4aed8202)) (q (w 0xf145574af38a2a 0xbdc38b8ac295eb 0x177c2c588d30d76 0x2b0e573851715a6) (w 0x161c54f86bf0e29 0x16342c4866c95ef 0x11f424080aa95f3 0x2bee08b8ab68157)))) (q (q (q (w 0x2bdc57a82f711fd 0x2b4c2ef894695fb 0x2bf657c8afd0a2e 0xbdc2ef8af70a2d) (w 0x2bf41ee86730cda 0xb2c4074afd877a 0x1b3c36c83510912 0x146454f87150e26)) (q (w 0x409581bd1506 0x13e41de8afb15fa 0x45c0dc825709a2 0x6576821b042e) (w 0x19bc2db850314cd 0x1c5c36b82f70c76 0x6f635d86eb11a6 0xbdc367c63b0ce1))) (q (q (w 0x13e457d8afc95ff 0x2bdc2688afe95f7 0xce419f83990a2a 0x85c10d80010eea) (w 0x22b442f400195da 0x2aea1ccc85b0fbe 0x2bac0614aed886a 0xf1428a4afd88d2)) (q (w 0x2bbe30b8aee9603 0x207a581c5bb0cf9 0x1bfc24d4b058c3a 0x2bb41a8808f0dae) (w 0x2bb428c46d7886a 0x2af406185e7049e 0x2adc37fcae714fe 0x1dc2576c1b90202)))))) (q (q (q (q (q (w 0x2bb43c98797115a 0x1dc600081b908f6 0x15a4576c3770a89 0x162c5334b078b76) (w 0x1bb40558a9f0d76 0xffc37a86a10daa 0x2bf42c58ae48157 0x1472350cae708d2)) (q (w 0x1b543768351153e 0x2ac1ff80930dea 0x2b9c53f86a109f2 0x2ae063804d0186) (w 0x1c4c55686f915d1 0xe7c36b851d153e 0x30c026818b0156 0x2ae5738a7f018e))) (q (q (w 0x2aa1cfc4150729 0x45c0dc8257156e 0x2ae3b88217043e 0x185c31f85970cb5) (w 0x1e4c3cb8a830d43 0x203435085148dab 0x2ac19c833f1012 0x6e423d80010daa)) (q (w 0x13e41ee866c8003 0x161c54d40ab899a 0x166c0ec86508d43 0x1b5e17b83208dab) (w 0x28c2376c4570fd1 0x146430e8425016e 0x494095877b0e96 0x63c08080c6824b)))) (q (q (q (w 0x1be601883408257 0x1d2e15782f50641 0x121c24781250dfd 0x24bc36a412588f6) (w 0x40409246d58b36 0x60dc80010256 0x121c092c4571029 0x16a40af412b8002)) (q (w 0x1bfe31880aa8373 0xe8c45288e71096 0x11f43af82e914a2 0x115c40a84850912) (w 0x11ec3fa87851086 0x4ac08088490c2e 0x7c0cb412b8002 0x1af453f868e8ee3))) (q (q (w 0x1dec1798a3e8ef7 0x86c0928ad1149e 0x1e144218117042e 0x3b406f47938fea) (w 0x2ac413e81db03b2 0x134027818b0d46 0x31c061824d049e 0x29fc27b8ac5157a)) (q (w 0x1fd43c2884304ae 0x409581010f26 0x3b60ee8ac681bf 0xe8c2f483bb086d) (w 0xf6c5288a5b157a 0x1e1442184f709f6 0x4ac06f81010fea 0x16ec34040018002))))) (q (q (q (q (w 0x4fc026819a81bf 0x76e17f83228257 0xc8a3c9c18704f5 0x28fe000879785f6) (w 0x30a541c6171609 0x16ec2a64a9b811a 0xf3c1b14a9f8c4e 0xddc0748059072a)) (q (w 0x46c20a82410ad2 0x5ac22b8737102e 0x234351824f04f6 0xb6c53f82570186) (w 0x2ab422b8758955b 0x2afc02780471496 0x2ab609586ed018e 0x2aa55bc48f08f6))) (q (q (w 0x2022523c6eb148e 0x2af619c833f15e6 0x229432f86ff1041 0x206440f86eb05ba) (w 0x29fc4b684571506 0x12345348abf157a 0x4ac55b8aad0902 0x28fc23d80011496)) (q (w 0x1f9447887e68dff 0x66c04686c694d3 0x299c06146c78192 0x18c42ef86630b2e) (w 0x29a437586d30156 0x185c4b6868305d2 0x1f943e887df0ea6 0x299e5258a7f08f6)))) (q (q (q (w 0x94c0e9806f0e35 0x1be42e879504a2 0x1bc534ca9b04e5 0x8d4041808500c6) (w 0x46c20a824100b2 0x11c56c87690e8e 0x1c0694059809e 0x1be33f815f01ce)) (q (w 0x2bc42d486430c82 0x2a6c069c66111ce 0x39e56c80590306 0x39c3b18a470ed5) (w 0x25b456c8059114a 0x292c5688a4f14fe 0x3cc14d80ca80b3 0x20c03584cf01e2))) (q (q (w 0x1bac08d84150482 0x185c42d87690e8e 0x25b4023804f00b2 0x292c52780030d4a) (w 0x2af40638a7f15a2 0x11f45688a4f14ce 0x1bfc24384850912 0xe23d8001147e)) (q (w 0x16621280b70885 0x1be2001c1010005 0x60c363406b825a 0x39e3f08a748197) (w 0x1bda078c1350a39 0x2b541ff809312da 0x3ce54a804b009e 0x2b445658a8d018e))))))) (q (q (q (q (q (q (w 0xefc349423587b6 0x1b2c165429b8776 0x6dc3ef86f5064a 0x13c07983ff037e) (w 0x1d4c17487e481e7 0x3cc06582a9064a 0xffa079cad104ae 0x12c027896d0dee)) (q (w 0x27421c80c9083e 0xf6c11a829b01e6 0x2b4454a84fb09ee 0x18c18740f39496) (w 0x133433841b78662 0x8d615f8324837f 0x166c3e881db0449 0x1bcc2628ab50d6e))) (q (q (w 0x4525804f07fe 0x262c54684f707b6 0xb2e063800309f6 0x109656d83bb13d9) (w 0x1a8428e81fd14d5 0x1a4e1498a4b032a 0x1a8428c833f0d11 0x109455481350d26)) (q (w 0x32c061804f011a 0x95c19283230552 0x32e1ed812b0306 0x13440658ac10fc9) (w 0x13dc25f84fb0002 0x14e2065c2cb0006 0x14641208187153a 0x165c35d833f0e66)))) (q (q (q (w 0x10941ff8ab50dea 0x1452165c3fb009e 0x19ba29cc5870b16 0x179c3c9463b8c76) (w 0xb2c1df85150a3a 0x31c02784250a72 0xf6c09584d1098a 0x406584fb09ee)) (q (w 0x268413d40cb8006 0x17044904425832a 0xb9c2d488ba8d13 0x1bec54c46938c2e) (w 0x13dc14d83db14a2 0x45258a9509f6 0x74a001c0cb0006 0x40400140cb93de))) (q (q (w 0x293c17f877a8007 0x1e1442182bd15a2 0xc9419182930fea 0x1a9622b8815022e) (w 0xc9415488ab1092 0x541a146c7822e 0x1a9452c88488d97 0x1b1c23d84f7097e)) (q (w 0x408b832305e2 0x212a352c0030fb6 0x45c19186a50606 0x600180010fb6) (w 0x1a961dd83bf10e9 0x296c53f8a4f1245 0xf6c35286c795a2 0x210c24384fb09ee))))) (q (q (q (q (w 0x1bce09287f50f0a 0x212237ac8ad1092 0x13dc25f86f31546 0x21143c386f508f6) (w 0x1ba4389859c8de7 0x252432786a503c6 0x18cc52b848709f6 0x210c31980ab024a)) (q (w 0x496379884b0fea 0x25d237ac71f0b6d 0x295c52883a3090a 0x18c40558457102a) (w 0x1fd43c288430cbe 0x25d237bc61705ba 0x212437b86f988f6 0x404379884b024a))) (q (q (w 0x2492000c0030002 0x1d2c5688a7f149e 0x114a001c21b042e 0x2b72092c68102fa) (w 0x64c06346f3842a 0x1bde15e89248327 0x249a37fc48709ed 0x212445589bd0412)) (q (w 0x181409284bf0dfe 0x2a7c2dd85450bfe 0x18a442287870306 0x1e1648e884a8ef7) (w 0x115c40a81930ef6 0x155c42083770aa2 0x64e00085590fb6 0x1bcc3bdc9751095)))) (q (q (q (w 0x154410f873d082a 0x1bce2ac85571082 0x494491c4bf09ed 0x16ec2a285ff0c0a) (w 0x1e143148183153e 0x1f6c0c9847b0de6 0x155c42083770aa2 0x74a0c9c0010ab2)) (q (w 0x16a4383854b02f6 0x2cc05685ff0c86 0x1d7c06988e70cc2 0x121c244884915b2) (w 0x24e2069c8450f0e 0x70c09284e70022 0x25cc2ff86050806 0x22b42a285db13a6))) (q (q (w 0xddc3148a9f0b76 0x17fc1878678824b 0x16ec0928545046e 0x34c3bd83770c52) (w 0x1e1c0c18457102a 0x34e1bb8629108a 0x8dc34989d30971 0x19e433b830f08de)) (q (w 0x1dec2dd85450bfe 0x64c069847b08ae 0x21143c3855109da 0x155c42083770c52) (w 0x608080010ab2 0x18142808a2d0885 0x1944157868c81a7 0x145c1a885df0da6)))))) (q (q (q (q (q (w 0x85c026818f0a3a 0x175c2cb80c70436 0x20a43bf85690b76 0x1ce420a8215085e) (w 0x24b2092c7d7043e 0x285c509835107c2 0x1340c7818b0a32 0x4944138503018e)) (q (w 0x10bc2ac88290fda 0x15a42dd8546824b 0x65441381630317 0x2aa4069813515a6) (w 0x49419282a90c9a 0x122c23f875b016e 0x15643eb8183091e 0xbc44de40d38c3a))) (q (q (w 0x249c15485c30642 0x20ac069882f1156 0xc8a069c7d70f02 0x1c642dc82170402) (w 0x285c1f0836d0dc2 0x209c53f816b1486 0x49633385590c4a 0x22ac49085c3124d)) (q (w 0x85c10d82248327 0x12e62ac84f7043e 0x2dc0fe89191551 0xaf4027875b044a) (w 0xc8c06382350552 0x20bc112c4b9064a 0x34c27b84bf0326 0x1e044158183024a)))) (q (q (q (w 0x34e2ac87d70efe 0x1af211ac2af0dad 0x234a25cc2170436 0xc9419182bd0602) (w 0x2ac37482350972 0x1b5e319848b08fe 0x86c10b855915f5 0x63c0de80c88de7)) (q (w 0x85c2ac8aaf1586 0xba455441bd8436 0x2b9c3ad8135016e 0x13340de477b891a) (w 0x247436b86f308d2 0x1b5c417877b037b 0x20a43f6877f0306 0x20c44ba85590fae))) (q (q (w 0x34e000882501a6 0x122441788f10eb5 0x64c41744cd890e 0x133427b84bf1542) (w 0x1f5c3c0882b024a 0x34c40888250ab2 0x12140de41938002 0x6f641487ed0efe)) (q (w 0xa6c10f83db1565 0x6f407984f709f6 0x20440c9883114ae 0x1f5c41487ed01a6) (w 0x34e00088250ab2 0x13dc3bf81830449 0x209a079c5590fae 0x16cc2dd81939486))))) (q (q (q (q (w 0x4940dec5591242 0x12fc0798125905e 0x1f5c069847b09ee 0x492079c001104a) (w 0x12fc07988111542 0x1f5c069847b09ee 0x3ce00088250ab2 0x34c07986f91061)) (q (w 0x6dc07440d38002 0x13c39c82410236 0x1d6c16d80b7018e 0x22b4408882f091e) (w 0x1e04415847b099a 0x31c02682ca81e7 0xf6c3338829098a 0x3cc27d898b09ee))) (q (q (w 0x156427b8aa10ab2 0x64a092c82501e6 0x6f433e86250b66 0x4439141938ab2) (w 0x6de41580150016 0x64c25f8aa509e9 0xc3c07983170ab2 0x20bc41587810d26)) (q (w 0x1a4c187819281e7 0x10920c9c82b0f02 0x209c0b580c3011a 0x6dc2e086790c4a) (w 0xf44079819308de 0x18fc34988bb061e 0x20bc30b82dd115a 0x15643c0882b024a)))) (q (q (q (w 0x21fc41840f3904a 0x49600080d301e6 0x19fc034802915e1 0x1cc041807f0236) (w 0x11c02787390806 0x6dc0e9822d018e 0x169c2d486430c82 0x60c23d86610cbe)) (q (w 0xb7430b87811056 0x20c4092882f12ea 0x40400080d301e6 0x114c30285448003) (w 0xa62b483770b76 0x121c034c4571039 0xf6c56586c681a7 0x1e3c22b881d09f6))) (q (q (w 0x20b4069880510ae 0x13da079c001108e 0x20b4079812581a6 0x17fc34040f38002) (w 0xa42a2817d0327 0xddc31485bb153e 0x177420a87448053 0xa20bec215043e)) (q (w 0x257c0be41bd9246 0x21440de88650c66 0xc8c0c185510aaa 0x34c0de886505fa) (w 0x3cc2a8855510a2 0x1f8c423882d0306 0x2bfc46940d38002 0x5f620e843681e7))))))))) (q (q (q (q (q (q (q (q (w 0x196a065c9270195 0x1fcc2d385d9078e 0x19e427384e9040a 0x1a4c06585c31242) (w 0x21643c886270c7e 0x3ca065c89b10c6 0x1e3c47f821b042e 0x219417e880510ae)) (q (w 0x32a079c1830196 0xc0c33940cb851e 0x3cc27c83dd037b 0xc8c22b881d090a) (w 0xa3c26884f705fa 0x20b406980cb10ca 0x32e00087e30306 0x288a069c91b04f1))) (q (q (w 0xc3c50d40f3861e 0x1462112c237045a 0x15a401442cb8a06 0x19141dc87f28053) (w 0x19f433d88d30b82 0x1e3c17883050612 0x133c13e880510ae 0x189c07981d5098a)) (q (w 0x21440b5879110b2 0x60c25f88650052 0x32c00084d1105a 0x290c1f0853a884b) (w 0x13360b585030aaa 0x19fe2b485bb13a5 0x9ca363c5bb044a 0xd8c128802f0062)))) (q (q (q (w 0x16fc2d485a703a6 0xddc2ed85dd072a 0x1cc04146d78ad2 0x190408d81d30fe6) (w 0x1d9c2d485a70c86 0x11ec24486610cbe 0x1ce12088590f22 0x1bec571829b1565)) (q (w 0x1cc27a84cd14a2 0x226c16e86d710a2 0x115c40e812510c6 0x216442b878f0f22) (w 0x20b42128847100a 0x10540658241008e 0x1ce000804f0e8a 0x20b227ac09d0185))) (q (q (w 0xb7436b46f388ae 0x115c09288631136 0x1054039855510a2 0x11c02787450482) (w 0x109442388590f22 0x6000882d0196 0x1ce201840b0fe5 0x60808001018d)) (q (w 0x1532065c6430cb9 0x16a432e41258b7e 0x25b2212c1d3124e 0x1b5e53f8a4f15a2) (w 0x151a37cc01100d5 0x159c2dd86770bfe 0x19dc2ff85448ef7 0x159c3bd85bb0542))))) (q (q (q (q (w 0x1e1620e8a548ef7 0x1e3e430801514f5 0x13ea42cc2e911dd 0x123c27b48f187fa) (w 0x8dc11681d291ff 0x4c4096826c9233 0x1a4e349830e9237 0x5a492c0e10175)) (q (w 0xcd2496c0b70172 0x9043a149ed8482 0x1d3416d891a9437 0xdc41bc86ca945b) (w 0x1b2e058834286f3 0x34a496c0b11259 0x83449c40d385fa 0x142251fc54b0a8a))) (q (q (w 0x5ac34245098b26 0x28ce519826e948f 0x22ea525c16b0329 0x116c0004a5194e2) (w 0x299e319866c94ab 0x19e2535c5c108a1 0x12c44484a718b86 0xc1914a758b4e)) (q (w 0x20a43f6877f05f6 0x1f5c2308811022e 0x2954417800114aa 0x6dc1eb8aa68007) (w 0x1d6c42c88e70c82 0x2044244848508fa 0x1fb43bf847b08c2 0x9ca3bfc1171052)))) (q (q (q (w 0x11c43044a7b8882 0x6dc28482511156 0x17042dd8425124e 0x17742ed85a70b86) (w 0x85410f8739082a 0x187c3c0882b0c22 0x23a44de4a998c7e 0x182423881b6953b)) (q (w 0x142412888ab14a2 0x17042dd8425124e 0x18fc54c8a9d0b86 0x1e0441586110c3e) (w 0x11c44ba883088e3 0x45c00080030efe 0x42bf8a550fae 0x11c652388268007))) (q (q (w 0x184431786210c46 0x4001828114aa 0x9b2000c0010afe 0x17f432e8a330372) (w 0x15fc31740038bee 0x76e10c81da8373 0x9ea3bfc09d13c9 0xc8a093c1270252)) (q (w 0x1fa2094c2f9159a 0x2b5c27c4a33952a 0xdb601c836c94a3 0x16741a986d90e25) (w 0x10e40f1802114ab 0x16641a588749533 0x2a7602381ac90eb 0x2a7e17c816f04ed)))))) (q (q (q (q (q (w 0x1a3c550c17104f5 0xf6429a4aa38d7a 0x29465288aa587ba 0x2c1a553c1e10289) (w 0x28421e4aa98c4e 0x16cc29b4aad869e 0x194c31885df0d02 0x151429e8546955f)) (q (w 0x194229ec61f0cce 0xd640af4ab58572 0x2af61f9837e956f 0x184c55fc5a10cb5) (w 0x892561c6411583 0x1952563c6250b76 0x165c2924acb8b32 0xfe01e803e959b))) (q (q (w 0x22ea56bc5a30bb9 0x170c50e832d0b9e 0x16a43304adb937a 0x27ac187832e95c7) (w 0x2ade1ad8ab695cb 0xd4a504ca090a4d 0x110a574c6830da6 0x55c2914af3884e)) (q (w 0xa842a34afb8b4a 0x132c27c42a18a8a 0x2c16283852295fb 0x277256dc69315b5) (w 0x2292583c61f0c1a 0x2c2e1718b09896a 0x18842b085070541 0xf9e1f383e8961b)))) (q (q (q (w 0x18342d0889d13b9 0x2276116832c87d3 0x13da4eec4110bb9 0xc92587c47f0982) (w 0x19ba588c2bd01da 0x5bc5244b138c66 0x292613e827914a6 0x11ae234846b0871)) (q (w 0x2c5619e833b0899 0xce419e80a30875 0x168428d87f4962f 0x2bbc33081350b2e) (w 0x231a28dc33f0672 0x3f406348c784fe 0x9043998b19809e 0x74c1088a0a8e67))) (q (q (w 0x1ddc0f6802b02be 0x15a44ee47778ffe 0x1fd42ac85150b2e 0x5ac13987f90c36) (w 0xce413c827d048a 0xbc41518777067e 0x231c3cf87330662 0x1fc408f80e901c6)) (q (w 0xb6c28d8809090e 0x11ec046809d0eaa 0xcf42178a330876 0x146e58b87b90672) (w 0x13ea399c5070c11 0x121c54a47778216 0x1ffe04d80c28ff3 0x122421e4b1b8216))))) (q (q (q (q (w 0x170c33e4b1d813a 0x2c8626589b2963f 0x9ca591c4590fd9 0x105c27f4b2582a2) (w 0x2c8e58a8b22964f 0x151206fc62501bd 0x18942e38b2986e6 0x281e3128a069657)) (q (w 0xcf4547c299151d 0x18a45764b2d867e 0x1704272867c965f 0x28063098a009663) (w 0x572405c61b1015 0xb8c3304b3383de 0x2cde171865e966b 0x2ce60a8827f04d5))) (q (q (w 0x28fa28fc51f0885 0x160c0d54b3b8ac6 0x9e259ec23d04fe 0x46c0414b3f85e2) (w 0x2d0631f89048107 0x298a5a1c47b1155 0xc8453b8b2d03b2 0x2d1612385ea965b)) (q (w 0x13fa5a3c30d1119 0x3fc0634b49823e 0x103420280109697 0x2d3e0828322969b) (w 0x8fc0d64b5185f6 0x1dee310877a96a7 0x17c429ec5bb0a79 0x2d5e132852296ab)))) (q (q (q (w 0x8fc2ed4b598cba 0x2d76264892896b7 0xcc25afc2f1163d 0x2cb419145cf8b9e) (w 0x1dd617e87fd0eea 0xc82596c2db1671 0x2d8e17d8b6181fe 0x8f42ee4b658552)) (q (w 0x2da616e88c696cf 0x32a5b5c15104e1 0x8142ec40cb8b42 0x2dbe283852696db) (w 0x2c2a5b8c2fd063d 0xfbc33e4b0b8c2a 0xc3413c4b7387da 0x18a41bb854c96eb))) (q (q (w 0x2de617e827896ef 0x18b62fe862d04dd 0x1fb25bdc63f1401 0x2125bec45b162a) (w 0xa043174b7f80ca 0xba44664b818c22 0x18fc1748a009707 0x2df428d8804970b)) (q (w 0xba4455880c8a37 0x28cc3aa877508f6 0x10bc19c8117163a 0x2c8c3f887f91012) (w 0x1f423aacb170f72 0x176a28dc7550a36 0xfbc2ea47558806 0x225a519c5dd0eeb))))))) (q (q (q (q (q (q (w 0x146c3764b17848e 0xc8228dcb150fda 0x12fc27c46ed8552 0x2df62e285d49647) (w 0x13da5c3c1110641 0x2dcc2ec4b898996 0x2e2e1bd854496e7 0x14825c6c1050641)) (q (w 0x17cc30285271666 0x2e3e2d285249667 0x2afe309863f157d 0x18ba5c8c1ff0b71) (w 0x2d543174b938c16 0x2e56253889096ab 0x1a225cbc5671725 0x7b40ae468989ca))) (q (q (w 0x2e6e17482729733 0x29ae1d2840514d5 0x1c2a5cec88b04f5 0x206c008800b002a) (w 0x544128826c973f 0x230e11388c29743 0x2e8e0bb82290361 0xd8a5d2c41b0899)) (q (w 0x1512017c02f0882 0x18942a644418c4a 0x239c3db4ba78b76 0x2ea604e80a30ea6) (w 0x7ac5d5c03102b9 0x196c2ff8523129e 0x1d4a5d6c5a1119a 0x2a43484baf85d2)))) (q (q (q (w 0x121c4c94bb1812e 0x2ece44582789327 0x196c0f8829f03a5 0x3dc3ff4bb58cbe) (w 0xb401281a8976f 0x6a63f5825c804b 0xb0c12d81e10cad 0x9ec01c844c8fd7)) (q (w 0x2eee1ec836e9773 0x21ca5dec4cb10e5 0x41437f4bbf8992 0xc0c43b4bc18996) (w 0x159c5c04bc389ba 0x2f1e154880e978b 0x13e2557c4bf155d 0x12fc2254bc9822a))) (q (q (w 0x2f362cb85169797 0x112a508c3771421 0x141c55448b7916e 0x2f4602780c8979f) (w 0x18ba5e9c5a71175 0x55c3454bd58b02 0x2f6631289bc97af 0x141c5764bdb8b76)) (q (w 0x16cc25f867c95db 0x18cc264866c97bb 0x2f86243889297bf 0x25ca092c1770249) (w 0xb345d04be38b76 0x2632166c27f0c36 0x278e57289eb13c6 0x27ae30c83590885))))) (q (q (q (q (w 0x1d52572c1011711 0xdec2a547558b82 0xaa447d4be582f2 0x2f9e257865e91f7) (w 0x28725f4c6010885 0x40427c4beb8b86 0x2d562b38b5497db 0x172a29ec5670a79)) (q (w 0xfbe2ea85dd07de 0x23ba5f7c2e31401 0x1b743694bf185c6 0xcfe19f85048dbb) (w 0x22ea017c3cb005d 0x187c5c045058c16 0x2d563128b5497e7 0x285a02cc61d00b1))) (q (q (w 0x154c5094a178aa6 0xa8631082a09427 0x2372065c6130195 0x15ac5d148dd8c22) (w 0x2e8630d8ba09747 0x492316c5ed0c59 0x154c56941258ad6 0x21d6248887497eb)) (q (w 0x29aa0edc10303b5 0x18943634a6b8762 0xe2f680028d8f 0x2eb251cc6171471) (w 0x185c2124bad8c1a 0x290e2aa8a42884b 0x26c236ac1d70da9 0x17e42a64bf78216)))) (q (q (q (w 0xeac36345498a92 0xa6e1de829a8a9b 0x262a363c5731759 0x1244352498b877a) (w 0x2b6e30b8ada8d4b 0x21062ab85591081 0x2eb63d8805d0e89 0x1cf639e85530e7d)) (q (w 0x2fe63d88057100d 0x24925fdc13d1191 0xe8a492c005001a 0x24da23ec47d090a) (w 0x26453949378a06 0x12bc5c14a73824e 0x2bbc300851e97fb 0xba425a865f0cc2))) (q (q (w 0x5437c451f816e 0xe242ed85c50df3 0xf340af81a7034a 0x110c13781d30062) (w 0x190c320812d03de 0x19842ca86010c06 0x2dc17488e715de 0x2552018c615096a)) (q (w 0x1c642dc4bff82d6 0x2ba60938ae89803 0x1f5c2318bbd0fb1 0x300e31588a308b6) (w 0x301632084a511cd 0x174a5c9c5811725 0x1bc43894c078712 0x302e1e686609813)))))) (q (q (q (q (q (w 0x13fa606c4230899 0xa5413b4c0f8822 0x261429b4c118526 0x304e0fd81f9130b) (w 0xb9e2d482e70cc1 0x208260ac5590f69 0x1b2a60bc4cb10e6 0x93c13d46cb8172)) (q (w 0x12444bd84369833 0x194c01086f69837 0x1bde0938439086e 0x20c260ec1d70291) (w 0x1d1a60fc4d10996 0x21da610c729091e 0x20ba43bc4dd061a 0x1caa611c75b11fe))) (q (q (w 0x1d0c008800b002a 0x309e2578662984b 0x30a620684ad09fd 0x194a615c0a30f19) (w 0x134c3364c2d857a 0x137445b46398c72 0x30c626a844a985f 0xdba619c8870cdd)) (q (w 0x2843488c358dca 0x293c06380c3006e 0xd3421d4c37824e 0x1b7c35d86870142) (w 0x9f4529803906de 0x13542268c3701d6 0xd36093841b10e6 0x49c26984d911a5)))) (q (q (q (w 0x17c43028442986f 0x13e41de84f69873 0x251e0938946877b 0x59a3f7c1270fdd) (w 0x49c4714167824e 0x1a0e093868291c7 0x28d2343c1270d0d 0x49c3484a35824e)) (q (w 0x25b6093896c8d23 0x1af2347c1270d1d 0x49c35f46bd824e 0x1ae609386b88d7f) (w 0x1ad2346c1270d19 0x49c0e046b5824e 0x2b560938ad48383 0x12e2469c12711a5))) (q (q (w 0x49c55844b9824e 0x298e0938a629563 0x2baa36bc1270dad 0x49c3514aeb824e) (w 0x2aee0938aba8d47 0x2a8a57bc12715ed 0x49c5244aa3824e 0x6a609381a89493)) (q (w 0x2d82093c1271761 0x1acc0b94b618606 0x1b9c3804bb18d1e 0x2bb62b18aec9877) (w 0x1af261ec575121d 0x25b438c4c3f8d1e 0x234a620c5b70e33 0x1e92621cab3043a))))) (q (q (q (q (w 0x175a622c825027a 0x1a52623c1ef03ca 0x1ab234ac0510d06 0x2482624c1470d1e) (w 0x188442a4c4b8c3e 0x443934c4d8c3e 0x313e41c80150016 0x31462d3840b0ba5)) (q (w 0x12e2629c6910745 0x3156190832505e6 0x27c247fc11111fd 0x46c19849f1859e) (w 0x9ec2f3853698af 0x316e178888c98b3 0x97a605c3cb1815 0x2fac4de4c5d827a))) (q (q (w 0x6c401381aa97d7 0x28c04d875898bf 0x7cc0f880e898c3 0x25fe097897e98c7) (w 0x7c6244c658a92 0xcc2624c25b04ba 0x30a0f4c1f103d2 0x13043754c6781fe)) (q (w 0x7ec2db4c69898e 0x271615b89c48b6f 0x31ae30e80b90885 0x2f124fbc16313ed) (w 0x8f43d74bc58c42 0x164420885d298db 0x2344644c6f8b1e 0x31ce2af854698e3)))) (q (q (q (w 0x2e2e2c985911715 0x8f449c4c758ad2 0x7342c885690a8e 0xdba63acc750b26) (w 0xc5263bc6eb0dc2 0x7440e68c750c4a 0x31d625f887283a3 0x31e6123816b04ed)) (q (w 0x5ac13e4c7b85e2 0x286e0278a1a98fb 0x213c1788c7d18d9 0x5ac0cc41d183a2) (w 0x31fe09e898098db 0x1482640c389129d 0x164c2c78591180e 0x13442794c078aea))) (q (q (w 0x31bc1fd8c4f090e 0xeac2c885750ba6 0x21842c783b50762 0x21742c885950cf2) (w 0x17b430c86131036 0x206e42281d1180e 0x31b2422c16b1739 0x286c3d74c078aaa)) (q (w 0x206c3d78215180e 0x286e09e8a4a9037 0x206a525c66b04f9 0x189433c481b847a) (w 0x320e1b28548980f 0x13245ce844f02c6 0x2cbc4158c6f189e 0xeac1d883b50b26)))))))) (q (q (q (q (q (q (q (w 0x206c4278c0710c2 0x7462ca859103a2 0x213a1d5c6911869 0x7460e8881b0ad2) (w 0x24e21d8c6bf0de9 0xd944d643b59716 0x1bd62a3854502c6 0x16442c98b2f1056)) (q (w 0x148c5d585209037 0x189443b88609717 0x2cbe597882b0a8e 0x13ea1dac3b50a8d) (w 0x10c49c4c3588f6 0x31be15482728087 0x163c2c884170ba5 0x7440e681c70486))) (q (q (w 0x34e26480d2990b 0x20e410a891f10c1 0x7443f08c85123f 0x321431283b4990b) (w 0x15a40e685930b22 0x321625484fe876b 0x1f82643c56b0769 0x9da48fc1d1123e)) (q (w 0xbc45a74c89934e 0x20e448f86250d02 0x1f8410a85910b2a 0x2b4368491f83a2) (w 0xafc13587650166 0x2174178831f0552 0x165431289210d02 0x7443f082150b22)))) (q (q (q (w 0xed40ce81a102f2 0x322e17e827c8da3 0x1f840b186d110c2 0x297c22646d183a2) (w 0x16443688b2e991b 0x17b461346d18b26 0x58c42e87650a8e 0x24d415482b9056e)) (q (w 0x163c2c88595063e 0x7443f082150b26 0x218431286808ecb 0x16442ca82f105fa) (w 0x1b443b287c88b2b 0x7443f08595123e 0x23822cac3b50ad6 0x151c312886105fa))) (q (q (w 0x164464385488d03 0x110448688608da3 0x164436881630346 0xed40e887e10b26) (w 0x206a0d1c595097e 0x1a040d185690a86 0xd942b483771056 0x16442ca84bf0346)) (q (w 0x68e0e887e10b26 0x5121dac9fd0885 0x78c28b4543803e 0x40c3a1459383be) (w 0x85417d8323047e 0x286a2cac1d10fc2 0x121c30746818aaa 0x164420a85d28da3))))) (q (q (q (q (w 0x7440e382430b1e 0x27ca0e3c595039a 0x77c19241cd86d6 0x165635486b88487) (w 0x1aa631a84830c9d 0xbec0d18c7d109d 0x160c3d781d10fc2 0x17f413641a3838e)) (q (w 0x3fc19141c78bda 0x1d960b58c8a83a3 0x19423e4c13504b5 0x4d413047e18c66) (w 0x20ae20d84369037 0x1752427c13d04b5 0x68c2c785910b06 0x13c08a80c690bb))) (q (q (w 0x1d0e20a874310c3 0x1762470c2f118f9 0x163c2c881a30e86 0x20e23a1c85d0f5e) (w 0x16442ec87430822 0x2a8a0d1c1a30b1e 0x164604f858f8122 0x113a3a1c02d02b9)) (q (w 0x2a9c28a47af8992 0x92412d48398a32 0x217612682768493 0x5f20a2c6ad0289) (w 0x1a34387491f8906 0x4fc1a7851893e7 0x5b41b58a16827f 0x27f6051890282db)))) (q (q (q (w 0x286e35c816912d9 0x2a9e31b82b30ca1 0x26ca597c2a90cc1 0xd44d64c27891e) (w 0xe43484c87806e 0xc0417b86bc9917 0x323e20d8c1a85ef 0x2cd2648c59b11a5)) (q (w 0x58c13e4c93895e 0x325e20b85d8992b 0x14da64cc1d704b5 0x222c3fb4c9b8bbe) (w 0x122c4784c9d8996 0xc7c0c2893491e3 0x7360b881cc993f 0x32860fe82010a6d))) (q (q (w 0x148a651c47b1229 0x58c49a4ca58c26 0x5840d64ca785e2 0x32ae054896c9953) (w 0x112a656c1351191 0x12c0624caf8996 0xdc01c81989963 0x52265ac36f1967)) (q (w 0x6640ca80bf0486 0x5261b5844c817f 0xba45f342438d22 0x214c5a08854996f) (w 0x10da65cc8350ec2 0x14da580c34b1602 0x14265dc5e70b72 0x1c0424c4cbd8226)))))) (q (q (q (q (q (w 0x104423246e78dce 0x1a6c0284701872a 0x32cc2264cbf8746 0x18d43294cb38d22) (w 0x30c41d14cc18906 0x22945e187b49987 0x185c17484af198b 0x33262cd8650998f)) (q (w 0x314a665c0371695 0x5ac5218c190b12 0x61c35086ba999b 0xeac1b78c190dbe) (w 0xf041a78c87199a 0x10e421d80c508d6 0x106c22683df162a 0xbf460046df90e6))) (q (q (w 0x31f4521896d05f2 0xf7c1d54c0182da 0x662666c0930142 0x5a4025827d0632) (w 0x24c6008ccd14fe 0xf7c58a86df0142 0xc66439841b089a 0xd3c0898c87197d)) (q (w 0x30c062846b0782 0xf7c58a84390876 0x3006439841b089a 0x1bdc61682f91491) (w 0x17ac663824d0f66 0x31a4234846d0f4e 0x90c580896d0746 0xf7c58a850306d6)))) (q (q (q (w 0x284439841b089a 0x300404e874f0126 0x1eb41a683190f5a 0x113443983df0632) (w 0x2eba18cc41b162a 0xf7c35b446d85ba 0x11ac24c8ba50dfa 0x106c21c843b0782)) (q (w 0x10e427880c28933 0x32c434846f78836 0x113401c81968dfb 0x2c046614baf8096) (w 0xf7c600c5030486 0x284439841b089a 0xf7c1a686df0126 0x30b6439841b089a))) (q (q (w 0x9cc30b864f10b5 0x4d421a82db048a 0x14e43ef87630bd6 0x161c2c6858b0d42) (w 0x1b7c046809d185a 0xc6618c841b0a36 0xe8c34d80fd00a1 0x11ac1e0834f190e)) (q (w 0x10e421d80c3018a 0x21cc20d844d07be 0x1eb43cf8c008d37 0x21cc20d844d07be) (w 0x47c2578c0e8dbf 0x11341ef834c9803 0x28404986df0836 0x21cc3cf87ad0d36))))) (q (q (q (q (w 0x19b218cc3190dbf 0x20fa65fc6630c62 0xe52661c84b17fa 0x1d04663c4130aea) (w 0x13c45138843106e 0xf7c023804d009e 0x113406280c306ca 0x11ac1a483390782)) (q (w 0xc6420d84390876 0x12bc3f24ccd90e6 0x1a4460e8bae999f 0x19ba357c6af1966) (w 0xba44524cb385fa 0x1d4c3f287e70c36 0xa5c0774cd18fb6 0x12e403682f50642))) (q (q (w 0x12441d1406d842e 0x3be23d87df19a2 0xbec53f8c7d0755 0x1374077829781fe) (w 0x11341ef809d08d2 0x24c58a86af10e6 0x95c18c8ccd0142 0x7640cd40ef8836)) (q (w 0x195c31b82c703be 0x307465a42c79836 0x1a0c355836b175e 0x1abc37286c90d9a) (w 0x31b460e81968d57 0x1a3c1d586ad02d6 0x1d4c6678cd08d93 0xf0c1634c1d8fb2)))) (q (q (q (w 0x1cc2163c41b086e 0xb1c023804f198e 0x1f641d186ab183a 0x11341b287db0fbe) (w 0xd2412b8b150d5e 0xb1e20d8c31086e 0xb1a355c5750e01 0x3bc26584dd052e)) (q (w 0x24c050809d0632 0x11341ef8b15199a 0x2122077c8730836 0xa5e3af88331802) (w 0xb1e5dc89a1175d 0xb6c1638a3b0755 0x162c42187630c36 0xc2465d42c78b12))) (q (q (w 0xd340b58c7d04f6 0x1abc38f844d058e 0x137420d8257162a 0x11341ef809d011a) (w 0x3bc20d80a10126 0x3be18c8873199a 0x289a163c01d15d1 0x113406283df003a)) (q (w 0xf04439846b0e3f 0x1cc620d84390876 0x3bc18c87ad0f3e 0x141c3128b3a9343) (w 0xdac26987ab0f6a 0x1e7c5748a270066 0xf7c1b287a90f5a 0x1aae02386aa9477))))))) (q (q (q (q (q (q (w 0x10bc31583491696 0xd9418c87a9088a 0x3bc3ce841b089a 0xe8c66586909677) (w 0x11341ef87ad0f3e 0x331260ec4690f3a 0x307424887b305d2 0x186c59d843708f6)) (q (w 0x24c05083190f52 0x21cc4d0809d0e9e 0x2cee077879d0836 0x113404980a11475) (w 0x268418c88730836 0x90c1a64a3b81de 0x28ec21b84690746 0x24c05087ad0f3e))) (q (q (w 0x21cc20d844d07be 0x1eca51dc0ef1342 0x189448287b512ca 0x141c2b18a3f0bee) (w 0xd94019836b0f56 0x32d61208330983b 0x1cb452481d5061e 0x1eb43cf80fd01d6)) (q (w 0x68c26e87b50eda 0x1cb435580c68e5b 0x10d41e18c1d0756 0x1114217862b0692) (w 0xd9404980a10f3e 0x21cc20d844d07be 0x47c18c87a905b6 0x2743a78b3b0f4e)))) (q (q (q (w 0x1cb651d80ef1342 0x13fc0ad841300cd 0x1ecc6498af118c6 0x10dc23d849101d2) (w 0x47c51d83b90e5a 0xc643d4841b0f4e 0xb6c43984bf011a 0x268404e874f1676)) (q (w 0x3be43984cb01de 0x30ac09e864d04c1 0x163455a87de8633 0x704366464d8b0e) (w 0x543ab41c18592 0x36e06d80c28593 0x4f413085870932 0x10e421d83391856))) (q (q (w 0x319c3db46cd8836 0x1c7a366c6cd0e5b 0x17aa38fc3390f8e 0xb1c2c6858b0496) (w 0xb1e38f80c50e62 0xce42358cb10d9a 0x106c21c843b0782 0x10e418c872c8d9b)) (q (w 0x3bc43986cd0836 0x11ac65882c68d9b 0x10e421d83c10672 0x2c9c39742c78836) (w 0x30c02780f508d7 0x11ec25f87c1018a 0x167a38fc41b0872 0x92c2c986fd0e2a))))) (q (q (q (q (w 0x4f4286899b04c2 0xf0419c871f1856 0xb1c20d84390876 0x314027846a8a1b) (w 0xc643a887c1023e 0xb1c366850d13b2 0x3bc20d843908f6 0x30b2163c873097e)) (q (w 0xc6605187c70f72 0x1f3c31f88990cb5 0x25843e084af09ba 0xc643e187cd0c26) (w 0x59c05f446b8146 0xdbc0368b110d5a 0x13c248869f0d1e 0x11341d186d70096))) (q (q (w 0x30c407f8b4b0e96 0x28c35786e509b6 0x1edc235841b0126 0x1ee443983190f8e) (w 0x1b616380ef0146 0x1004209800b00cd 0x3a40f985ad0c82 0xb8c309865f09fe)) (q (w 0x68c08f84af1926 0x2c00882c880cf 0xdac35586c8817f 0x124421b8349069a) (w 0xd941ef8c310746 0x1b403387cd089a 0x1f0418c87c30d5e 0x258404987b90f8e)))) (q (q (q (w 0x10bc163808d0146 0x18ac077841b088a 0x312036c873097e 0x1b40b3c0a1009a) (w 0xb1e08b84fa80db 0x32f2036cbbd00d9 0x1b436f42c9806e 0x28c3d6879f0e62)) (q (w 0x3be077806d0f36 0x177218cc2bd1991 0x1f0a209c5a10aea 0x11ae3e687cf157e) (w 0x18fc55f88e70ebd 0x2bbc2cb80f08a1b 0x643b840f18cc2 0x6400f819a8b3f))) (q (q (w 0x330c17480f08d3f 0x162c2f540f18ed6 0x15a45d346ab8b1a 0x1b2629c88428d5f) (w 0x14aa366c5bf0a9d 0x14ae09e8247026e 0x110236fc3d909f1 0x1bf62af85bb0a0e)) (q (w 0x1baa38fc6131429 0x1d7a3b8c4910906 0x14924d0c833095e 0x2afa4ecc5a10aea) (w 0xacc1244a15895e 0xbd417f86b88493 0x184c32c852885eb 0x2a409d88c89477)))))) (q (q (q (q (q (w 0xa7614e85ea95e3 0xe643e34b2784ee 0x2cee2f1864e8733 0x30763f28abf0fb5) (w 0x28025f7cbef0ea1 0x1abc4294c2b85ba 0x318e5dd84f2985b 0x2334154881b1451)) (q (w 0xa7c46a481b8b42 0x7ac2fc8a231242 0x15d44ec8521025a 0x18fc50085a10c26) (w 0x132c41e48d58346 0x32c660f883e9447 0x301a015c02b1731 0xf0c2ce4b998b76))) (q (q (w 0x16ec6394cbb8cae 0x1dc2639c6250a0e 0x1b643564cbd89b6 0x12ac34480be8db3) (w 0x1f043e7846b093a 0x17fc29040bf8346 0x33162fc85209987 0x21344218c7310bd)) (q (w 0x33262af8520998f 0x58c0b58c7310a5 0x333e0b5836e999b 0x36606e80d90641) (w 0xc3a06ec5071991 0x68c0e9430f8346 0x1c60d1807083a7 0x25ca3bcc1a30ef1)))) (q (q (q (w 0x68c17549738346 0xb960d182e485d7 0xb3a4c6c1a31319 0x68c22842cf8346) (w 0x28760d18a1c88a3 0x2a493c1a3124d 0x68c13a400b8346 0x277e0d189de84eb)) (q (w 0x42115c1a30455 0x68c00a40118346 0x1fee0d187fa802b 0x1092112c1a30449) (w 0x68c07944258346 0x2b6e0d18ada81e7 0x278a48cc1a31231 0x68c34949e38346))) (q (q (w 0x2b1e0d18ac68d27 0x2ed21bcc1a306f1 0x68c4614bb58346 0x2d360d18b4c9187) (w 0x2f8a37cc1a30df1 0x68c4f84be38346 0x31960d18c6493e3 0x2faa4bfc1a312fd)) (q (w 0x93459341a38346 0x2fae546885a964f 0x1af23abc00b0ead 0x845134cc985f2) (w 0x60c0364cd18a36 0x2a263468a8880db 0x32f2669c30511a5 0x125432b4cbd92da))))) (q (q (q (q (w 0x335e00a871a99ab 0x10242008b4d0016 0x5400887248803 0x90c1d144098016) (w 0x10dc54a80930696 0x2d3620d8aad0872 0x176a66cc5c31319 0x336e20885830b66)) (q (w 0x337616d811f118d 0xd3658a8b4d0699 0x23404e898f04d5 0x135426d834c931f) (w 0x2d360518438869b 0x2d343e74cdf8f6e 0x33861238bb8969b 0x33641964ce3824e))) (q (q (w 0xcd416c830e99b3 0xc3c1974ce58666 0x33941138231131a 0x15dc30d8a088463) (w 0x2cb43ae4ce582a2 0x2cb6046809d1066 0x28b416c85fd01e5 0x54430d8b3904e2)) (q (w 0x12fc66e809d0ebe 0x3bc596808d04fe 0x2ce416d876a965b 0x2cb4046884b013a) (w 0x10e426580ef069a 0x16941874b2d8836 0x54008875699cf 0x30a424f87550eaf)))) (q (q (q (w 0x12fc11e8577181e 0x28c3e087c3023e 0x3bc1a684cb12c2 0x10e420d8b2d169a) (w 0x5345c74b2d8836 0x111460f4b4d8aee 0x9cc1548654971f 0x17e43038597144a)) (q (w 0x5442bb85270a4a 0x23421b83490c36 0x1e743f387e5097e 0x1f6c20d8cdf00da) (w 0x106c21c834d165a 0x1f046008960944b 0x1f040338960965b 0x19e051808d0f86))) (q (q (w 0x19c16e8b39052d 0x10e4325808d013a 0x289425f841b0996 0x230a033c34d01de) (w 0x9ac137877904a2 0xa5e30b82dd1236 0xb7448d86931171 0x54382434d8c2e)) (q (w 0x12bc45247058016 0x10bc27684648ef3 0x2ce631588b9888a 0x24143a9809d0871) (w 0x106c66f8b390fb2 0x289403387e70c7e 0x17f412889e080cf 0x23062f688c0944b)))))))))) (q (q (q (q (w 0x195a59cc41b19c5 0xdc2264cdf8572 0x24c0638ce38d22 0x96a674c41b022e) (w 0xeec1d14ceb8bc6 0x8454a82c719d2 0xb1e449841b086e 0x106c0498ce31695)) (q (w 0x136c1ddc51b0746 0x106c03384370042 0xe5254ac4d51126 0x11c2008b4b8b06) (w 0x11341b28349018e 0x100402e8b4a99c7 0x1d1c22683650692 0x10dc41e8ce30226))) (q (q (w 0x322c22644018836 0xe8c17d89bb14a6 0x1fda5a5c4db09aa 0x2822645cc8f0bc6) (w 0x322c54a4a098afa 0x15945b74a9580ce 0xeec233840096df 0x132c21b802100ce)) (q (w 0x1ecc22683df1126 0xeee20d8a9500da 0x149c3038b6504e5 0x21240a8861b0afa) (w 0x2a543d983bb0696 0x224c04684370692 0xeee033806d0836 0x1006005801119ad)))) (q (q (w 0x96c62481d7063d 0x3126299817296cb 0xeec54a87a10f99 0x28c3e043bb80ce) (w 0x322e6758652952b 0x10dc1a580211695 0x335e20d80670872 0x285e44f8b91142d)) (w 0xb1a5c8c51b19ad 0x1492163c4c70982 0x66bc5770b42 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,76473671809121789301661864),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,6789194545579406041221),(20,1148544913472413864),(21,98967322140813),(23,125359158239381),(24,1139536064345972893),(31,9076843046387410083975),(33,95668787273879),(44,8117535783463230546077),(51,2555883223589989105891431940792384),(52,136353871233108),(53,108312969494662),(54,544992735355641897),(55,37887460549781589250162963966414004372),(56,4422080338314117699579800034803847),(57,136354073288824),(65,62871263855893024783581320),(85,572024229395554336),(95,626472015457704107058121146420),(101,139103590383803),(105,69825498636353),(108,418870503634346005),(109,51131384569876),(110,1099008066954502340),(111,1148555359436914878),(115,981897982156210240),(118,68725651152941),(119,756671264831758421),(120,42208120860549129477021772296370028572),(121,9408947485158948569250),(146,1108012515215138985),(147,15089819494550180372486),(148,3837386693622905561120),(149,468429889805295621),(159,3837377684775725506565),(162,14905203422929881440260),(163,10773348923201055662084),(164,56630687973383),(174,810742502202318980),(175,1026915284316102788),(176,1026919682631049348),(179,5704589317),(182,4464575992130506661895),(185,10847144907794660253702),(190,50583642480708),(191,126455112851590),(192,126455515504774),(197,1148553160413692070),(201,9408947493957323702462),(209,77078356160925530878091426),(212,2150098844208105591415719610859524),(219,981902380337037398),(220,136905708437688),(222,69826371108929),(223,572024229395554366),(224,307041168638452088749129302044),(227,1112492474403037348),(230,57181517570055),(232,4362584112),(233,102266259734690),(237,4362461201),(244,1067459227310989472),(274,9408947493955041632418),(277,869296994543485073),(280,77076142272406910355652768),(282,572025876515348512),(289,123616465476733269268643844),(292,68723436593188),(309,846777897163456660),(314,626466575771392427262316134560),(331,77078355922229802220986516),(333,468429892288651341),(334,441397847687389234),(336,9187550532977523703905),(338,74357940935341591244529842),(355,32040113316030520756969537),(356,79791723824979960513241092),(357,468430992873914404),(358,1031430430090764457),(359,869298643609600157),(370,851279847053607069),(371,139102986346669),(373,1139514621251829917),(375,1135011022027219100),(378,1783483730917580844),(379,14905541226988472623148),(391,1148524020670759074),(396,563017030409134125),(411,80273342496835),(415,224307217989731),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,9408978994412817653929),(424,1459212463857246212),(425,1459221259950268420),(433,1026937276964839556),(438,1468220762757849127),(439,1468229558850871302),(444,8043748802220791185540),(447,1035945575865442438),(460,8117134914162153488436),(463,1044943978355630216),(465,15053020595190753755202),(467,923326993851793540),(469,30830486412040401280090116),(470,932334193106534532),(472,33551602663459632861003820),(473,986377388634980484),(474,4949452701291341344343972727504932),(475,119860593524899),(477,5111479217584038084176735086764117),(478,53332622811168),(499,38387453479846891496267846),(500,1139547610292125880),(501,8781695134059420057773),(503,9372008966515296960686),(512,1135026966690889852),(516,1035947774888738918),(521,139103590547632),(530,9335178503470605254818),(544,9408911461862038323398),(552,9298230997419579539660),(565,8117378109642684268596),(566,1139514621720789020),(568,1035945570562916393),(570,101716705206406),(574,123314344747336099095494722),(588,2515281263158860577172744036384788),(604,14905446628855839596585),(614,56631627472937),(634,5704515613),(642,1148557009912430780),(644,15436906723),(646,9408979009256022638620),(653,67),(655,9335151505514488570013),(658,1062977070777794724),(661,21103644531929143125007023640412209156),(668,58830852235332),(670,140204444541154),(671,1148555905367113890),(672,139654687866976),(673,10773132750418941878293),(676,1071984270166769830),(678,1148544912331382946),(711,17614360195764928003663795611616059396),(712,2150190453584585937947240675246101),(713,468429893160902701),(714,1319612968828518444),(718,1639370194458083372),(719,468396903785209861),(728,1135037413527748780),(731,1648378493358686257),(732,1648386740299874350),(741,1144045712428351662),(743,8818611126460476784800),(762,6936804533563372576901),(775,563000536660975669),(785,136905774579798),(790,1121532109519233172),(796,69826371084375),(797,69826370846779),(798,15053110685878018850874),(806,105561505751093),(816,139104060407996),(818,6510272582),(830,140203706269886),(831,140203236368560),(832,463926290513526825),(833,1751936540138848260),(834,1040422),(835,1769950938648330244),(836,1148557009711014095),(837,9335097462319832473764),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,9408978994413287415970),(842,19948751844240868136501252),(844,3252489),(845,32040260853950463714066452),(847,468400752277233669),(848,58830852235300),(849,207993875794555023565875363844),(850,68725181653069),(852,68726725238869),(853,7181320242),(855,140203236311206),(858,1769972931565568044),(859,14352044320389790793794),(860,1783483730447679532),(861,14499618272979467206722),(862,1819512527466643500),(863,1842030525603495980),(867,9335174023513095176360),(868,125351507066948),(869,7859209291242790887558),(870,9076838540037124907174),(871,69825297104955),(872,563003285440045109),(874,563007134804353069),(875,1787975785739788320),(876,2662693),(878,2679109),(879,436900846203625504),(880,3252551),(881,3318087),(883,2515281263158786803703400460992540),(884,14942340130748496445506),(885,14610298737421724516418),(886,103908211408928),(887,3252585),(888,3318097),(889,136353737015382),(890,9076870068535266394199),(891,436901396496424980),(892,981897982156251301),(894,140203236565190),(895,563003286044188704),(896,74961961069244091842723976),(897,80273342496875),(898,8043708269822064246824),(899,1026900988382969956),(901,954843394345042004),(904,864771401797632064),(908,1652857348336697348),(909,1134987379439861884),(911,1139536614974324900),(912,1143994578694602878),(913,963850593599782998),(914,1035908187637710950),(915,1008886589873487968),(917,657604719426961424),(918,105565196288020),(920,3911160151423622594580),(921,75566940623003906559590578),(922,1747442840008957956),(926,8486529173794392449040),(929,810742502202318997),(933,68723839295520),(938,140203303493808),(939,981897982156111924),(946,69825901109289),(952,119688268305299409180672066),(954,1062977069435707568),(955,53332488618013),(956,9408979022453115682973),(957,1148554809681100897),(959,68725181661213),(962,53332421550148),(966,3984965149811403989012),(967,1144034165945630846),(969,27490542460937),(971,4362469408),(976,532533),(983,69825498636358),(989,3984965149812410720297),(996,90713736257586),(1001,3837377668281373466665),(1008,69827377856572),(1013,563000534513369133),(1015,2150098844208105591415721020260358),(1017,1117012568181407864),(1019,532530),(1020,68725986992195),(1021,1148541615004549255),(1023,3557031965),(1024,9335178535360200933549),(1025,4026966036),(1027,1116972980930379896),(1029,8449437547607555735699),(1031,69823350931488),(1037,9335083946571133788180),(1045,50583374045252),(1052,722988418740655753939327975428),(1056,1035953266741813289),(1058,56631157776425),(1063,454896551270432809),(1068,139101979713693),(1070,4161232934),(1072,6509895697),(1076,4362567712),(1077,4362567709),(1078,463924093772251215),(1079,69827377741886),(1080,8523849822),(1081,6308946005),(1082,68726255427661),(1083,1040471),(1084,5704745013),(1085,57181517430822),(1086,5704687648),(1087,8523849825),(1088,1121530463204991160),(1089,1071984270166614182),(1090,140203706269907),(1091,1007678),(1092,1040478),(1093,6308945971),(1094,507957),(1095,1148557009912430812),(1096,1148557009039884501),(1097,50583374045204),(1098,8523538517),(1099,32988906012701),(1100,1067452076055625780),(1101,134702322122872),(1102,869299194305118383),(1103,495453140528439366),(1104,98964100251700),(1105,105561170018368),(1106,1148557009576755388),(1107,66498004196050638557839424),(1108,13540387581146570522690),(1109,1148557007965880501),(1110,1148557007965921461),(1111,51682885673030),(1112,9335151507164830122180),(1113,9335151507164830122197),(1114,9003074083391570215081),(1115,69826371108951),(1116,136345952116821),(1117,1148557009576886460),(1118,69827176415297),(1119,8412724170455587283040),(1120,1112492474403037332),(1121,869296994543542434),(1122,7822288786995836600404),(1123,869298094323605664),(1124,3557064724),(1125,136905640345652),(1126,139103590645948),(1127,139104663568468),(1128,139104663273524),(1129,262470492037476332793191841836),(1130,1148557008570138820),(1131,9002857885867424587923),(1132,9002970478057333629075),(1133,1148547662922252463),(1134,9335178538107838931125),(1135,1139548159443738805),(1136,12818636841),(1137,17282012711237326575327518455906025508),(1138,1148547662922703024),(1139,1139548159443640477),(1140,105007722922016),(1141,1148553160883462334),(1142,139102986543292),(1143,139101979771037),(1144,563003284902903825),(1145,1148554810553598136),(1146,1121531562716209321),(1147,8560158546095726952584),(1148,1044936279962443912),(1149,139102985756733),(1150,47834460618772),(1151,563003286044024861),(1152,9335052421375286984858),(1153,382843355748802580),(1154,1139548159779184797),(1155,1139538263033618601),(1156,1071957877995151496),(1157,869295894495019144),(1158,69825297129510),(1159,1044961022799683748),(1160,74357940935341590908985522),(1161,45633759518740),(1162,53332622934081),(1163,274854729019115366590001463342),(1164,106115355779234),(1165,1098981675520925859),(1166,69823350833184),(1167,68725584339012),(1168,1148557009711120606),(1169,122602056810528),(1170,995412076687171719),(1171,1139514621721690274),(1172,69827377741889),(1173,4026966052),(1174,959366236432547868),(1175,554002134774620196),(1176,572010484829143110),(1177,76473561146694288360972484),(1178,4161183782),(1179,3837386693623106936873),(1180,95668787273862),(1181,109413085282471),(1182,604186074354943536038968729682),(1183,3837377660034230853670),(1184,76473634987712128990462130),(1185,414377900465627165),(1186,436895898602479645),(1187,314473646127153998484904353836),(1188,69827377725500),(1189,68723839205405),(1190,69827176357953),(1191,9187541525778134745284),(1192,8117414155484147056661),(1193,62870636653085369849487502),(1194,434214),(1195,68725651243059),(1196,97318054715526),(1197,869299193499615293),(1198,130857454665901),(1199,130300517498972),(1200,98966516178965),(1201,114905475416096),(1202,69827377856604),(1203,604184865318429912086009036892),(1204,68725181521973),(1205,869298094524981415),(1206,1787965337157812228),(1207,414377898519330836),(1208,869298093920936096),(1209,9298230997419579277484),(1210,69825498677280),(1211,68726725247014),(1212,2751725585),(1213,563017029805252677),(1214,81919790981188),(1215,1040433780048076967),(1216,5704687652),(1217,563000534983155732),(1218,495453140528119846),(1219,9408965512754617892927),(1220,563009333223923732),(1221,563007134804615245),(1222,869298644079460514),(1223,475424592351793369686978592789),(1224,68725651431484),(1225,563003285440069692),(1226,105565935485101),(1227,9335151507164830122148),(1228,1071986469257322701),(1229,46732801359908),(1230,53332018634781),(1231,6510256181),(1232,9335079443514820132892),(1233,864776896872185889),(1234,105563586043937),(1235,69825297104947),(1236,436895898602283028),(1237,13355376722),(1238,5839044646),(1239,6510092308),(1240,436900846605959197),(1241,53332622934045),(1242,794644),(1243,963849490866184201),(1244,108308070047826),(1245,532518),(1246,1148557009711120574),(1247,8560320698775009263749),(1248,29139205685253),(1249,9371909852130196578344),(1250,382841706011574301),(1251,562996686222671901),(1252,4362510374),(1253,81919790981202),(1254,292766963879641105),(1255,486445941139071012),(1256,1148547662855143593),(1257,130857454641328),(1258,13825794191),(1259,495453140528324678),(1260,139103590449316),(1261,68725315903517),(1262,129757943177392),(1263,77076142290422957662797969),(1264,9408979023552426016954),(1265,9408708773487171616928),(1266,562996688168656916),(1267,136905574113464),(1268,1121523316177813670),(1269,1031445275242807444),(1270,869298094524858513),(1271,73752887558569537844977832),(1272,68009198625294443101831325),(1273,1643872141999194156),(1274,8523849815),(1275,9076870067985173766183),(1276,1144052858179518559),(1277,9261364506677715837076),(1278,46733808074805),(1279,846777897163235461),(1280,139105000005820),(1281,9408911461310067622054),(1282,1022420481855627428),(1283,140204511650014),(1284,604183957406390950413750010004),(1285,130857253478576),(1286,1067447680156934276),(1287,9408911461862038323366),(1288,127008962699430),(1289,544996034964398118),(1290,1148557008570163357),(1291,906210194384796718875747663942),(1292,69827377684545),(1293,2150098843603384418182525842767876),(1294,1139516821281816738),(1295,562996688168853533),(1296,9076870068535266418886),(1297,1135030259721953367),(1298,9408979010356273127603),(1299,262473514794756239832709087236),(1300,9335115476717939490980),(1301,1148544910586355878),(1302,9002880403865561489436),(1303,8389140509),(1304,9003002017000365129797),(1305,129757943029936),(1306,262468981064678267941168398340),(1307,1148557009710989502),(1308,76472970796818191319736488),(1309,76473007717346079250292900),(1310,64079746868077093224218708),(1311,74357498236005667501834374),(1312,17594132267013),(1313,60480052568105),(1314,53332488708128),(1315,8523669545),(1316,32040334546338520517099524),(1317,69826438225958),(1318,490942942623146004),(1319,5704515603),(1320,3837386691975785865248),(1321,507923),(1322,4021840609817492029444),(1323,572010485097603104),(1324,1148557008100319422),(1325,53332421550112),(1326,77078171589914098054824056),(1327,679998),(1328,1139544860908814523),(1329,307041168527758110209454997532),(1330,802217790291433690200889655300),(1331,69827377872990),(1332,9002857884217955876896),(1333,9408974512256620175567),(1334,468430992672604201),(1335,8523726945),(1336,1148555360443285679),(1337,1823994134915096582),(1338,140204712829133),(1339,8523227183),(1340,3355779079),(1341,604181540181999570305777287332),(1342,121501739794452),(1343,2751725575),(1344,69825498578976),(1345,134702322122836),(1346,563003285440167968),(1347,16912310332),(1348,262462633392378466706752110620),(1349,869298093987987519),(1350,8389484636),(1351,53881573187643),(1352,68725651284027),(1353,69827176046639),(1354,1008905279020638229),(1355,69825296998447),(1356,269901155104287026273338302525),(1357,1220640),(1358,8560081976655523119113),(1359,56629211316271),(1360,6912622599),(1361,2150190453584585924434242635448324),(1362,468430992672694351),(1363,68726724976693),(1364,140203236540631),(1365,37480722203628425615786028),(1366,55531511914501),(1367,42374132308861689457427293019811840038),(1368,32038895664264827462058000),(1369,32039854998555396720312336),(1370,563017030878896181),(1371,959375034069352613),(1372,1139542110049312935),(1373,3099395315889445421062),(1374,1035950524204638342),(1375,140204712960220),(1376,139105000005852),(1377,139103590645979),(1378,401455),(1379,1148544911525945506),(1380,6510329948),(1381,4612235513113438953532),(1382,1044961020786016365),(1383,9408974506756511072358),(1384,46731995906053),(1385,486445941273698340),(1386,262473817100029646078455365636),(1387,1044961021591658672),(1388,869298644079050780),(1389,77078356160925530475372706),(1390,1148545463832150192),(1391,486445941273698372),(1392,1148557009039663285),(1393,139102986404013),(1394,6510313559),(1395,468429892825489444),(1396,30225949706249592599789572),(1397,20605184100368234123130393486312914948),(1398,1108016365720871127),(1399,9335043396581295685780),(1400,46732801286149),(1401,9003002020299101733012),(1402,37480722217145821701881905),(1403,37480722140567033904218156),(1404,8523702366),(1405,9003056068993060610221),(1406,53332153073696),(1407,69825297129531),(1408,3837377684775725842509),(1409,140203236507838),(1410,9003074085041173471396),(1411,140204444524728),(1412,9408979022452310376605),(1413,1148557007496159389),(1414,1121527164602982497),(1415,563003285842878496),(1416,563000535318634528),(1417,69827377872958),(1418,712771),(1419,4026966045),(1420,335889),(1421,6509994013),(1422,53332018757661),(1423,140202632265903),(1424,53332488675357),(1425,122602056712224),(1426,73752924452054386326446228),(1427,53881573171238),(1428,9076870068535266394319),(1429,1148545463832297679),(1430,626464762382644944185229475861),(1431,139104060407869),(1432,140202833731774),(1433,70126147096801536703266948),(1434,1139540462862344349),(1435,9335178535359059861661),(1436,15089828512195668254741),(1437,68726725247027),(1438,869294245227577508),(1439,1564722),(1440,1148557008301367453),(1441,1148557005818339421),(1442,67076786634805),(1443,1040437),(1444,8302034753246813757597),(1445,262472003526819271502291542020),(1446,125907236135081),(1447,53330676531248),(1448,6510092336),(1449,8560050449808729710728),(1450,140204444541112),(1451,604186074354943536045479108789),(1452,5132068673496698212052297502367925),(1453,1071984268623028369),(1454,572025878663061569),(1455,140202632142911),(1456,8523358268),(1457,532540),(1458,16616688747296235092697038377055305734),(1459,1062977069368484009),(1460,1139516820744904864),(1461,73752924434039987816964244),(1462,1071986467646464175),(1463,9003051565391419875492),(1464,69823350931504),(1465,9408911464059450671280),(1466,1040434),(1467,1071984270166909094),(1468,8523358258),(1469,140204712960188),(1470,1062977069301235887),(1471,62871706577752443885592712),(1472,1121531562716307637),(1473,1139536614571548829),(1474,1148557008569802909),(1475,436884902144081949),(1476,53332488675360),(1477,604186074354943536044875022504),(1478,53330676531260),(1479,139644487065687),(1480,2555883223589989132914679308017749),(1481,1139547611432681641),(1482,1148557009039925461),(1483,1139547611433066680),(1484,140204511649982),(1485,76473560916982665657426068),(1486,6308945958),(1487,981901280825409620),(1488,8449455565305607004329),(1489,1040432680737775752),(1490,5839167558),(1491,1148545463832068262),(1492,76473782453559626918526997),(1493,887308094182588581),(1494,1116968032187777040),(1495,3837314625581896466439),(1496,252559716987521837668862312452),(1497,6308945982),(1498,76473782561661418252648610),(1499,434205),(1500,47834259144711),(1501,1468229559052197894),(1502,6510272597),(1503,69825498636373),(1504,563003285574426689),(1505,8523538497),(1506,136904701386933),(1507,103912372183072),(1508,53332622835729),(1509,14965989458),(1510,1067410293070250020),(1511,140203236565207),(1512,22542136016913),(1513,1148557009576632508),(1514,1121531563521540265),(1515,9335097462319832539309),(1516,1148557009174192318),(1517,140204712976574),(1518,140200484135007),(1519,572025879535558743),(1520,563003285574426644),(1521,77078319204407881946759340),(1522,9076843046387410346119),(1523,9335178535359395365021),(1524,9261364524271848161428),(1525,16912310364),(1526,6510329936),(1527,76473782494092579695919132),(1528,139101979811997),(1529,1148554809747972277),(1530,544994935452770340),(1531,53332622876701),(1532,9150242661430939549736),(1533,55528894308372),(1534,1139536614907093149),(1535,6912647209),(1536,1139534415682609309),(1537,16711680064),(1538,139102919237789),(1539,1148555359906750654),(1540,2990417),(1541,139101979844796),(1542,5839044627),(1543,123709958095008),(1544,4094124070),(1545,468430989384081446),(1546,9371702663459204046949),(1547,1144030862041161815),(1548,311315),(1549,563017029335531597),(1550,9408830375071331418176),(1551,139652338819167),(1552,9297861653862831333392),(1553,76170222544800060187263008),(1554,981897982155816976),(1555,68725987065885),(1556,1013431975707672733),(1557,1139548160047718581),(1558,9408974493560760926310),(1559,8523726935),(1560,6107619410),(1561,8523726910),(1562,121502545084448),(1563,2576128491667288936085707345477676),(1564,1022438075987951764),(1565,12876304794493026664514),(1566,125909249728676),(1567,262463237744553761983627837444),(1568,274853519207743932435632537604),(1569,17614096561584327188230061121174118446),(1570,8412679160296561352741),(1571,1071984268623061157),(1572,88859700516782703827542022),(1573,1148557009912447198),(1574,136905774579814),(1575,1008926177124515936),(1576,139104194724045),(1577,262470492037476332790507159556),(1578,14905446628855973748768),(1579,7121298999746992775313),(1580,60480119693350),(1581,1564725),(1582,454892702778335252),(1583,8560118009301034123397),(1584,116558701961237),(1585,98531217871284161563123718),(1586,71939646596761015184359593),(1587,532500),(1588,119687567288493311217205314),(1589,8117526774614708363397),(1590,468430989316923400),(1591,9002826357370357186621),(1592,9999654948),(1593,140203236565158),(1594,14965989461),(1595,262474119257666047147430658054),(1596,56629010014249),(1597,105010273099817),(1598,6912720937),(1599,55531041890345),(1600,9187541525778134745297),(1601,1071984270166507591),(1602,8302034749398522790045),(1603,5838544903),(1604,69825297104934),(1605,563000534983155748),(1606,5839044670),(1607,563017029469773901),(1608,20771398479259925572409339057071931438),(1609,1139540463197888669),(1610,1368126),(1611,1071986468787191953),(1612,270245118056210477),(1613,554003234286264358),(1614,6510272577),(1615,2398355985748044619813),(1616,468430992672546863),(1617,121502545199169),(1618,9335115478367811158180),(1619,12819161141),(1620,4706083583113257583045430704406660),(1621,119989023840511190087385094),(1622,11073396756),(1623,6510272594),(1624,1144037465016746079),(1625,69827176546369),(1626,869299194304921745),(1627,9335178535359395307677),(1628,69519912916717590018785308),(1629,110016861721360227189096492),(1630,20771337604794015790831527163542421508),(1631,626471413061253009550160543838),(1632,68725584339004),(1633,9261364533069216522436),(1634,9113790580479540109508),(1635,747666814557536356),(1636,14905446628856175214636),(1637,4765261831),(1638,9408974510600371904551),(1639,12027628455864977121286),(1640,32040223973969267557703701),(1641,262470492037476332793527386156),(1642,563009332753956893),(1643,1139536612960837796),(1644,631421660474564911840047268002),(1645,123706870669423),(1646,1013416031178530973),(1647,563009333223759925),(1648,47834259169287),(1650,8449491592453157101716),(1651,9408906956610593087650),(1653,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc28688d51341 0x10e404e82c70776 0x106c03384370692 0x181c2be8526858f) (w 0x1dac0a882e904e6 0xd2416386171096 0x10e421b808d013a 0x3bc1dd841b1722)) (q (w 0x4c40968270858f 0x21ae154886a9343 0x106c3e1834b1695 0x10dc010851b0f42) (w 0x106c03382c70872 0x22642fc88b49697 0x184c285864b017e 0xd241dd806d0f36))) (q (q (w 0x132c20d82c7086e 0x28543a740bf9696 0x1f2245ac06d0f4e 0x22d45008cd70552) (w 0x2d2c05f8247014e 0xd241dd863f0996 0x2fe20d8439086e 0x19c05f87a10f9d)) (q (w 0xbac3304067858e 0x31c6438aea817f 0x47c11842c78142 0x28464386908777) (w 0x1f2606180c7149e 0x28434dc69b0e61 0x294c13e803912da 0x1b45d287c901d6)))) (q (q (q (w 0x136c398c3a30dd6 0x11a4248851b0f93 0x12443e448b580ce 0x31ba3e4c06708d2) (w 0x212418e861b02a2 0x179c5248b01043a 0xbec3fb83ab048a 0x31c3f28747190e)) (q (w 0x106c07a811f023a 0x2840498c0f174a 0x1b9c1e0843b011a 0x20f43b48ba507be) (w 0x11ec25f841b116a 0x3bc28d806708d2 0x87607b80c281df 0x3be0778a15813a))) (q (q (w 0x1fdc2f38b010a19 0x1b9c1e0843b1752 0x192c26584690836 0x19c23d88ad0c7e) (w 0xd3c21d450d89b6 0x14342498730869f 0x19c23480ef09b6 0x2dba077c51b0996)) (q (w 0x1bda249c61b02a2 0x11a42788485058e 0x11aa163cba507be 0x1edc3fb85e71602) (w 0x2744b086e7023e 0x11ec20d80f50186 0x1f045d283df08d2 0x19c3dc87c9058e))))) (q (q (q (q (w 0x1f2416387c1181e 0x1ee4033847b097e 0x12406340ef81de 0xc241618cd288d7) (w 0xe8c59c888d1006 0x1fc42488469090b 0x14360778067090e 0x1bde114823303a5)) (q (w 0x1432398c583035a 0x1fc424c450d89b6 0x95c2658a95176e 0x121224cc50d01de) (w 0x124428d846909b6 0x17aa242c0ef00ce 0x1a1c31e86b11892 0x10ec05480971672))) (q (q (w 0x113418483050782 0x136c44686e704f6 0x19c234806d090a 0x106c670849909da) (w 0x1216077851b048e 0x1a9c2f5850f028d 0x22c34886830c7a 0x8c15880d70582)) (q (w 0x1254464825d0876 0x91c28d8485014e 0x1b420d80ef19c2 0x1daa045c06708d2) (w 0x3c43e740d7843a 0x23421a809d0146 0x11ec03682c70d36 0x22d4433880d00ce)))) (q (q (q (w 0x2eec27c40678116 0x3be11e83308117 0x13aa033c06710e5 0x3c651b89bd07ea) (w 0x249a163c4a501cd 0x19742ee8485840e 0x185c2d3840b18a2 0x1bdc2e185d88933)) (q (w 0x19741e382d5124e 0x185c31f85a70cb6 0x143e37d83fe8a1b 0x2c00a8011002d) (w 0x1abc6538bda8c7b 0x1f2609a85168df7 0xe5245ac1511411 0x8544744a0980ae))) (q (q (w 0x10442c185da91d3 0x1c1600887049603 0x2f325a5c1fd02e5 0x27ec46f4b6f826a) (w 0x6ca4fdc61705ba 0x544166857d1186 0x2ea632181d29723 0x2eee04980a10d21)) (q (w 0x13fa033c87700cd 0x184c6614bcd880a 0x312656085770b42 0x2daa64cc1d91931) (w 0x14e421d8843011a 0x9c43e48ae896d7 0x210a574c08d0042 0x2dae29c8b6b0c36)))))) (q (q (q (q (q (w 0x161c327843518cd 0x16342f5824516d6 0x106c03687ad0b16 0x319a653c0670f8e) (w 0x329c42d861715d2 0x93c3fe839d0b0e 0x16342f5824516d6 0x106c03687ad0b16)) (q (w 0x1132574c0670f8e 0x2ba620d8ae91996 0x121c3b183bb106d 0x1e2c2c3864f092a) (w 0x272c14b4b6b8b1a 0x2dac1cc885b08f6 0x1eb420d8ae90fbe 0x225442f87c700da))) (q (q (w 0x186c592439980ce 0x23421a85391086 0x194432782a918ce 0x1f1c13f87df0b0e) (w 0x17ac122806d0f5a 0x162c20d858d0732 0x1a84421453980ce 0x1d8a574c13502a2)) (q (w 0x23404e827305d2 0x14e442d8c670c2e 0x17ac122827f0fbe 0x2ba42c5841b0b1a) (w 0x1b43d687c70732 0x106c5a2406d80ce 0x1b4033858b0b1a 0x1b604e876680cf)))) (q (q (q (w 0x1daa1ccc4cb1075 0x2743ae4539813a 0x2c961e086e695d3 0x2202516ca2d0ee5) (w 0x5343454b6b8ade 0x332e2df8546994f 0x2fe2669c49f0fe5 0x60c13581af015a)) (q (w 0x8a44b94ce38bea 0x334a674c5830b86 0x160c6078c2914d6 0x16640ed88d299db) (w 0x1141a4870083b7 0x2b40c088fd17f2 0x10bc1358ce3011a 0x160c2fa8183088a))) (q (q (w 0x214428181db0f92 0x14fa0edc0670a36 0x76c2dd8a0712ba 0x1354676811d0e8a) (w 0x192c28584bf09b6 0x19c3c883bb0fc6 0x33a20edc4110b06 0x142c43981db0386)) (q (w 0xaa415782bd0c96 0x1e441dd87e316c6 0x76e03389f510ca 0x20ea1ddc4cb1229) (w 0x19c0ed8701977a 0x1f2603689e483b7 0x19c5fcc7670836 0x336433e41db83b6))))) (q (q (q (q (w 0x17142ec4cd9847a 0x249c32c822919c7 0x33b6036843899d3 0x33be174806d0185) (w 0x229465b847b19d9 0x33bc44a88650c7e 0x20ec033841b01fe 0x2ef403388631136)) (q (w 0x33ce44a886499e3 0x33c443187e3069a 0x26ea0edc06703b6 0x8a40d58cf182c6) (w 0x201a67ac79105ca 0x2b40d981ab007a 0x2e8413585f50dee 0x5443c8857719ea))) (q (q (w 0x76c033884717f2 0x33743e4876699eb 0x2b923e4c0670836 0x1f2441d8cf7890e) (w 0x1f260338cf50fc6 0x219446f8b790fc5 0x9b445282450c06 0x211c30d84af05d2)) (q (w 0x16842bb852299eb 0x9e4122826c99f3 0x186c08482fb19de 0x74a67dc767108e) (w 0x2ec2d780250412 0xcb430182530cba 0xb34461826b04da 0x33d467d87e305ba)))) (q (q (q (w 0x54430d8791085e 0x960338863108e 0x2c822d7c5af03a5 0x12246764cf58912) (w 0x21945c28cfb8ece 0x218c423841b177e 0x19c012883b00ce 0x1a2e34581d2804b)) (q (w 0x960ed87c90049 0x249c5d08a050d15 0x76e0d781b30406 0x2f52345c1090185) (w 0x184441f87c98c3e 0x54447c81da9743 0x23e601c83aa83b7 0x30c06282c90899))) (q (q (w 0x2f5623180248593 0x33f617488c11725 0x28261ba84031411 0x74a67fc61f11e9) (w 0x9bc13582510296 0x2efc4fa883c9a03 0x90c23e4d0397aa 0x90e05080930836)) (q (w 0x2b2223ec4870871 0x21ca682c445183e 0x2f545d08d07971e 0x18443e480251a06) (w 0x33f457447c9804a 0x10ea5d0cbbf011a 0x1a2c3734cfd8696 0x20cc325841b19fa))))))) (q (q (q (q (q (q (w 0x21cc26c84d30872 0x2e844d7851b0836 0xba446088f48dcf 0x33fc046809d0ed6) (w 0x20fc08b80c30b0a 0x1b9e2c28cff0dce 0x71c2818b6f0cb9 0x18bc16e88350bee)) (q (w 0x184441987d916d6 0x23742fb862e838f 0x11ec68248dd8c22 0x71c5df87e711ba) (w 0x2f543e48cff0dce 0x1d220e3c0250b0a 0x1a2c3ec46e7822a 0x23405682dd0eba))) (q (q (w 0x1c9c129880b04da 0x202c1a04b6f82a2 0x1daa405c9a1116a 0x33d45df8721015a) (w 0x16c2318b6f1016 0x1f240ed8cff00ae 0x943088585038e 0x71e4fa87ce804b)) (q (w 0x9403384630f95 0x1f2667b87c083b7 0x202e01287cd03b6 0x1eda45ac60b11e5) (w 0x1f3a4fac75105c6 0x202c2c288b5177e 0x76c3e080670f96 0xd3c1644025804a)))) (q (q (q (w 0x1dc41d186991776 0x76e20d81490922 0x1d142f8811314d1 0x8fc515854705ca) (w 0x2c040d081a50452 0x9fc3f186250b76 0xb262c182830f22 0x106c0ed83670899)) (q (w 0x2fe416488510906 0x211c13f87e30306 0x19c14188651076 0x1bdc2e18b0083b7) (w 0x218c45282d5124e 0x1e4423d81db1136 0x19c14188651076 0x5240508a4883b7))) (q (q (w 0x3fc17d80c3057a 0x20ec164885116c6 0x1f8c0ed8ced10ca 0x106c033828304fe) (w 0x218c31f8cb6869f 0x76c676834f1136 0xa0c432883b0836 0x9428d889500ce)) (q (w 0x21921a7ccf703b7 0x218c1748bbf1686 0xa0c0ed8cfb069e 0x2b9420d8067004a) (w 0x52465e41db83b6 0x286443282c910a2 0x9fc3f18bf90836 0x19c14180a10126))))) (q (q (q (q (w 0x52603382831076 0x60c3a28bad16a5 0xb2408980c28593 0x9f40b181510aee) (w 0x9fc3f1851b0292 0x1f8c17d80670506 0x526033828304fe 0x44c10a8bad0359)) (q (w 0xb260c18321063e 0xb220a4c14910e5 0x9e40b1824518de 0x15f40a8861b04fa) (w 0x9fc3f1841b1396 0x17043f942c98506 0x52417d82c8869f 0x19c141827f0fc6))) (q (q (w 0x181c63786568293 0xd2451385270786 0x284263857d086e 0x2c3c23e84f7011a) (w 0x106c0a48117090e 0xa0c13f87e30a36 0x54430d850b00ce 0x19c5c188628293)) (q (w 0x33bc46642c988f6 0x218c16487670212 0x33b2164c47b00ce 0x218c20d82c917fa) (w 0x52445c80671076 0x9fc14187e303b6 0x1f020a4c067004a 0x19c3e581db88c6)))) (q (q (q (w 0xd45d842c98292 0x24841088bb48d33 0x18fc376865e9017 0x11ec24388cb0f9a) (w 0xb245df87cf022e 0x943e582850f6e 0x141244dc14900ce 0x226c57248b98b52)) (q (w 0xa143db82fb0592 0x19c01281490f96 0x5262028ce8804b 0xb262e386251241) (w 0x282a44dc4ad19a5 0x1492465c5c30452 0x281a4e5c5a306ae 0x307c4394a19897e))) (q (q (w 0xdfc02e839e9457 0xbc25d83af0246 0x280407083d1124a 0xb7419a865d1182) (w 0x300c11e88dd0bee 0x18445b585811726 0x824665437f8506 0x170c4b949258666)) (q (w 0x1772524c2cf05be 0x12ac3ab4b439902 0xd942244b53893a 0x2e0e2d9854896df) (w 0x149a5d0c0231205 0x23e25eac5ed0bf2 0x1134439827b07be 0x318c45748f98836)))))) (q (q (q (q (q (w 0x120c46948af98d2 0x27cc2ce4bf98922 0x318e0518c6693e7 0xe52637c0a31125) (w 0x18ba640c04706ca 0x17722bdc57b0c1a 0x4bc0d54cb78b4a 0x187c2a04cbd825a)) (q (w 0xdac1b38c5299a7 0x33b60b88c3e98a7 0x51a5c1c3651705 0x2c9421c45958b2a) (w 0x91c5bc4cef8876 0x33d62d481d296f3 0x33e2664c2f31991 0x33de3098ac10bfe))) (q (q (w 0xb5c17586f716f9 0x32c37b8a3285af 0x33ee2bb85a105ae 0x2c9626a84db1649) (w 0x256a67ec2471389 0x2c9447e495b85e2 0x1d9a592c80501aa 0x192c6378b25176e)) (q (w 0x77c0e04b258146 0x340e053876a98df 0x33e2163c4b7058d 0x161445a4d05825a) (w 0x11144398c1f1a13 0x343662d867a9a17 0x18fc30f8873097e 0x1f9c264844a9a1f)))) (q (q (q (w 0x106c68582851a1e 0x118c684883e9a23 0x34260128d11112a 0x3444689c4630fb1) (w 0x34260128d09050a 0x2f9a09dc13b0a55 0x165c3dd452b85c6 0x4f428b4be78cc2)) (q (w 0xb8c4524d118a06 0x19e41fa8a369a2b 0x182c0dc4d178c7e 0x346650080028373) (w 0xb7413a84fd1471 0x28e608a8bd084eb 0x31268dc4630f4d 0x91c13d8981030e))) (q (q (w 0xaa41304d1d8146 0x148c1708baa9a3f 0x34625d5ca01129e 0x26d268cc28105ba) (w 0x31fc4254d21811a 0x15e45c04d239a1e 0x12fc51b85408af3 0x225444682f110e6)) (q (w 0xa0413a4a37977a 0x9d63cc883f0f9e 0x872295c60b0a55 0x1f04295875112c2) (w 0x246c56d452b8c7e 0x9d4295828105ba 0x15e43e742758c16 0x34942bc852a9a4b))))) (q (q (q (q (w 0x2ef444a8d0904ea 0x2ef444a8cd3146e 0x98447d878c84eb 0x9d613a8c028a57) (w 0x9d45df8d0f10bd 0x1f1c1408ada8af3 0x1e2c5df885f0af2 0x1aaa2bcc2750fbe)) (q (w 0x118c41b478d848e 0x217a2bcc2750af2 0x9d42bc861f112a 0x15e62de854884eb) (w 0xf447dc3630729 0xc3a601c005146f 0x34740ed4cd38b52 0x18bc1428b811a36))) (q (q (w 0x9d42a8860b177a 0x25540c489809a13 0x2ef46848d129a1f 0x168411e8b429a13) (w 0x344e5df8c4c9687 0x188468984631069 0x1ed268dcd091a27 0x347630f8285112a)) (q (w 0x342c30f8bbf0f69 0x342468d85551a3a 0x13742a04d0b84ea 0x13f41bf4d1b90e6) (w 0xdfe16e88dd118e 0x342430f8d0b1a35 0x1f0c44c8baa89fb 0x1544305864b1a1e)))) (q (q (q (w 0xa1414085f90bee 0x19a42978b449757 0x91c439888d04f6 0xa145d587b50f36) (w 0x344c30f841b0502 0x13d608584f48a5f 0x17dc3e181db17de 0x343c0c185f71a32)) (q (w 0x2d1607a80c28cd3 0x223415482f1065e 0x14bc051824704ba 0x2eae13a8d0909fa) (w 0x17dc3d48c2b0f35 0x2d0c1bf87c297df 0x1544222842f17de 0x19a45d585f904ea))) (q (q (w 0x342413a84fd0a5e 0xdfe0f5815c84eb 0x118c27ecbbf0fb1 0x342413a861f0fce) (w 0x14be3c687c684eb 0x19a65ed8cd31175 0x24645a1c5bd0bb5 0x190432187f300e6)) (q (w 0x316c5ed40738f22 0x2fbe10185489757 0x16ec5ed8cd30ba9 0x56c2934c2b958e) (w 0x28cc37c4cd386ba 0x1484320891906ae 0x15644194a338a46 0x10442d08d098f4e)))))))) (q (q (q (q (q (q (q (w 0x342e2a885db0baa 0x1e1c4cbc613132d 0x4b4099876d0ab2 0x17fc5194d0f8aa2) (w 0x16843098a010196 0x27744a288349467 0xb4417189190ec2 0x1eac42085a11466)) (q (w 0x212a4a2c7890aa2 0x28cc6158c15982a 0x34662a88d0f1a27 0x15642ea85a11095) (w 0x30ac50e87b50b7e 0xb442a88d0f1232 0x2f662e48bd89a37 0x151a68ccd1b1a31))) (q (q (w 0x246446d45c98b92 0x168450082d1143a 0x18fc3c485511082 0x1f0c2ac879a91b7) (w 0x347626484f69a37 0x1eaa689c5511a25 0x346446dc85511b6 0x1db451987a89a33)) (q (w 0x11ec2ff893c9a4b 0x184c2d088cd1402 0x349e10e8766927b 0x34a612b81830519) (w 0x2c92695c5691855 0x2c9642b88730996 0x24142324d2d84ea 0x1ce2b48bf100e6)))) (q (q (q (w 0x34be222842f00da 0x111421780731a4d 0x1f2c42882751a5e 0x2f62039c2751a5a) (w 0x2f6650e82e1061e 0x349e13a8bff0f95 0x28ca600cc0100d9 0x30041cc4a338aea)) (q (w 0x106c4398439097e 0x225443288ad08f6 0xd321ccc2751a4e 0x2c943e58c0184fe) (w 0xe643d8889510ca 0x104a039c07304ea 0x28cc41943998822 0x2c960c18d0e8827))) (q (q (w 0x60c44a8d1311b5 0x349e0338b250aae 0x342e48c85bf1a15 0x2c940c1841b128a) (w 0x25160338557177e 0x2efc4a28d0b0f89 0x19c59285570306 0xb4416e8a1d1a32)) (q (w 0x60c2ab8b251a4e 0x2c0441a494580ce 0x74c4b582111996 0x9bc0a5860704a2) (w 0x185c04688c104d6 0x25ae13f823d065a 0x3494689855311b5 0x1f3a46dc5510eda))))) (q (q (q (q (w 0x212a592c7c51856 0x3d45454d0b9466 0x2cb60518b2c9a27 0x106c58a852f0d35) (w 0x346613f891a8a5f 0x25142658b2d0a5d 0x14be0398873097e 0x11ec0e9864311bd)) (q (w 0x2c0421c89070b7e 0x2e3c41f896b0822 0x106c11e834d10aa 0x236c033855104fe) (w 0x349246dc0670aa6 0xd3468549078aa2 0x19c46d890704fe 0xd3468c876c869b))) (q (q (w 0x21cc44a852f0c2e 0x1f0a1a6c073128a 0x1544592452f90f2 0x236e03388790aa6) (w 0x1d444d488cb0f81 0x14bc43c879b0f9e 0x258450e88db0836 0x251415482dd05c6)) (q (w 0x1ce039834d112a 0xb7403988790edd 0x206a039c34d0552 0x32c48c434d88f6) (w 0x19042de80e68a5f 0x7946058a010baa 0x148c5c5852103d6 0x1f7430985a10a0e)))) (q (q (q (w 0x60c2ac85570fb6 0xdcc2bc48db8aa2 0x1f9c5d587b68af3 0xb1a483c073112a) (w 0x1d4a4a2c77305ae 0x280423d89451286 0x154c3ed8c1d0b42 0x192c20d89070fba)) (q (w 0x236c3ce87b70aa2 0x19c44a87e70c7e 0x236e03982750fc6 0x18940e9897f0b91) (w 0x241e1ab89328b93 0x6840bb819d131d 0x100c2de85790bb6 0x1d4c60288ef01ce))) (q (q (w 0x100c5a1419d813a 0x102c2d385dc8343 0x190c37b81a101ce 0x224a499c7730c82) (w 0x185c0ce865f08f6 0x1e742a987dd1266 0x19c46d85510ab2 0x67603982750fc6)) (q (w 0x16fc1148b0109f9 0x236c3b9819d124e 0x154c3ee85590f3a 0x1cc13a87e300ce) (w 0x13f663a8a06833b 0x1f74499819d0fce 0x15442ac85530f3a 0x9d403987e300ce)))))) (q (q (q (q (q (w 0x16fc20185d2833b 0x32c32081d301ce 0x224e2d087731402 0x174c2ea838117dd) (w 0xd5c44989270b7e 0x1f742838bd70a42 0x185c2a887730aae 0xe2c39848938b42)) (q (w 0x8a42ea85dd1572 0x17fc500892705aa 0x1e740a88cd70a46 0x6743ed85a11126) (w 0x1f8c03385510ee6 0x236c30b827500e6 0x676143888080e7 0x67413ac7a10f95))) (q (q (w 0x1e3a0cec073062e 0x67216ac5bb0b7a 0x319c039419d8ad2 0x1cc611785da8717) (w 0x151c1bd82091271 0x22062dd8bdb0882 0x17cc2f780cf08f1 0x17ce2de8b2888f3)) (q (w 0x1752449c60b19e5 0x220444948db8406 0x15a40ce85ed0be2 0x15fc14388b4833b) (w 0x224e17e8c789103 0x18ba499c5551a21 0x1554569462f850e 0x25162e285d29287)))) (q (q (q (w 0x348a46dc20d11b5 0x1a143e7496b912a 0x25ac3e2816b1102 0x9d40ce8073062e) (w 0x7ac291419d80e6 0x17dc2fc8a011716 0x9d62b985a10c26 0x18ba440c1090eb9)) (q (w 0x184c13a8073062e 0x148a0cec19d0ae6 0x1ca317cb8b03ca 0x263e3e5896b8f42) (w 0x1294331419d833a 0x58c5c14ab98c82 0x6744b5879a95a7 0x25ae2af8b04833b))) (q (q (w 0x196a2d7c6430b5d 0x2e2a2d6c5ad096e 0x96a582c65b0bfe 0x16bc3304b258276) (w 0xbb22d7c2eb0cbe 0x12bc2d742ed853e 0x2ca609b825a8b5f 0x272a576c62915d9)) (q (w 0x15a42bc49cb8aea 0x24de2aa89368af3 0xa5a28fc61b0a3d 0xa0446e429784fe) (w 0x2cb63098cf891bb 0x334a5a1c1331a09 0x15a42f94b838c36 0x16b630985ac8be7))))) (q (q (q (q (w 0x2bda51ac33d1469 0x10846184af783ba 0x2fbe2ab8c6c971f 0x2e421d5c33b0755) (w 0x9fc1184b9184fe 0x302e48d8d008463 0x289a2d7c6130b5d 0xcec63b4a278672)) (q (w 0x30c613f8cd8983b 0x304a629c33b18a5 0x2be44a34c1382de 0x23e658a88f8928f) (w 0x31b630b82e911ad 0x2d0a018c51f0061 0xb8c524451f8c26 0x2d0e3108b969493))) (q (q (w 0x2d625cbcc0308e9 0x2e5c0d04b598b42 0x313c20183730af2 0x118c2b68c0510b2) (w 0xd5c37c4b979686 0x174c10381d29807 0x17fc2018bd70bba 0x19843218cf498ef)) (q (w 0x33661758cd38cbe 0x33e620185c50bb5 0x2cb2680c3750729 0x17fc3314d0582a2) (w 0xd2466186629a17 0x15d44584cc388f6 0x34460b589ba9163 0x174a68cc0331839)))) (q (q (q (w 0x25640d04485890a 0x2c4acc5690af2 0x2efc3c74d23800a 0x256401e83949a4b) (w 0x348c1b183730af2 0x11c0634d278806 0x26e4697c3951a5b 0x2154121844d06ca)) (q (w 0x100c6938bbf10be 0x21646028d2507ae 0x15fc28d841b085e 0x1daa121c073022e) (w 0x74a4dcc09d177e 0x17fc2e98bd70b8a 0x16840658c769a4f 0x30141218d251402))) (q (q (w 0x15fc4dc82e910b2 0x2e5c63e88348487 0x2e5e03982fd085e 0x168450080cb1a4d) (w 0x30146278403172e 0x1e9c41f82e910b2 0x90e2bf824315d2 0x90c3c18bbf0f31)) (q (w 0x31a121c38b033a 0x33ca5cbc04f0226 0x11c1ca42438486 0x349604e874c98ef) (w 0x19f2693cc9d00e5 0x175425d820508de 0x2b042d085750932 0x280449385c3170a))))))) (q (q (q (q (q (q (w 0x31d462544998c7e 0x301442c8c4f0b82 0x349c41d838b15d2 0x1ba121c243033a) (w 0x1984577864303de 0x12bc48282e9180a 0x216604e874e80df 0x1f3a577c4630485)) (q (w 0x2340374c4b9a06 0x1b40ce82430716 0x1f2a037caef0716 0xe2c03680a317fa) (w 0x1be0378aef0486 0x113413e80390755 0x676529841b0142 0x90e1c58bbd1529))) (q (q (w 0x26e45744a9588c6 0xa0c0dc862d05d2 0x161467f838b011a 0x1d82037c06f152a) (w 0x118c0374585813a 0x1c02316c98f00df 0x249c605470180de 0xba43bc8cf2931f)) (q (w 0x1c04037838b00da 0x1eaa037c62d0c2e 0xe2e42087a90aa6 0x106c47e8cc30871) (w 0x18b603780670aa2 0x1c063d385571069 0x1de63da855710a9 0x19c1c5863f09f9)))) (q (q (q (w 0x2b4c33947a980de 0x19ce26489311912 0x19c3d488951829 0x312c47e47a980de) (w 0x17cc483878f1572 0x2e2c0f585210692 0x141c03780670aa2 0x26e630985a112d6)) (q (w 0x24c465f83e1128d 0x18c4039841b0992 0x241c62749478cc6 0x241e28386130be6) (w 0x17dc32085f30f1d 0x198c23d8436952b 0x175a577c5a10c26 0x15140bd84750702))) (q (q (w 0x190c0e985bf1996 0x2f5c1328aef0bee 0x25ac29083490512 0x1544315841b0a0e) (w 0x19c6878073062e 0x1ea42d0861300de 0x249c2e185d284cb 0x18fc24c8a010822)) (q (w 0x121449e44758b42 0x2efc38084110732 0x99414484750ef2 0x106c21787a90b42) (w 0x1cc18b85510c56 0x99603780671a1e 0xa2625f8b6f0881 0x26e2242c2fd0ce5))))) (q (q (q (q (w 0x19c2a8862f11ca 0x141c2d0861300de 0x17dc57744998f52 0x106c5c5849903d6) (w 0x141c290834912d6 0x15443d485a10c26 0x332a24cc06f00ce 0x11ec46d8ac10bee)) (q (w 0xd2449e8437124e 0x168430985070a42 0x343c2a8841b0932 0x12663d4806f00ce) (w 0x10dc1a48bcb11a9 0x12643bc8abf08f6 0x1ea403780670836 0x17dc32089068933))) (q (q (w 0x7540f58aef128e 0x10dc23d896b0a5a 0x184c28385210692 0x19c2a887a90b42) (w 0x19ce03784990836 0x106c03385510909 0x241a242c06f00e6 0x1d741748ab91182)) (q (w 0x99424282fd01b2 0xd2447e808d086e 0x19cc5c584990a42 0x1ea42d086130a0e) (w 0x1bc033855100e6 0x2efc38040d98836 0x1bc24c806701b2 0xe6410a8b7081b3)))) (q (q (q (w 0x36424c893d0552 0x1cc2a8841b0f52 0x67206cc06f00ce 0x341c41f419d89b2) (w 0x1bdc1f585c884cb 0x16ec1448a0687d7 0x154420d82650c7e 0x281a144c06f00ce)) (q (w 0xa242ff82651796 0x28c3e742658836 0x2d4a144c07318ce 0x4bc2f88bb5126a) (w 0x2e9c220812502c6 0xbc425f844906ca 0x16ec50386250d12 0x994144863f17b6))) (q (q (w 0x1bc03385510836 0x154c42a428981b2 0x154c3e244499096 0x22fc41a44858f86) (w 0xa243d084848933 0x2254037807300ce 0x11ec55f8d068513 0x24aa2e4c41b086e)) (q (w 0x258406146738552 0x8544b185dc8f53 0x4d466b48bf864a 0x10ec154834904c2) (w 0x184c06c841b0c5a 0x33f43b5462d8b42 0x147c1cc82290b5e 0x364144824300e6)))))) (q (q (q (q (q (w 0x258453e8abe91cb 0x106c4728abf095e 0x2d92472c2430512 0xaa417e824719c2) (w 0x146c3168097127a 0x1544039841b11ca 0x3640c1806f00ce 0x1ea2316c2890a16)) (q (w 0x1cbc2d78751021a 0x18b41cc823f0452 0x1cc144851f0486 0x321c1d5410d81b2) (w 0x185c4c74243898e 0x99464e84988513 0x996037807300ce 0x1d7a0cec19d10e5))) (q (q (w 0x225413245af8aa6 0x23f42e48ae884cb 0x335c1a48aef05d2 0x106c0a88b2d0bfe) (w 0x99606c8265021a 0x185c4938a6103a5 0x1e1c2a987888b93 0x1e642dd8a0e8c5b)) (q (w 0x31923c3c12f0266 0x15440e585bf1356 0x17243c5869a91cb 0x3640c1806711ca) (w 0x10e423d82e70a36 0x1e2e086806f0836 0xba42ff88ef1529 0x1102472c539120a)))) (q (q (q (w 0x5400583470686 0x143427084e50ff6 0x239431f85bb140e 0x672286c5510f0e) (w 0x1434296807305fa 0x1e2c037806701b2 0x32e20cec10d04ca 0x2414345850d8b5e)) (q (w 0x43432584490c7e 0x674039826509da 0x30ca2d7c06f00ce 0x16bc17e869b0b12) (w 0x1cc28d80d90306 0x11245a0850c8b5f 0x2745e184ed0c96 0x1cc033819d0b5e))) (q (q (w 0x1ce132810d00de 0x4400a800b068d 0x17fc5008149033b 0x33dc596849d0956) (w 0x99403981510a3e 0x197a039c0d9021a 0x1d1206cc5ff0be2 0x4f4295410d809e)) (q (w 0x99623188128293 0x190432d450d903a 0x128425887048a57 0x1436230850c8b5f) (w 0x22923c5c4b51669 0x117441d48e597b2 0x18fc4008890920b 0x2d407448018c2a))))) (q (q (q (q (w 0x12ac5cf406180c2 0x158c4874891893a 0x7bc0b049078a0e 0x1fca49ec1ab18be) (w 0x74a4a3c4a10962 0x12c431e498f840a 0x11ec57249ab8942 0x141c0a989be9373)) (q (w 0x129c2578758937f 0x7ae0f581d2941f 0xab615682bb0d79 0xac615882c10d79) (w 0x30cc2d98c831919 0x15c40d742bb992a 0x9ec0628163008e 0x1cb412388c9026a))) (q (q (w 0x1ad2160c62b0516 0x2ec435884230d56 0x321c0ef829302e6 0x31440181fd0036) (w 0x91c464888d04f6 0x2b4c45b41738a36 0x1cb63d78b9d0d63 0x1f0445bc10b0185)) (q (w 0x2c2c4728751094e 0x1dbc46888770f9e 0x60c16081730f7a 0x5ca160c52d00e6) (w 0x1e4e12388c90f26 0x21dc3e78bd913bd 0x13c3978c670f6e 0x3d43c9879b0ede)))) (q (q (q (w 0xb0414680c50186 0x1cb2160c52d0c56 0x117440e472d8992 0x26d441d479380e6) (w 0x19a23c9c2c10f26 0x26d4286466997b2 0xb063c980730582 0x143613d8039089d)) (q (w 0xedc00880150681 0x29ca1afc36106be 0x15a415d436194fe 0xcec19e89308f27) (w 0x169c270863c867b 0x18945ca8a070d12 0x18f63b5875d0c7e 0x20fc58587a10fb1))) (q (q (w 0xb0404d863d08ba 0x12fc5d9463d90ee 0x2f6c50389df85e2 0x18f44108a618c7e) (w 0x113231ec87700e6 0x2ec2121c44b0486 0xf645754a7d83fa 0x13e41de8037152b)) (q (w 0x19945c78ae5018e 0x217c4068c1f0202 0x21dc3258bab088a 0xb0631e82c1013e) (w 0x18f61d283a909d5 0x1ef255cc4b10ead 0xb040398ad388ba 0x197c37687b695df))))))))) (q (q (q (q (q (q (q (q (w 0x1cc468876f11ca 0x2bbc3e081010c7e 0xb043e78bdb05e2 0x2bbc3e089b910ee) (w 0x128455c48e58582 0x2bbe210844a9573 0x24d259ac4230895 0x213a5a0c30b02ca)) (q (w 0x20cc2cb813d139e 0x28c24e7cac10cb6 0x18540a487d3011a 0x254052868e9463) (w 0x184c4b540958562 0xac6123884e814b 0x2aea5a9c15f04e5 0x30a125c2610496))) (q (q (w 0x1d7c2cb8bf504b2 0x18fc1548a011176 0x26ac2e085d496cb 0x26ae55f85a10aee) (w 0xc145b7c1411545 0x140c5d9825b1942 0x2444d5875f0aa6 0x4045b280c3013e)) (q (w 0x185458d87630996 0x8f4585851b048e 0x2d965db87609357 0x2d9458d89ab0e9d) (w 0x5ac13d49ab9616 0x26ac5ff8b6496e3 0x154c42149ab9616 0x19645b984ea96cb)))) (q (q (q (w 0x1e1a5b9c67d0942 0x199c3348b8b8ad2 0x26ae30a89ab172b 0xed620c85e50769) (w 0x213c25a89eb0fb5 0x222c3a98419011a 0x4043ff844b0186 0x2eae15484cb0f3a)) (q (w 0x176c073838915e5 0x336411485c319f2 0x30c3a9808d096a 0x2eac2c181010ffe) (w 0x2eae53a87730c2a 0x197c25a8bb70ea5 0x2eae31f86151756 0x160c22183890bb5))) (q (q (w 0x30c3cd808d17af 0x170c2fd8b73108a 0x74c26580fb0346 0x1d443e2830f1232) (w 0xb7417082d10ede 0x18545ca8b0b09da 0x1c40bf4bd9888a 0xfdc2c183930426)) (q (w 0x48c275841519f2 0x8b42e183310cfa 0x8f42c18a9c82ff 0x4d4139879b018e) (w 0x2d4a109c84517ea 0xfde45d85a91802 0xfdc44c81010425 0x344003800d0302))))) (q (q (q (q (w 0x17f40bf81d3054e 0x2e54325830f01e2 0x165c31f8a01088a 0x3627688bb0b52) (w 0x4c400483f70edd 0x74c06882a68427 0x1f141fb817f000e 0x3c42fe8b95001a)) (q (w 0x18fc5008213061e 0x111427688bb0b52 0x2294250843f0996 0x185453a8b0b17b2) (w 0x8f413f832c800f 0x17242fb86cc801b 0xb7446f82e701b2 0x3c61788bb281a3))) (q (q (w 0xb7442287b5001a 0x12c42bc878e82ff 0x58c1b280d10942 0x1f3c3cc8b9d089e) (w 0x3463e7817f10aa 0x176c1c48a9b0885 0x26f45b985fb0b06 0x8a42e18615088a)) (q (w 0x1dcc49388450f3a 0x3ec26584ed01e2 0x5fe3db80310ea6 0x2f6a109c5750ba5) (w 0x5fc153c7dd01e2 0x4d4534417f8996 0x26f21fbc5fd17ea 0x22ec2cb83f701e2)))) (q (q (q (w 0x18fc50087db0c2a 0x22ac25080e70b82 0x5fc1538a750f6e 0xc43a980fb0996) (w 0x29ec294417f8f6e 0xfde0298070854f 0x1b360e181c50629 0x2266170830f0345)) (q (w 0x4cc1db84270c11 0x22e41874a698262 0x15ea45cc61f1132 0x70c4ca457b850a) (w 0x185425a8b36932b 0x3124320835e94f7 0x18044e74a9d9582 0x1eea4e7c6151462))) (q (q (w 0x18042cb84430692 0x273c154865f0cc2 0x52630a8149011a 0xb842d085751609) (w 0x171420185d8939f 0x273c25084b1189e 0x18541688a1d1232 0x1e0c20985a10f06)) (q (w 0x23440d49cf8a16 0x176240dc6150886 0x28c62028bcd07ea 0x1d0e29487430885) (w 0xb4450e891919c5 0x2c162708a0685a3 0x170433e84bf1089 0x2e542508835189e)))))) (q (q (q (q (q (w 0x1e0c30a88ad0d26 0x1cea59bca750f4e 0xe24027838d0e62 0x30c0468443018e) (w 0xc43ae86150212 0x277c4de43898b86 0x170c1c485fb110a 0x20d21c4c783124e)) (q (w 0x100c2e985691a22 0xe242508659189e 0x29d43c189270b86 0x26f44ef89208713) (w 0x313c2e0828f0006 0x1f641c488ab0942 0xe3d38a75166e 0x142c3c182dd0825))) (q (q (w 0x104e07a8a9a8713 0x32a2398ca1d19a5 0xe3c1c6820d06b6 0xd6e0e1844317ae) (w 0x180453d8bb70eb9 0x1e0c398823d06b6 0x200a1adc7c10c2a 0x20fa1c6c8a50552)) (q (w 0x2341c6838f90ee 0xd6e30a87c106b6 0x313c20383f70e4d 0x48c2d380b10172) (w 0x231c33089fb0c82 0xc416e827f11be 0x185439881c306b6 0x30a1adc23d0f06)))) (q (q (q (w 0x1f021c6c88d1a26 0x22121fbc7d90f42 0x2345eb84191796 0x8a42e181090186) (w 0xfdc01885c90eba 0x1f643c186151002 0x4243ff87c087ef 0x75c35e48018fb2)) (q (w 0xc742f3824d11c6 0xab417d87f7171e 0x42441b87f103ea 0xfb4503431d87ae) (w 0x6945fa85db106a 0x165c1398135034e 0xa2421288bb04a2 0x321c539831d124e))) (q (q (w 0x1fc4061808d018e 0x17043c181090c7e 0x12842588c4e834f 0x74a18eca9d0513) (w 0x190c65386f716fa 0x231e2bb85a10bfe 0x26b2471cac1153a 0x17fc5ab49df82d6)) (q (w 0x2b041f488cd0d8e 0xd121f4c5730b42 0x139416446c7876e 0xb9e17385c88593) (w 0x1df42de85bf1122 0x27ee2d38b9e8b93 0x213a54ec9ab0f4d 0x165c45d82a90496))))) (q (q (q (q (w 0x5b449b85170786 0x2cde0398503027a 0x2f72001c0030f81 0x12d43b54b5385e2) (w 0xc242258095076a 0x2c5430a8877111a 0x34204ac08d0d42 0x3463f38445183e)) (q (w 0x31521dac10b0ec1 0x123427d42ad855a 0x2d5e10b8322891b 0x1a156c2ad05f2) (w 0x1e743da8b739356 0x11ec5f34b7d90ee 0x1cc1de84f71576 0x12d447283b49797))) (q (q (w 0x25430a863f0cbe 0x4f42ac8b351796 0x29e426582a917f6 0x2561238bff109e) (w 0xed606880070f6d 0x5fa04acb7d012a 0x95c0688257000e 0x25643b809501a3)) (q (w 0x21dc3ed8b731095 0x2cdc41a4095812a 0x18ac30a8d2b0006 0x342441987a70f06) (w 0x25604a87d9071e 0x614509417f993a 0x1e8400141859286 0xe04a817f0c56)))) (q (q (q (w 0x6844e98641189d 0x8542b485bf0cbe 0xc8419188350552 0x1f0417382fd0eca) (w 0x1e9c3c186150292 0x20fc04a88331a12 0x68259bc17f0006 0x20d410a81a18ad2)) (q (w 0x1d9617e87650646 0xa22180c30116ad 0x2543d38b370eca 0xe0bf8003107e) (w 0x5243e080311101 0x52425a88808293 0x1e9c4198d090006 0x1a001c09502fe))) (q (q (w 0x1e3ce87b5153a 0xb8416e83590e85 0x2b0446685ff0c02 0x5262d08615012b) (w 0x13240a4847b1365 0x1e743c5874f000e 0x229a003c0030b42 0x1854039864b012a)) (q (w 0x2e2204ac5a10a16 0x2eaa0bfc09508f6 0x3ec3b547439356 0x5fc04a84b50e86) (w 0x2c9204ac0d1076a 0x91c53c8b35060e 0xaa457c833d01a3 0x2b043188671119a))))))) (q (q (q (q (q (q (w 0x84a0bfc0950992 0xc44d284f907f6 0x16cc0bf81490f6e 0x168456086310cda) (w 0x4ea0a4c0950992 0x34412d8a790d9e 0xaa457c8247166a 0x1caa068c33d0992)) (q (w 0x24007874d021e 0x1764120852f0026 0x2804318866d0b66 0x12d426485a101a2) (w 0x1d5a068c4b51346 0x43e16e876f05a2 0x14bc09682a70edd 0x18c433685b30bb2))) (q (q (w 0x43c50085ff0c06 0x12c425085a10c2a 0x13cc1fd80d11346 0x52423d84b509ee) (w 0xc00380950992 0x18041ac881a800f 0x9a422140959582 0x1f3c1ac86151452)) (q (w 0x2b043008abf0b42 0x18c44a640d1919a 0x2540688ac1021f 0x25423d83ba812b) (w 0x273a003c003000e 0x25600380030712 0x1d72068cc7b1069 0x2afc45d84b510d6)))) (q (q (q (w 0x1f6400185a10c2a 0x74a09dc007012a 0x25343ec4149845e 0x1c09d883f012a) (w 0x5fe0018ac10c62 0x1d743ec80f9178d 0x20fc04a817f096a 0x28020bfc0070276)) (q (w 0x4ec41f817f021e 0xc00380950fb2 0x1e23689f48007 0xd7c00a83471475) (w 0x12c425080110016 0x43e10a8a8a812b 0x316209dc91b0edd 0x13b4001417f82d6))) (q (q (w 0x8be61d849a8427 0x4f4427824b0fa5 0xa9e0268a408497 0x217a168c04d1381) (w 0xd94697433d95f2 0x182413189ea8713 0xed607a833284c7 0x1a42236c4b5157d)) (q (w 0x1f1a24dc09f0122 0x2baa300c7df052e 0xef422783d90902 0x1232240c4f909ee) (w 0x1442408c6907fa 0x23c4b686870d2e 0x2c2c3a840518032 0x2c243a943fd852e))))) (q (q (q (q (w 0x1804028800707fa 0x30c063808d190e 0x146c0c186150c96 0x327410987430202) (w 0xef42108a94800f 0x113c22584f909ee 0x321c00c8c1f067a 0x111432580c3018e)) (q (w 0x1aca003c0070a36 0x40400340518dc6 0x15f41ac8394800f 0xcf62be890e8427) (w 0x242a1fec0230a29 0xaa445f448191b6 0x168455f8a0108f6 0xfb4490448d8c7e))) (q (q (w 0x2542fc8ce90b82 0x341428f8abf1402 0x113a04ac63f02a2 0x1f6a1f6cb9d0a62) (w 0x347a300c7dd0aa6 0x185461c8663011a 0x117400146038bfe 0xe3e600838e8cdb)) (q (w 0x100c2ee86590719 0xe3c3e0809b0b06 0xd6c25a82890eba 0x1c33687d9047a) (w 0x8c21c6c45d06b7 0x200214bc2970826 0x12d4144875d034e 0xc5c30a883f07ee)))) (q (q (q (w 0x2a0d3c0071066 0x69a144c4030816 0xe34336845d1786 0xe3422e8498871b) (w 0x4243ff438d800e 0x147c25388e2871f 0x2d9c3ba831c87ef 0x1f642bb85a1047a)) (q (w 0x11b43ae431d800e 0x104e003831d071e 0x104c236cbc3107d 0x1f02209c31d000e) (w 0x11b40038413012a 0xe341fb8007063a 0xa5c41f40958cda 0x239443b87d90f06))) (q (q (w 0xa5e00380950006 0xa5a18ec59314c5 0xa5c5e18003034e 0x69e530883e8007) (w 0x69c14bc2fd0575 0x1c001855106b6 0x2f92001c45d012a 0x1e30285fb0ae2)) (q (w 0x69e0e781cb05cd 0xfc44182070359 0x9441a0897f03a6 0x22ca01fc5fd04a6) (w 0x25428385630c2a 0x1a3436040038006 0x21dc43240958446 0xd6e1548a868397)))))) (q (q (q (q (q (w 0x1c0a1c6c4870ca5 0xfde008800b002a 0x30a209c5bd1441 0x244c21c446d81d6) (w 0x16f60b28a1a8ae3 0x207a336c5971569 0x1ace41e869788ba 0x1512360c2b704c1)) (q (w 0x2b8a367c5471276 0x1cc3df42e185c2 0x1bc46746e38f7a 0x1cc385406f905a) (w 0x2400787810006 0x156441247438026 0x2e7a3b2c7a5105a 0x24823bac1b700e6))) (q (q (w 0xdf4220478b8c4e 0xb1458b45c78b8e 0x31c00c80c28fa7 0x5c41b589ac9003) (w 0x2c4454886b89037 0x105411c808490d7 0x1bf40228c729107 0x22ce1618b28914f)) (q (w 0x31c01a80370a75 0x22fe10c8ab29177 0x30fa467cac50645 0x2004063824d006a) (w 0x294c467827904fa 0x1c2c02c8016806b 0x16623d8487091e 0x236e04688b71259)))) (q (q (q (w 0x149a471c0670fad 0x19b429249138ac2 0x98412e81350bc6 0xc409466d8572) (w 0xae412d492180e6 0x23de2c088f69277 0x253613f898d1815 0x1efc4bfc0010f49)) (q (w 0x4bc099854a9347 0x26ae3c0862906ee 0x26b627484e70ead 0xc37140298052) (w 0xb6c05d49cf8f7e 0x27d611e8cbc8177 0x65250dcb270d69 0x288609c894303ba))) (q (q (w 0x1c5c13d824d0d69 0x11843854a298b72 0x2962d080a49477 0x29a2520c4e30f15) (w 0xbf45894a618c8a 0x2a1e2b489aa94d3 0x1c7e099812d0e3d 0x10e2545c0971955)) (q (w 0x2a7604b8a95883e 0x2b8e099812d1879 0x4c575c4570e15 0x4ea57cc00f0012) (w 0x2c263b782dd0c2e 0xea61d783a914c1 0x1dba31dc3070c75 0x2340518d251736))))) (q (q (q (q (w 0x14d2530c12d0262 0x1dba1b6c53706da 0x14d60518a610c2e 0x1a3a530c2bd1991) (w 0x110a58bc0930142 0x187423d848f125a 0x191c1f58440964b 0x16ec2b585ff0c8a)) (q (w 0x178422643eb940e 0x2bce30e8af2964f 0x146c529888d0d45 0x255e4ab884e9653) (w 0x29424e6c1191399 0x219a59bc5030aaa 0x11844104b57890e 0x104a5bec86516e7))) (q (q (w 0x100c623441386fa 0x1f237cc6f905aa 0x2ec203ec08507e2 0x112416543f18122) (w 0xc925c4c84b10aa 0x20825cdc1e303ba 0x2b9441f4bab88ae 0x27ac5e5c45d08f6)) (q (w 0xb141304bcd8852 0x2dc06b4bd78136 0x9e4122826f011a 0x208400682f10c3a) (w 0x15444b940d784fe 0x178c5738aca97b3 0xdc34882790746 0x136c26a8099011e)))) (q (q (q (w 0x2ecc10e80c7191a 0xbc410880f717b2 0x212c433880d10be 0xf0c55d40998552) (w 0x21545c48bf509ab 0x23c0238c871746 0x212c09a80c3018e 0xed45be8bab1062)) (q (w 0xb6c3b5809904fe 0x35c3cc898d044e 0x208400181510296 0x4d45be8bab1062) (w 0x2ec401c86648133 0x244446827b03fa 0x203422e88c9107e 0xacc5518183048e))) (q (q (w 0x7f4048809f0586 0x223413d88c91256 0xc433880d10be 0x35e3e78135048e) (w 0x35a113c0eb089d 0x2eac41888210132 0xacc2de409996fa 0x22cc048809f01af)) (q (w 0x91c13d88c91256 0x4d4406885f0f9e 0x1e663da800310ce 0x2b2e1bd80550729) (w 0x2b2c39088db1799 0x20fc4308749082a 0x30540ad835908ba 0x1e643da85510ef2)))))))) (q (q (q (q (q (q (q (w 0x20c40588bcc91b7 0x13438c85b895cf 0x6540cb8c59158a 0x277c0b583671832) (w 0x1c6620a8aca832b 0x2b1622e8861107d 0x2154565c7190e92 0x2b9c3908033032a)) (q (w 0x20340ad857506b2 0x20fa0adc831026a 0x15a45654ae788ba 0x11341ef8c1c9597) (w 0x16642338b898896 0x146428e86f90bca 0x57c565834906aa 0x4d442f80050066))) (q (q (w 0x15a4296884b0f6a 0x119c53c8b888067 0x1be42f385e50b32 0x2adc1aa85190a3a) (w 0x15a429681350692 0x2c45e5844286ab 0x18740aa87210852 0x1174658844e82ab)) (q (w 0x1d2420a839506ca 0x57c0138ac51062 0x15a4019835502aa 0x212c001886710be) (w 0x20c43cc88db02b6 0x5b40ca40338f6a 0x56c425803310aa 0x1e643da8135101a)))) (q (q (q (w 0x208404c883111b6 0x1f9a019cb7d1756 0x20c40198099993a 0xce4108ae71756) (w 0x88a0aac2471275 0x1ad434786c308d6 0xc9419081f90d7a 0x13dc1ed83fe82b7)) (q (w 0x27bc48c415f89f6 0x10e41a4834c82db 0x141c48941958876 0x8f40d542238c1a) (w 0x17a450f434d84fe 0x1a9427d4355938e 0x15dc2ee443b890e 0xebc25e44438b46))) (q (q (w 0xdc4005446b874a 0x116c371437186f2 0x8440e943798f9a 0xde623083788d6b) (w 0x2472361c11b13d9 0x7c435a46e381fe 0x1ad614f85dd0bb6 0x47c397896117a1)) (q (w 0x2fba37cc0f50242 0x24944f84799809e 0xc4453848db823e 0x187c47582a09227) (w 0x23ae16783308543 0x1efa492c24d0b79 0x228422d848715ca 0xb7c2df89729143))))) (q (q (q (q (w 0x45439742df859e 0x1f2c45083789277 0x271e2d98a669143 0x76e3e588a103b5) (w 0x15443b788db0f91 0x1cc3e681db00ce 0x1d444b089e48f93 0x1cc3e6841b0f92)) (q (w 0x28fc6478d188f93 0x21cc1b283df09a6 0x2b1c3e78633174a 0x15443b787c70f92) (w 0x1f1428380730f9a 0x18ac14680671a36 0x18940e347c983b6 0x1cc3e681830f92))) (q (q (w 0x76c03385570f8a 0x2b1c33f8028838f 0x2abc37f40298ede 0x1be43e687c1090e) (w 0xccc15481a301ea 0xa340b588e1065a 0x1efc3e786270ede 0x18ac0c18557038e)) (q (w 0x1cba0d1c1db0f8a 0x68c10a82410f32 0x1f3c01481db0f8a 0xa60e387bf0306) (w 0x14ba0d1c40b15ad 0x104a0e3c22d143a 0x168c06e44138c52 0x19fe08a80c88a5f)))) (q (q (q (w 0x258a19ec1530679 0x1f0408087c108f6 0x169406e46f98822 0x1f2622c87c08f33) (w 0x28ca450c9ad140d 0x1ea43de48db943a 0xbac3a8810908ae 0xddc68d8629024a)) (q (w 0xde43e589cf090a 0x2282092c76f0c96 0x154431f85bb18a2 0x192c1bc87cb139e) (w 0x258e1fd8a809143 0x22843e781171501 0x192c1bc87cb090a 0x25d608b897493db))) (q (q (w 0x3642a581631219 0x27b44ba847b09de 0x4941bb86290aa2 0x121445087cf139e) (w 0x1f2432583790f96 0x192c1bc87cb139e 0x4962d98a6e81b3 0x8f422c87c10bb6)) (q (w 0x154468d80d90f6e 0x121445087cf139e 0x36632583790f96 0x36420a893b12c5) (w 0x1f3c4e784590f82 0xde43e584851142 0x2b0c3ab40d98c96 0x177467c86f9090b)))))) (q (q (q (q (q (w 0x1dbc0e388db0346 0x13be06c85a10aa2 0x177437c84030909 0x3642d085510346) (w 0x6f626881bc890b 0x18bc2ab85070f89 0xc8a2a5c5510f36 0x1f244e7462f8232)) (q (w 0x228632583790f96 0x243617e848d0f9d 0x1cbc45081190c5e 0x121410a854b047e) (w 0x184c2d084ef0f6e 0xde43e5855101b2 0x115c4e740d98c96 0x121632583790f96))) (q (q (w 0x45c277c90d169d 0x15d410a89cf0f92 0x1f2c3b781c70f6e 0x13ba2a5c64b06f2) (w 0x152c1cc87c10aea 0xe6408287c089df 0xf740de462f8a96 0xef427c8a971886)) (q (w 0x13bc3e387b915fe 0x15d424687cf14ae 0x152c1cc87c10c5e 0x1f3c26884850f7a) (w 0xe643e0862f091a 0x14aa242c5750a96 0x177467c87570df2 0x12143db88db0346)))) (q (q (q (w 0x1dbc2d085750a96 0x13445f644858c26 0x1d444b089a889df 0x152e26888888a57) (w 0x160c5b3462f8f9e 0x160c5ad46f98f36 0xe451a472f882a 0x2ab4528889f1426)) (q (w 0x1ef461a829b0a56 0x3643e3847b1572 0x273c3c585b31142 0x140c32583790f96) (w 0x1f0c31f8a070f8a 0x1ea446840d9890a 0x1d4407d80d9176a 0x296410888a10ede))) (q (q (w 0x1f3c31f89cf0f16 0x36632583790f96 0x3364330847919e9 0xbac4778757094a) (w 0x1e2c10880d90ede 0xde43e589cf14b2 0x1be206cc7cf0c96 0x2fc3a840298052)) (q (w 0x81c27b89b108f6 0x102c3b785dd18a2 0x273c22b87bd0b4e 0x192c1bc87cb1142) (w 0x11ec59789cc817f 0x13dc52d84f91566 0x15a43cd87c5166e 0x1edc08280bf0b06))))) (q (q (q (q (w 0x169c22b87bd0052 0x12fc4d683b90816 0x1f1c3dc87cf01b2 0x192c1bc87cb139e) (w 0xa645084850f86 0xa6014854b1141 0x1e2a05fc24118ad 0x273c014862f0b82)) (q (w 0x228432583790f96 0x2284274862e81b3 0x1f2c4e7802901b2 0x1e2a014c64b06f2) (w 0x104a06cc5c109d2 0x45c19242078abe 0xde631380f28537 0x84a209c117101d))) (q (q (w 0x325a109c05706ea 0x77c28e43758482 0x14762688ac8890b 0xd420981d90645) (w 0x322209c11705fa 0x4043e0452b811a 0x1be60ec80348c5f 0x1d4631f880b0cf5)) (q (w 0x79c4c7478b8c2a 0x17b40c541e7853e 0x6c464418b8be2 0x1d6a3cdc9c1013e) (w 0x1ede3df87a98136 0x1fa23e4c01d06a1 0x2442405c8090006 0xafc3ac442d885a)))) (q (q (q (w 0x4b4052480f8faa 0x186c57d40a58f2a 0x234621589409143 0x236e3d180730f49) (w 0x1482486c1030e75 0x20b21afc61906be 0xf52488c81d00e6 0xd643cc402b8056)) (q (w 0xefc46943d58c32 0xc94190865703f2 0x2d2a3cccb111522 0x28da028c36f00a2) (w 0x28cc691857906e6 0x20821b7c9590ad2 0x2a0c0018b9510ee 0x24ee039864b11ca))) (q (q (w 0x224427089fb0cb5 0x18fc31282c90cee 0x24ec3ea8bc31042 0x192c47285c91506) (w 0x25b22e4c00300e6 0x2506153893b94fe 0x31f43b78b3d0ed9 0x1e24097812d111a)) (q (w 0xc3c17886671716 0x16842ba8ca48edf 0x2ca2099c133025a 0x30c13e88010072) (w 0x14c413e4959991a 0x18643994963991a 0xc7c0ee86508e67 0x82c49c498f857a))))))) (q (q (q (q (w 0x1062a483f90082 0x2242037c60b00dd 0x15944df420b894e 0x129e30e88d887f3) (w 0x68a2b2c28511ed 0x15a438c41a38aea 0x224628f8cfa8e33 0xfa228fc51f118d)) (q (w 0x79c35a43e98c1a 0x14601c80508d6b 0x11d21d8c5890761 0x155451044758aea) (w 0x23663098b58918f 0x233a47bc10115f9 0x6ec45f48cf85f2 0x22fe2658bb28377))) (q (q (w 0xfa131c61b04c5 0x6ec621403f8262 0x21ae546886a8377 0x1e6245dc5531175) (w 0x154c4244799951a 0x104456e49a990a6 0x1d542218756935b 0x1d5e2a88411047a)) (q (w 0x1f324d8c51b0d35 0x6240b949bf8146 0x28c123827b1192 0xd6c13949c180ce) (w 0xd6e03988fd011a 0x1dc43f2829710cd 0xd941b486fd086e 0x154420d8073174a)))) (w 0xb9214bc51b00ce 0xda63b488671196 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(1,139102516093015),(3,127007754363015),(5,119860593524869),(6,869299194305093801),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,6235476935654773530676),(20,16980017204),(21,584374197137547174708000391333),(23,125359158239381),(24,139102516584605),(25,139649050722388),(26,3911007016940120408096),(31,38552297673989447882213834889935224964),(32,589329584920774334878307631272),(33,95668787273879),(40,3763487110844574400551),(44,4361203391989789400602839052197981),(48,66498779238544706290983045),(51,66527433515093),(52,136353871233108),(53,108312969494662),(54,1116978477548609557),(55,139104664338552),(56,4422080338314117699579800034803847),(57,16979255381),(62,7637744768020833730696),(65,62871263855893024783581320),(69,98531217871284160153518086),(74,32038674262801896899411984),(76,1144019866924884055),(82,127008962273404),(85,572024229395554336),(93,64080189734067643522105476),(95,869299194304897169),(101,139103590383803),(104,8486511185232728072233),(105,69825498636353),(107,20771337532983820851159295846537904132),(108,140204712845519),(109,51131384569876),(110,1099008066954502340),(111,1148555359436914878),(115,981897982156210240),(118,68725651152941),(119,869299194304995488),(120,12818563159),(121,9408947485158948569250),(134,1116971880478482441),(135,869298092913451057),(146,16040058977),(147,15089819494550180372486),(148,3837386693622905561120),(149,468429889805295621),(153,16980418723),(157,1098981675520778292),(159,3837377684775725506565),(162,14905203422929881440260),(163,10773348923201055662084),(164,837766849014022289),(170,68723839246372),(173,17613609744134317460637572168098660356),(174,810742502202318980),(175,12396648917279309037584),(176,1026919682631049348),(179,5704589317),(182,4949472502286529317787904903544994),(185,459414994304696340),(190,50583642480708),(191,60480119693353),(192,126455515504774),(194,36574064813484140019458089),(197,140204176105638),(201,9408947493957323702462),(202,9335083872346448502804),(206,124809201172684),(208,15503843504),(209,15369609392),(211,139102986395829),(212,2150098844208105591415719610859524),(219,981902380337037398),(220,139104933036216),(221,2150158271677774314969489882955825),(222,69826371133505),(223,572024229395554366),(224,307041168638452088749129302044),(227,1139536612759576738),(229,139654620708951),(230,57181517570055),(232,4362584112),(233,102266259734690),(237,12080578612),(243,105016045478050),(244,1067459227310989472),(245,851282595832701090),(259,127008962699471),(261,1139534415615606868),(265,8449568166842706763911),(270,237588),(273,1121523316177797284),(274,9408947493955041632418),(275,47833453944865),(277,869296994543485073),(279,2515281262251981731506388558430236),(280,9408708771837098868896),(282,572025876515348512),(289,30831187460381592374026244),(292,68723436593188),(293,257522056647699677509469937670),(305,5071211536631588105249930264092837),(306,136903425523796),(309,846777897163456660),(314,9335174033409303806120),(324,14631444613),(331,65801471595006350141241544635782299655),(333,53330676514864),(334,441397847687389234),(336,77078208550965587410927713),(338,74357940935341591244529842),(339,22542136090629),(342,14905446628854698606621),(344,55529364168745),(349,1044962115666501694),(352,1139537711398051893),(355,9335047910077265846336),(356,1148557008704381135),(357,468430992873914404),(358,1031430430090764457),(359,869298643609600157),(360,29139809861637),(362,1076487319165960318),(363,626468995061981281459553714333),(367,5111741694122328030623350656352413),(368,139102986444973),(370,851279847053607069),(371,1139531664151920802),(373,1139514621251829917),(374,7084410015749225414812),(375,1135011022027219100),(378,1783483730917580844),(379,14905541226988472623148),(384,571992889958408224),(391,1148524020670759074),(396,563017030409134125),(398,20605184127606240271214904322329788444),(411,80273342496835),(414,1031448573777354885),(415,224307217989731),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,8560158544446459527332),(423,9408956501705730130040),(424,1459212463857246212),(425,1459221259950268420),(426,68725181423645),(429,604169449632382675530128465988),(431,71335183677961896652873934),(432,14942159959822279352341),(433,1026937276964839556),(436,41875327096154232330877473341268000796),(438,98531513050719486512644174),(439,344404141204458257515266844654545346560162),(440,981902929958592674),(442,1071986468787331217),(444,9408839394919600980130),(447,851279296895164548),(452,1044949475913162784),(453,1035953269896061033),(454,563017030140862524),(455,4362510365),(460,139103590686896),(463,1044943978355630216),(465,15053020595190753755202),(467,923326993851793540),(468,9408947497255321641123),(469,3763487110841554223108),(470,932334193106534532),(472,4095636594410358423596),(473,986377388634980484),(474,869299194036617249),(475,119860593524899),(477,53332488675393),(478,53332622811168),(490,127008962683053),(499,38387453479846891496267846),(500,1139547610292125864),(501,1148544913472037026),(502,57731273441367),(503,9372008966515296960686),(504,2068969203677620443952951140073476),(507,119860593524843),(508,1040457422299537541),(510,3984965149814423855109),(512,1135026966690889852),(516,1035947774888738918),(521,572015433302425665),(530,9335178503470605254818),(534,74357940935341589365407891),(541,563003285440143392),(544,9408911461862038323398),(545,1031438677635891369),(548,9371981942711529709673),(552,9298230997419579539660),(565,1135030266232430748),(566,6375858196),(568,1035945570562916393),(570,9408979014205906002082),(572,9039904516195933970589),(574,563003285440184340),(576,71335183515809217437311112),(578,3984965149812410785837),(582,77078356097894921062064160),(585,1040457421158785193),(588,8486529217774857560160),(589,1842008535035191302),(595,959370087072440467),(604,14905446628855839596585),(614,56631627472937),(618,4021768548371941965830),(631,8523620432),(634,6510256157),(638,1148555359435808853),(642,1148557009912430780),(644,15436906723),(646,51682885386247),(647,1837513183423201296),(653,67),(654,8523620444),(655,1139548709803647145),(658,1062977070777794724),(661,9999482888),(663,1099005318041018564),(666,139099160354837),(668,1144000075715485717),(670,140204444541154),(671,1148555905367113890),(672,139654687866976),(673,10773132750418941878293),(676,1071984270166769830),(677,1040481),(678,1148544912331382946),(690,1121502421430075528),(696,414377898989232148),(700,15503843494),(701,1121531562514981033),(706,1035913683047981077),(711,17614360195764928003663795611616059396),(712,2150190453584585937947240675246101),(713,468429893160902701),(714,262473513614020486333089488900),(718,1639370194458083372),(719,468396903785209861),(726,1139548160047816861),(727,9335047913926496157736),(728,1135037413527748780),(731,1648378493358686257),(732,1648386740299874350),(734,262463237744544753136515039236),(739,9408884439714182652111),(740,1139537714418229335),(741,1144045712428351662),(743,8818611126460476784800),(761,135255434215631),(762,6936804533563372576901),(768,8486529200182671515712),(769,626468994877572400713564594212),(775,563000536660975669),(785,136905774579798),(790,1035953269560516713),(791,123157382332449),(796,69826371084375),(797,8523726907),(798,123160269340877),(806,105561505751093),(816,139104060407996),(818,6510272582),(820,9408979022453518377122),(822,70126147029208501911461908),(825,12684009508),(830,140203706269886),(831,53327656263688),(832,463926290513526825),(833,1751936540138848260),(834,1040422),(835,1769950938648330244),(836,1148557009711014095),(837,4362313748),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,9408978994413287415970),(842,19948751844240868136501252),(843,138553565610068),(844,252559716987521837668862337028),(845,3911101603527679868948),(847,468400752277233669),(848,58830852235300),(849,207993875794555023565875363844),(850,68725181653069),(852,68726725238869),(853,7181320242),(855,140203236311206),(856,70126220505419381507416103),(857,138546787385428),(858,1044949475578585250),(859,14352044320389790793794),(860,1783483730447679532),(861,14499618272979467206722),(862,1819512527466643500),(863,1842030525603495980),(864,292763115253374996),(865,869298094524833937),(867,65894242622850078675615876),(868,125351507066948),(869,7859209291242790887558),(870,17047216301),(871,74357719601440902301991080),(872,563003285440045109),(874,563007134804353069),(875,1787975785739788320),(876,2662693),(878,2679109),(879,436900846203625504),(880,3252551),(881,8523358256),(883,1143993478645817377),(884,14942340130748496445506),(885,14610298737421724516418),(886,103908211408928),(887,3252585),(888,3318097),(889,136353737015382),(890,9076870068535266394199),(891,102266461036706),(892,32038969482773467524112416),(893,1148557008704159797),(894,140203236565190),(895,563003286044188704),(896,8486511172590022500448),(897,80273342496875),(898,981897982156013608),(899,1026900988382969956),(901,954843394345042004),(904,864771401797632064),(908,127006747533447),(909,1134987379439861884),(911,139103590449315),(912,1143994578694602878),(913,963850593599782998),(914,1035908187637710950),(915,1008886589873487968),(917,657604719426961424),(918,1044962115666583639),(919,15973294225),(920,9335151500565344010402),(921,75566940564456010818404530),(922,1747442840008957956),(926,8486529173794392449040),(929,139102583545977),(933,68723839295520),(936,77078356160953570572337314),(938,140203303493808),(939,5172581493479289665305176789819444),(946,9150611998933997396054),(951,140200686117036),(952,119688268305299409180672066),(954,9335034403677772824780),(955,53332488618013),(956,9371981909726180876393),(957,1148554809681100897),(959,68725181661213),(962,53332421550148),(963,127558852305022),(965,77078356160941475810156706),(966,7181320245),(967,1144034165945630846),(969,127002116546622),(971,4362469408),(972,2535529008627506978150144409042976),(973,3557031941),(976,532533),(980,963856087936049173),(983,69825498636358),(987,963869286773473301),(989,3984965149812410720297),(996,1459212463857246217),(1001,8389042205),(1008,69827377856572),(1013,563000534513369133),(1015,2150098844208105591415721020260358),(1017,1117012568181407864),(1019,532530),(1020,68725986992195),(1021,1148541615004549255),(1023,3557031965),(1024,262149),(1025,4026966036),(1027,1116972980930379896),(1029,558512880086581315),(1031,7822284264151601283133),(1037,6912925703),(1045,50583374045252),(1052,722988418740655753939327975428),(1056,1035953266741813289),(1058,56631157776425),(1063,454896551270432809),(1068,756690505009790997),(1070,4161232934),(1072,6509895697),(1076,4362567712),(1077,14610384306913283522592),(1078,463924093772251215),(1079,69827377741886),(1080,8523849822),(1081,6308946005),(1082,68726255427661),(1083,1040471),(1084,5704745013),(1085,57181517430822),(1086,5704687648),(1087,8523849825),(1088,1008892084880941089),(1089,779210706197250184),(1090,140203706269907),(1091,1007678),(1092,1040478),(1093,6308945971),(1094,507957),(1095,1148557009912430812),(1096,1139536613699035293),(1097,572013781887393833),(1098,8523538517),(1099,32988906012701),(1100,9408979023550479835298),(1101,9150598491985956544632),(1102,869299194305118383),(1103,495453140528439366),(1104,1044961022799421613),(1105,105561170018368),(1106,1148557009576755388),(1107,140203236565127),(1108,13540387581146570522690),(1109,1148557007965880501),(1110,1148557007965921461),(1111,539061437393782748522743209248337298997254),(1112,1139544861513105604),(1113,562979093835259945),(1114,1148557009912398008),(1115,6509797396),(1116,9408979025199747293346),(1117,4464575992131244785671),(1118,69827176415297),(1119,6510272574),(1120,1112492474403037332),(1121,869296994543542434),(1122,7822288786995836600404),(1123,463926289976598566),(1124,3557064724),(1125,1148543814161785001),(1126,139103590645948),(1127,4362461216),(1128,76473634987712128990503090),(1129,262470492037476332793191841836),(1130,1148557008570138820),(1131,9002857885867424587923),(1132,76473782507623172875428021),(1133,1139528367697362984),(1134,9335174025162362724533),(1135,1139548159443738805),(1136,12818636841),(1137,7896071221203576725568),(1138,139103724535895),(1139,1139548159443640477),(1140,105015239254048),(1141,58337681351883070110957725),(1142,139102986543292),(1143,139101979771037),(1144,563003284902903825),(1145,1148554810553598136),(1146,1121531562716209321),(1147,6510272592),(1148,3763527650936929533956),(1149,574473094822490829554969542788),(1150,47834460618772),(1151,563003286044024861),(1152,9335052421375286984858),(1153,382843355748802580),(1154,136353737015392),(1155,127008962683044),(1156,1071957877995151496),(1157,869295894495019144),(1158,1008885487811174433),(1159,1044961022799683748),(1160,1139547059529613432),(1161,1148555360443310255),(1162,53332622934081),(1163,274854729019115366590001463342),(1164,106115355779234),(1165,1098981675520925859),(1166,69823350833184),(1167,68725584339012),(1168,1139533859148005463),(1169,122602056810528),(1170,262463237486290336104581316612),(1171,1139514621721690274),(1172,69827377741889),(1173,4026966052),(1174,959366236432547868),(1175,554002134774620196),(1176,572010484829143110),(1177,486445391383273513),(1178,4161183782),(1179,463926291520200745),(1180,95668787273862),(1181,14647012054642926436356),(1182,586853704731351957705168593062),(1183,3837377660034230853670),(1184,14647012054642926526482),(1185,486445391383175204),(1186,1062977069368598703),(1187,9335169515514951745656),(1188,69827377725500),(1189,68723839205405),(1190,73751596254952032952402068),(1191,9187541525778134745284),(1192,8117414155484147056661),(1193,62870636653085369849487502),(1194,434214),(1195,4612140932571314167849),(1196,391859351230611484),(1197,869291495843684413),(1198,130857454665901),(1199,130300517498972),(1200,98966516178965),(1201,57731273383998),(1202,69827377856604),(1203,604184865318429912086009036892),(1204,68725181521973),(1205,1099008066954502308),(1206,1787965337157812228),(1207,414377898519330836),(1208,869298093920936096),(1209,9298230997419579277484),(1210,69825498677313),(1211,68726725247014),(1212,2751725585),(1213,563017029805252677),(1214,81919790981188),(1215,8412679167448890220630),(1216,5704687652),(1217,563000534983155732),(1218,495453140528119846),(1219,9408965512754617892927),(1220,563009333223923732),(1221,563007134804615245),(1222,869298644079460514),(1223,563017027993190445),(1224,68725651431484),(1225,563003285440069692),(1226,12886466733),(1227,1139538264443338916),(1228,1071986469257322701),(1229,46732801359908),(1230,53332018634781),(1231,6510256181),(1232,1098979476296196244),(1233,8412679160297299820596),(1234,105563586043937),(1235,69825297104947),(1236,9298194966416557285481),(1237,127558852304982),(1238,1148545463832289456),(1239,6510092308),(1240,477429394961661972),(1241,53332622934045),(1242,794644),(1243,963849490866184201),(1244,14831853655),(1245,532518),(1246,1148557009711120574),(1247,1135006070466060309),(1248,544991635844014133),(1249,9371909852130196578344),(1250,382841706011574301),(1251,131400163369054),(1252,4362510374),(1253,15369609380),(1255,1139528365549494324),(1256,1148547662855143593),(1257,130857454641328),(1258,13825794191),(1259,495453140528324678),(1260,139103590449316),(1261,68725315903517),(1262,129757943177392),(1263,56630687875113),(1264,9408979023552426016954),(1265,9408708773487171616928),(1266,562996688168656916),(1267,136905574113464),(1268,1121523316177813670),(1269,1031445275242807444),(1272,68009198625294443101831325),(1273,32947139744644019507281964),(1274,1044941228771451043),(1275,9076870067985173766183),(1276,1144052858179518559),(1278,46733808074805),(1279,846777897163235461),(1280,139105000005820),(1281,9408911461310067622054),(1282,1022420481855627428),(1283,140204511650014),(1284,1044948926158151815),(1285,130857253478576),(1286,1067447680156934276),(1287,1139534415614607388),(1288,127008962699430),(1289,544996034964398118),(1290,696349),(1291,906210194384796718875747663942),(1292,140204511649887),(1293,118780872928278789386240038),(1295,562996688168853533),(1297,1135030259721953367),(1298,9408979010356273127603),(1299,32040223973969267557703684),(1300,38085258972469627065827366),(1301,1144031959606550613),(1302,9002839869818438942748),(1303,8389140509),(1304,8707876633667238756512),(1305,1139536612759666850),(1308,53329065574417),(1309,1121476580557750356),(1310,64079746868077093224218708),(1311,74357498236005667501834374),(1312,1148557009174143191),(1313,60480052568105),(1314,53332488708128),(1315,8523669545),(1316,631419546145666184945985667229),(1317,69826438225958),(1318,490942942623146004),(1319,5704515603),(1320,3837386691975785865248),(1321,507923),(1322,4021840609817492029444),(1324,1148557008100319422),(1325,53332421550112),(1326,77078171589914098054824056),(1327,679998),(1328,14905532219789217882173),(1329,307041168527758110209454997532),(1330,802217790291433690200889655300),(1331,69827377872990),(1332,69827377872961),(1333,9408974512256620175567),(1334,468430992672604201),(1335,8523726945),(1337,1823994134915096582),(1338,140204712829133),(1339,8523227183),(1340,3355779079),(1341,1139548158973976733),(1342,252559717614711136174987067396),(1343,2751725575),(1346,563003285440167968),(1347,15503482966),(1348,262462633392378466706752110620),(1349,14647097636781151133702),(1350,8389484636),(1351,53881573187643),(1352,68725651284027),(1353,69827176046639),(1354,50583239294995),(1356,269901155104287026273338302525),(1357,1220640),(1358,50583239565331),(1359,56629211316271),(1360,6912622599),(1361,2150190453584585924434242635448324),(1362,468430992672694351),(1363,68726724976693),(1364,140203236540631),(1365,37480722203628425615786028),(1366,55531511914501),(1368,32038895664264827462058000),(1369,32039854998555396720312336),(1370,563017030878896181),(1373,3099395315889445421062),(1374,1035950524204638342),(1375,140204712960220),(1376,139105000005852),(1379,1148544911525945506),(1380,6510329948),(1382,1044961020786016365),(1383,9408974506756511072358),(1384,46731995906053),(1385,123707138408500),(1386,262473817100029646078455365636),(1388,869298644079050780),(1389,77078356160925530475372706),(1390,1148545463832150192),(1391,486445941273698372),(1392,1148557009039663285),(1393,15369674915),(1394,6510313559),(1395,139652271947872),(1396,1008892084881104917),(1397,968354193227153492),(1398,130857387729111),(1399,6308978775),(1400,46732801286149),(1401,8117553797861740028052),(1402,37480722217145821701881905),(1403,4575283464424686755886),(1404,14429741140),(1408,130856984641705),(1409,140203236507838),(1410,1148555359436939483),(1411,140204444524728),(1412,1139516820946182196),(1413,1148557007496159389),(1414,1121527164602982497),(1415,563003285842878496),(1416,563000535318634528),(1417,69827377872958),(1418,712771),(1419,1824004582758588422),(1420,335889),(1421,6509994013),(1422,53332018757661),(1423,140202632265903),(1424,53332488675357),(1425,122602056712224),(1426,527425932573040667241065750621),(1427,8255103046),(1429,1148545463832297679),(1430,1139536614974103716),(1432,140202833731774),(1433,70126147096801536703266948),(1434,6308945939),(1436,15089828512195668254741),(1437,68726725247027),(1439,1564722),(1440,69822545518633),(1441,139104932913336),(1442,1318932),(1443,1040437),(1444,8302034753246813757597),(1446,125907236135081),(1447,53330676531248),(1448,6510092336),(1449,140195182403647),(1450,140204444541112),(1451,9372080965826292457557),(1454,572025878663061569),(1455,140202632142911),(1456,8523358268),(1457,532540),(1458,1026887242675462247),(1459,1062977069368484009),(1460,1139516820744904864),(1461,1121530463137497257),(1462,1071986467646464175),(1463,144296839433610434885718817571138760228868),(1464,6912622633),(1465,139654687866964),(1466,1040434),(1467,1071984270166909094),(1468,8523358261),(1469,140204712960188),(1471,62871706577752443885592712),(1472,1121531562716307637),(1473,1044961022799421573),(1474,1148557008569802909),(1475,436884902144081949),(1476,32040297760950510600945670),(1477,15503483006),(1478,53330676531260),(1479,745559),(1480,8449478080004202184840),(1481,1139547611432681641),(1483,4362412049),(1484,140204511649982),(1485,59927746158624),(1486,6308945958),(1487,981901280825409620),(1488,3136216737647807332357),(1490,5839167558),(1491,1148545463832068262),(1492,1139548706112372898),(1493,139652406165588),(1494,1116968032187777040),(1495,3837314625581896466439),(1496,252559716987521837668862312452),(1497,6308945982),(1499,434205),(1500,47834259144711),(1501,1842018981268070406),(1502,6510272597),(1503,69825498636373),(1504,563003285574426689),(1505,8523538497),(1506,136904701386933),(1507,103912372183072),(1508,53332622835729),(1511,140203236565207),(1512,22542136016913),(1513,1148557009576632508),(1514,1112516666678870180),(1515,68723033800733),(1517,140204712976574),(1519,572025879535558743),(1520,563003285574426644),(1521,77078319204407881946759340),(1524,9261364524271848161428),(1525,16912310364),(1527,544992182982221832),(1528,139101979811997),(1529,1148554809747972277),(1530,544994935452770340),(1531,53332622876701),(1532,2535563671855448907461402672087084),(1533,55528894308372),(1535,6912647209),(1536,1148557006153883817),(1537,1031444175261311141),(1538,139102919237789),(1539,1148555359906750654),(1540,2990417),(1542,5839044627),(1543,123709958095008),(1544,4094124070),(1545,57181517258799),(1546,9371972902526926135401),(1547,1144030862041161815),(1548,311315),(1549,563017029335531597),(1551,139652338819167),(1552,9297861653862831333392),(1553,76170222544800060187263008),(1554,981897982155816976),(1555,68725987065885),(1556,1013431975707672733),(1557,9408979015856448610466),(1558,9408974493560760926310),(1559,8523726935),(1560,77077212224100530763669666),(1561,8523726910),(1563,2576128491667288936085707345477676),(1564,1022438075987951764),(1567,262463237744553761983627837444),(1568,274853519207743932435632537604),(1570,8412679160296561352741),(1574,136905774579814),(1575,1008926177124515936),(1576,139104194724045),(1577,262474421489161483201370275844),(1578,14905446628855973748768),(1580,60480119693350),(1581,1564725),(1582,454892702778335252),(1584,116558701961237),(1585,5704785973),(1587,532500),(1588,119687567288493311217205314),(1589,8117526774614708363397),(1590,1139511872942481555),(1591,307041168638452088749129244700),(1592,9999654948),(1593,140203236565158),(1594,14965989461),(1595,1044949476048404489),(1596,56629010014249),(1597,105010273099817),(1598,6912720937),(1599,55531041890345),(1600,1044949475913162761),(1602,8302034749398522790045),(1603,5838544903),(1605,563000534983155748),(1606,5839044670),(1607,563017029469773901),(1608,20771398479259925572409339057071931438),(1609,1139540463197888669),(1610,1368126),(1612,29140413980717),(1613,554003234286264358),(1614,6510272577),(1615,2398355985748044619813),(1617,121502545199169),(1622,11073396756),(1623,6510272594),(1625,69827176546369),(1626,869299194304921745),(1627,1044961021591421101),(1629,110016861721360227189096492),(1632,68725584339004),(1634,9113790580479540109508),(1635,747666814557536356),(1636,1819512527936544812),(1637,9076843046387410395302),(1638,9408974510600371904551),(1639,12027628455864977121286),(1640,32040223973969267557703701),(1642,563009332753956893),(1643,1139536612960837796),(1645,123706870669423),(1646,1013416031178530973),(1647,563009333223759925),(1648,47834259169287),(1650,8449491592453157101716),(1651,9408906956610593087650),(1653,67623992074276),(1654,2150190453584585906418744278794244),(1655,20605184107795874617124120365495451668),(1656,1368129),(1657,1144050652847726677),(1660,127557241798831),(1662,46733606690845),(1663,1148554809747873961),(1664,8560226112736332939399),(1669,9335151509363719110844),(1670,1148555360443547701),(1672,6912745513),(1674,9408979022452780179613),(1675,1148557009710866622),(1678,572010485164728352),(1680,1220705),(1684,136351857418281),(1686,1122336),(1687,1044949476048404512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eec138827f052d 0x156c377870d011a 0x146c296850b0306 0x2e0c450803f06b6) (w 0xd2403385510a0e 0x23f430d81510926 0x1aea01fc4930692 0x27043e7429789b2)) (q (w 0x323c269829686b7 0x1f343e3863310e6 0x113a14bc51b00e6 0x1bf41f58365097e) (w 0xfc2968b8b06b6 0xa5c051817286b7 0x156c384803f06b6 0x14b4033850b0306))) (q (q (w 0x168c01589ca807f 0x10e45468cd08057 0xd5c2974297886e 0x1aa454c817c86b7) (w 0x106c1cd84831982 0x2c1a186fc8737 0xfae3c780150022 0xfac1b98c750081)) (q (w 0x1044033855105aa 0x10644a8b8b007e 0x175c2a382030d9d 0x1f3c50f876a85ab) (w 0x12b416a85bb10ce 0xd6c2f6861b0056 0x1cc02083570b46 0x104403385510836)))) (q (q (q (w 0x10644a803f0a0e 0x1daa1f5c6451609 0xfac039886713b6 0xd2256c8950082) (w 0xbec07f852f857a 0x2e5c3a445ed96c6 0x2d2427f87e7023a 0x1ed4256849f18ea)) (q (w 0xfc44a804107d6 0xbec4b1403f8822 0x47663a8b488083 0x2792256c411093e) (w 0x1f9c256876b0a72 0x219c20d80670082 0xfc43b885500e6 0x1a6c1b58bba895b))) (q (q (w 0xdae3ef87dd0746 0x9ec29cc5e31835 0x1f742ab853106d6 0x2e941ef841b00ce) (w 0x104033436b90e6 0x2d8c17d852e8083 0x1d8424f84ff01ea 0xfc2088041109a)) (q (w 0x276c25684e10a36 0x127e24f8b488a5f 0x1d3c1788c3112c1 0x1d342ab89630d36) (w 0xdac24f87630ec2 0x104403389db0a5e 0x138428d8467007e 0x22840e94467895a))))) (q (q (q (q (w 0x544139860704a2 0x2744df83690c36 0x13fa1b4c795011a 0xda421c847b168a) (w 0x214c2ab87b31196 0x154420d807308ce 0x199c01f841100ce 0x1e72233c4ad09c2)) (q (w 0x26c2256c7dd0aae 0x225443388cb06d2 0x216c42985570f66 0xfc033855100e6) (w 0x1f9c66e87ce86d3 0x1dac34d80410146 0x146c01f885510be 0x1d5a297c36913b6))) (q (q (w 0x1a6c38882cd0146 0x2c008804103a6 0x10241db801507ee 0xfc29788cb0eaa) (w 0x16940d1851b08ce 0x104403385510bba 0xdae28d836a87ef 0x1bbc467877110d5)) (q (w 0x213439f855b0226 0x21cc226804107be 0xfc1b5841b00ce 0x142c1b4839b0a36) (w 0xbc408183228083 0x8f411f80408a5f 0x14e4629404187ee 0x14c4050809304f6)))) (q (q (q (w 0x19c1cd8ba50d36 0xc9c33e43f78836 0xfda193c7550b82 0x1041fbc7ab0f5a) (w 0x146c1b4803f0a16 0xfde28d83f68083 0x8f426e89c71601 0x13745e1836a89bb)) (q (w 0x142c1cd803f07ee 0x1022020c04106d2 0x47c4f18c29064e 0x5945fc43278f12) (w 0x263c13e82910c9e 0x8142cb81d3110e 0x19f42e9895d05e2 0x30a407a8388840b))) (q (q (w 0xdae25f841106ae 0x10243aa85c10409 0x1de419384ad06d6 0xf7c4ed8761112a) (w 0x15444398ba5097e 0x1e240c184670822 0xda428d89c10f8a 0x19c0208557109a)) (q (w 0x30bc42a403f807e 0x16cc2a8807314d6 0x19c1c5823d1602 0x4743b04041807e) (w 0x1cc4d4841113b6 0x17741e8803f00ce 0x154401f838b047a 0x279208ec41100ce)))))) (q (q (q (q (q (w 0x138424f87610b0a 0x10242d881c30b96 0x26a420d8041023a 0x10442a885dd00e6) (w 0x19c1c5823d1602 0x276c4d44041807e 0x476033803f00e6 0x91c43c895b04f1)) (q (w 0x1d7c08f8cdd0f86 0x8f40208553023a 0x10601f80670716 0x23f4062834918ed) (w 0x2e941b280670aa2 0x44c02e873c823b 0xe2c2a88389072a 0x2d941d1411386ca))) (q (q (w 0x31c01b8bbb0756 0x10dc241849101fe 0x28404981130692 0x21cc19d83df023a) (w 0x1804208841b174a 0x1cc01f89a90082 0x14440be404180ce 0x19c24186a90736)) (q (w 0x21242ac87b28227 0x5f65638adc823b 0x71408f831503d1 0x1f3c18a800c8387) (w 0x7c40e1876b06aa 0x2b7443385b1038a 0x70e2df823d0bba 0x71603989db10cd)))) (q (q (q (w 0xb7c07282a30661 0x74c0e2876b023e 0x70c2d583d307a2 0x2b742ee8b010b7e) (w 0x19c2a88073047a 0x1045c5803f0822 0x7162d98c2e8387 0x17fc29f82030a8d)) (q (w 0x2b7427e81e98c4a 0x104403385510b76 0x7c602088951716 0x30540e185ed0fcd) (w 0x203442f803f00ce 0xfe039889510ce 0x16ec4ae41c383e2 0x104402081c3007e))) (q (q (w 0x24aa01fc0670aa2 0x10616187e103c2 0x70e31a84690ca5 0x20940f8c0731029) (w 0xc560eb8516840b 0x1f8c3ea803f0fad 0xcee1628896864f 0xd562b1835d0a4d)) (q (w 0xa5614a829304f1 0x15140a8838105a9 0x3744b585070c52 0x23e216ac61b0abe) (w 0x2984191435d8a62 0x30c58b84b918aa 0xc40b436994fe 0xf6c533436b80e6))))) (q (q (q (q (w 0x2cd4351438187ba 0x31c64388010186 0x121c24784cb0202 0x1ecc00187a28717) (w 0x155c0b5887a8737 0x22414e8a5287bb 0x1a9c3468683049a 0x2b7c00f81e11072)) (q (w 0x1a5a044c5030596 0x20bc2318863007e 0xb3446181aa853b 0x1d1a1fbc27f02a2) (w 0x15dc1fb4409822a 0x2d3c0ec8b8c87ef 0x1f9417d8117006a 0x220a01ac80910b6))) (q (q (w 0xfc431446780c6 0x10bc232446988c6 0x142232c469088a 0x30645298ba50a62) (w 0x3c4150448380ce 0x127e3bd85bb097e 0x1142234c4691445 0x24c12144ad8c7a)) (q (w 0x106c0b389af018e 0x16ec1504243822e 0x106c234844a8543 0x1bf4396886688d3) (w 0x11741c3882f107a 0x214c08e855108ae 0x219a1c3c7b30aae 0x94c39986250f5e)))) (q (q (q (w 0x1b2c579871b08e6 0xd6428387951706 0x1da2239c42706ca 0xb44f584a31636) (w 0x11ce23987cd02ba 0xdcc4178401084e 0xe1c359839508ae 0xd641ea835b0e32)) (q (w 0x15442178619120e 0x10542ab8853023a 0x90404143878f66 0x1da44ea81bd0fca) (w 0x10541ca8349163a 0x219c1038a1106ee 0x2bb42d985071552 0x28fa041c459107a))) (q (q (w 0xddc314808300aa 0xe1c40f8465105e 0x214c28385510c56 0x15608e87b30aae) (w 0x154041c8610e8d 0x117441e40558f66 0x11a440f8055037b 0x219c0928aec80ab)) (q (w 0x116441e85071552 0x214c08e8055105e 0x20f202ac7b30aae 0x2bb422c85b314de) (w 0x20f208ec6fd10ce 0x11a440f845d0e5a 0x1bf4433811d105e 0x49625189ea823b))))))) (q (q (q (q (q (q (w 0x117421384731079 0x241c1ea835b0802 0x20bc234881f0c32 0x4741bb837306f6) (w 0xe1e26786ea823b 0x193a232c51b0825 0x154c56f44738916 0x7cc1e985b089bb)) (q (w 0x166c2c987e089fb 0x14fe35b87348a73 0x1b5a2c2c1171509 0x18ac0ed459381fa) (w 0x52611c814883b7 0x20aa2d5cb170d79 0xbf45c34601890e 0x18f660686a28c6b))) (q (q (w 0x1c541d1859d0d51 0x1a5e25f877a8d07 0x25aa353cb9b0fc1 0x1244b646b38c32) (w 0x1c6624787768d97 0x7dc0fd8c9b0c9d 0xbfc09483230b3a 0x1c4c3a58b1111a6)) (q (w 0x1e6427d41fb8dd2 0x1c4e24782bf05ff 0x193a399c80118a5 0x1cd624584f3077e) (w 0x4043328b350e65 0x8c0cd473d8996 0x168c2eb401d803a 0xe2c57287c08337)))) (q (q (q (w 0x11144e787cd0f72 0xe2e3e081db0f96 0xa43e681010dfd 0x1efc3e084570f7a) (w 0x1245dd474d8716 0x13141d18ab3018e 0x10ec54283db0186 0xa43de87cd0c5e)) (q (w 0x1f043dc87c708ae 0xa63a6838b0f7e 0x2b72024c1f31419 0x6021c5c23d0ad6) (w 0x5340d581b3007a 0xa20a6c2330aee 0xfc56944c588b2 0x76c3e584c50f7e))) (q (q (w 0x103422140298052 0x13165258b9c83b7 0x18be4118bf70eb5 0xb7430b81c702d9) (w 0x71c1cc416d847a 0x19f40f385d8838f 0x6dc27285c1080a 0x1684500849d0956)) (q (w 0xe6631f87811582 0x209a2c7c3050b1d 0x157c367474d98fa 0x1b3e31285bb0a0e) (w 0x85412089b717dd 0x1d8e4c680288eaf 0x1dde3d286cf0e99 0xaa417187a91005))))) (q (q (q (q (w 0x71e3c081c68ef3 0x185630a8be914f5 0xd2430a899b1021 0x12bc64985970f76) (w 0x311462e808d0f52 0x1e940e388250eca 0x1d320e3c2470c56 0x169c4b887750af2)) (q (w 0x237c33082e70c82 0x2da43d282dd0f02 0x17a455042e785e2 0x2744138ad50872) (w 0x1dd43ad83d70342 0x127425784ab155a 0x20a419882e708f6 0x1dd204ec81105ba))) (q (q (w 0x209c24e84ab06de 0x27448c8757034e 0xb743c088250822 0x27622e8b690f4a) (w 0x5f20d3cbdb104d 0xa20bec4110ad2 0x12ac0db42cd859a 0xb7401442e7893a)) (q (w 0x25ea1ebc77906df 0x1edc40143c18782 0x1e044c682cf0052 0x13940db449d8552) (w 0x158c08e44e189c2 0x2e742238cae823b 0x20f4223c16b13be 0x46c4bc874689cb)))) (q (q (q (w 0x218441e456381ea 0x167c35145798e8e 0x1856010853e8b3f 0x146436d839706a1) (w 0x61c2f286910756 0x21142258b35089e 0x12e026804b173a 0x158c56c8cb50af1)) (q (w 0x219a026c7b30ed2 0x61e3ca830f0a96 0x1466283855f1141 0x61c28c88bf0001) (w 0x13417888e110a6 0x27e2026c7b3107a 0x91413981ed061e 0x20bc3ca8bb304f2))) (q (q (w 0x12a4074861d05e2 0x61e22a811f016e 0x33464287fb0e35 0x115443b882e819b) (w 0x1ec06641ed809a 0x1d1c03080650456 0x7b443383311632 0x12a407480e30f2a)) (q (w 0x1340c3811f016e 0x1363d98ad90ed2 0x31c08e804b1091 0x1543d988090996) (w 0x20bc14e84e48097 0x214c02581bc80c3 0x3dc22b882f00c2 0x12e02687b3085e)))))) (q (q (q (q (q (w 0x12e025846110c5 0x24aa026c00303e1 0x13a452e4061993e 0x1ee184869880cb) (w 0x204a066c24f1249 0x207a071c823112a 0x21fc08ec82f08d2 0x5b419a418781c6)) (q (w 0x305c41f416d85ba 0x5b44f181871062 0x118c22d84610502 0x268423080ba830f) (w 0x61c00980091236 0x2ee01486110502 0x2b520c3c04f1561 0x7aa0dec487155a))) (q (q (w 0xe4448585650412 0xccc19a829f0d6a 0x15fc142823d13ea 0x1cc5f0846883d7) (w 0x7c60518be083db 0x10541988ce70bb9 0x28e439c422b8482 0x1e943c0857f0456)) (q (w 0x2dc4413422b83d6 0x20c431989670a0e 0x4d4622860d0456 0x15fc40189810552) (w 0x7ac3d284870146 0x1412115c1f1048e 0x22e444c89bd0b9e 0x28cc6228980853b)))) (q (q (q (w 0x1d6a22ac0730f02 0x1cc22a82e3133a 0x8ae0f5822b023a 0xa7222ac8771021) (w 0x2dc440b429d8c3e 0x15fc62d82a10953 0x208412381eb0f46 0x2ec230822b08aa)) (q (w 0x2d04608818683d7 0xac40cb858703ba 0x4f42aa89330d02 0x116c0f5418782d6) (w 0x8ae19482de83d7 0x3f402384670e75 0x1d74079887d018a 0x21cc41e8a1f097e))) (q (q (w 0x187c14e80a30836 0x1e0c41f88131046 0x7ac230846308b6 0x118407140bb8176) (w 0x2ec0f5846308b6 0x236c5fd88248177 0x116c21780a300e6 0x91c16084a881c7)) (q (w 0x118412b87a31022 0x6e2071c45b01c6 0x4cc13a8a330656 0x1e8a071c25701c6) (w 0x7ae3d387a503e2 0x21f213ac87d1021 0x2d1c410429d81ea 0x204a14ec0bb053a))))) (q (q (q (q (w 0x205c410817d0542 0xa7216fc57f0efa 0xbc40b582df0cce 0x91c43e888d04f6) (w 0x1d3a14ec0bb01ea 0x106c0f58a1f023e 0x1ecc22d87a30f4a 0x118405d80e3053a)) (q (w 0x21dc07a827481c7 0x9d626486fe83d7 0xe442e689090b61 0x11840f5429d8816) (w 0x5842b241eb88b6 0x12020b0c00500ae 0x8f42ee83ef0722 0x7ae0f580ba85bf))) (q (q (w 0x22d431180731041 0x7c441f43299726 0x47423188311042 0xa14230857f0652) (w 0x15c0c0432b88b6 0x2af41e6839487df 0x7bc07985b102c2 0x176c10683ef0aca)) (q (w 0x27d411e829d127a 0x2c1c30f845b0afe 0x2e720b0c28516aa 0x21f4409829d8996) (w 0x20444cf882287df 0xe44485816307de 0xca419581610bba 0x8f4230845b03d6)))) (q (q (q (w 0x15fc0718463050a 0x38e12b80bb01ea 0x58607a8a9b04dd 0x58416d89db0eb9) (w 0x184423180f504ea 0x4742bf8b810bfa 0x586222828108c2 0x118c0b0887f1025)) (q (w 0x5862228461023a 0x5844108a2b107d 0x2fcc2318461088a 0x347440941618afe) (w 0x237c039847b1042 0x2fcc5c085f702c2 0xa42bf846108c6 0x58607180bb01ea))) (q (q (w 0xa0430889e708e1 0x172a0f5cbf31062 0x12ec39783af0422 0x3413780e10246) (w 0x47416e88dd0b4e 0x1e9416f8c1f0dfe 0x204441185fd03d6 0x11842318bf31702)) (q (w 0x279c0b0857f08b6 0x38c01482810c22 0x1cf205dc0bb01ea 0x112c2f084210e6a) (w 0xa540fe8c6e81c3 0x2952071c27b04f2 0x195c28981618786 0x2a421b87eb1916)))))))) (q (q (q (q (q (q (q (w 0x121c1c689830bc2 0x144c52a41eb848e 0x23244c4843d0046 0x9ec0fe8cec8047) (w 0xeaa108c247111a 0xef41ec80370e7a 0x132c587866509f2 0xde0808801018e)) (q (w 0x1cda13ac3d10b61 0xa0601f87a31632 0xa56418803f1041 0xb763be803f0f01) (w 0xb7e3ad803f0eb1 0x2e7a194c57513b9 0x205a195c1b7007e 0x1ce21d5c827007e))) (q (q (w 0xa0614087a51632 0x16721d7c4250051 0xefe1df83ff1812 0xf46243848f0eb1) (w 0x8ba1ecc47b13d5 0xdac413422f877a 0xfbe490882286d7 0x1f22026c04d1049)) (q (w 0xf0e5fa82cb0786 0x2ad21ffc42d0029 0x118c41e44258bc6 0x11c60398822885b) (w 0x972240c2bd0d7d 0x1cc3ad4425884a 0x401444a98eb2 0x16ec2ff8c068003)))) (q (q (q (w 0x2cc51e44bb8a7a 0xa0c5b544e58eb2 0x20fc4cf80290c22 0x90c41f450588c6) (w 0x14143da852d08c6 0x2f143f342439062 0x267c2a042438486 0xa2121c2430052)) (q (w 0x116c121450591ea 0x1304577424396e6 0xa41418b548983 0x223417882a08ac7) (w 0x200a150c2430ade 0xa842b145658572 0x41443442a18486 0x15be5aa82428ac7))) (q (q (w 0x9f2238c4711025 0x33628d8279019a 0x35a030c2b900c1 0x96c06bc51b0586) (w 0x25c05480d68af3 0x16c634b824281af 0x24aa030c2fd00c1 0x24bc55a45cf826a)) (q (w 0x183622d811c8bfb 0x1d6a34bc00b0d8d 0x208a34cc7d7057e 0x1cc3eb46b592fe) (w 0x32542a346c78faa 0x90c17e8a690b66 0x208c23884690a7a 0x188423188130fb2))))) (q (q (q (q (w 0x158622d85610a0e 0x294c53f8ad1187d 0xbf428d82350602 0x1cec20a84ac8603) (w 0x16ec2ff8677172e 0x12b62b686210a7a 0xbf42d98c950a91 0x18cc5d28cb306ca)) (q (w 0x15b43d384ad0486 0x10da256c82308d2 0x1bbc35d87710696 0x1364269855d0e12) (w 0x106c234851b1252 0x60c01282830ade 0x208c2388833095a 0x14b431588370fb2))) (q (q (w 0x9622d85610052 0x92256c163174d 0x12ec121402588c6 0x99225dc2f105fa) (w 0xa45e28461004a 0x996549891c804b 0xffc2aec0110d2d 0x15be5ae88108ac3)) (q (w 0x90c230881f08b6 0x18841418b551726 0x2d3a34bc0250052 0x942dd85db042a) (w 0x1cb412146bb8ace 0x2e5c39b84150d76 0x1e8c22d88110976 0x228c34b8567004a)))) (q (q (q (w 0x12ee230862b0176 0x94014845b12fd 0x23642df8ba88d2f 0x141c58680a50a32) (w 0x159c5a182830d2e 0x94014864b00e6 0x29a412140a58976 0x141c586853d0b66)) (q (w 0x12ec21780a50c1a 0x23d44bf453d804a 0x9401486210a7a 0x245229ec45b0ada) (w 0x18342438bbf0b62 0x9425d842f014a 0x127c12140a58a7a 0x159c22d87d70e5a))) (q (q (w 0x9601280bb014a 0x296230845b1021 0x1f5a121c4610c19 0x28c05d845b135e) (w 0x9412b82c1014a 0xb042318822893f 0x127c22d802504ae 0x127e05d87d68583)) (q (w 0x127a12ac25507fd 0xffe41188110da2 0x228a25dcc7f0049 0x96c15c853d8176) (w 0xb0412182470c56 0x12ee25d8025027a 0x112c1ef805104f1 0x94123852d089a)))))) (q (q (q (q (q (w 0x118c1ff40518976 0xb04121845b08c2 0x14413d43ff804a 0x146012824707fe) (w 0x1e8c1508b5d0a79 0x1441ff841b1026 0x1184231862b0976 0x2f7a028c2c10486)) (q (w 0x1e8c58682a10b66 0x11842318813102a 0xa8602882c10486 0x21e415c857b0fb1) (w 0xa840f887a71066 0xb0412184630c42 0xa861ff8051004a 0x20cc111834911f9))) (q (q (w 0x28c4c081f1026a 0xb041218463004a 0x9ea0f8c3ff00a2 0xe0e1c189e902c6) (w 0x7c440a8025048e 0x97a1ffc05108c2 0x91c1ff8223026a 0x11840f88815004a)) (q (w 0x15e413d43ff80a2 0xb041218135048e 0x11840f888190542 0x941ff809f0122) (w 0x90c1c182228487 0x9412381f1102a 0xa2012c05108c2 0xb6c01440518506)))) (q (q (q (w 0x88e273870483e3 0x2c82121c4c91365 0x21640614283891e 0xe6a07dc0fb01aa) (w 0x1ec43d280fb0506 0x3ec3d184570176 0x129406c870481f7 0xa8658588db096e)) (q (w 0x16a42d3822301e5 0x1db4150866101b2 0x2c2c46d862705c6 0x2acc36586ea8543) (w 0x2a1452d8a4f099e 0x1e8a160c1010dfe 0x40427d438388ae 0x10ec40082c087ff))) (q (q (w 0x2dfa160c101018e 0xe0a25dc11b0482 0xe0e3d6879f0582 0x133e3a782a10f66) (w 0x133a2b3cb250051 0xda267c7b501f6 0x1eb401bc4cb166a 0xa5a150c2a10f66)) (q (w 0x106c647864f0a22 0x178c1ae827a852f 0x120c5d28021052e 0x121c033860103da) (w 0x133c15087a4852f 0x3ee3da80fb0e9e 0xcc419982db0519 0x5bc0b885aa8543))))) (q (q (q (q (w 0xd7601f87a285b7 0x1e8c01f84590f49 0x8dc65b448388ba 0x2ec24187b0899f) (w 0x3ee07d87a70907 0x120c288c7a70a96 0x15b62b48b768907 0x88a17bc6a705ed)) (q (w 0x1db406c878b14ea 0xd743d842238c4e 0x1e721aec46308ba 0x26b22bcc483022e) (w 0x11843d8457b8ad2 0x2de05b80288b57 0x16c62e18b6d0cf1 0xa2306c3bb0f39))) (q (q (w 0x11fc27b425384a6 0x216c00188188c43 0x2ad40eb8cea8d2f 0x1a9e15a8b9b064a) (w 0x6c60d682670361 0xa20a5c14b0051 0x9c4014426784da 0x9be137802884db)) (q (w 0xa2138c2d90051 0x9ac014427384e6 0xb662fa802884d7 0xa205ec2570179) (w 0x2b401440b38166 0x2c60588028815b 0xa205cc0b90051 0x185c01445f58c22)))) (q (q (q (w 0x185e30e80288c23 0xa230dc61b0051 0x53c014427f84fe 0x9461288028829f) (w 0xa2169c2d30051 0x55c014415182a2 0xa3612b828c82af 0xa2a143c257050d)) (q (w 0x95c0ae428b84ae 0x9a6134802882bb 0xa2174c2e90051 0xb94014461d91ce) (w 0x1aee4ff802885cb 0xa2365c9270051 0x95c17746db940a 0x1bbe455802885df))) (q (q (w 0xa2384c8ad0051 0x24b4014473595b2 0x1dc656d80288e9b 0xa23bcc9e30051) (w 0x237c01446938d26 0x1e265c280288ef7 0xa23c5c2571665 0xc4014478f980a)) (q (w 0x1e6663580288063 0xa23d7ca250051 0x124c01447b79722 0x1ee667280288927) (w 0xa2118c2310051 0x28b401447bb99ba 0x1efe46080288f7b 0xa23e0cc010051))))))) (q (q (q (q (q (q (w 0x33fc01447c391ae 0x1f1e63680288f8b 0xa23e4cb830051 0x95c176447588ea) (w 0x36006802885db 0xa2131c2630051 0x2534014405980b2 0x1f3612b88e48f97)) (q (w 0xa21bfc25706fd 0x129c014434d869a 0x1f3e5798028894f 0xa2015c2570055) (w 0x5b4014425785aa 0xb56272802882db 0xa2272cae10051 0x12c014409d813a))) (q (q (w 0x146628c80288097 0xa21fbc3f70051 0x6c401446b58d6a 0x10a400383448053) (w 0x20740128816800f 0x16cc470867c8363 0x138c0b5855718b2 0x33cc41647fb902e)) (q (w 0x215636788269057 0x20421aac50706a9 0x12bc42cc2df142a 0x21ee3b7833090d3) (w 0xf5c0e382e1047a 0x71e4348b47052a 0x71c1b788cd0139 0x285416f409d90d2)))) (q (q (q (w 0x276408809d023e 0x3ba0e3c11f10b1 0x91c43c82a9167e 0xb7a077c811038e) (w 0x9e42f4877f0f76 0x27408e80ef1022 0x71c1188295061a 0x303a077c78101de)) (q (w 0x11ec186886f097e 0x71e0e3809d023a 0x1fb441485930dd5 0x1ce41f280ef0f4a) (w 0x18cc33785b306ea 0x135c0e389650b2e 0x204404e811d10de 0x71c52f8c1a838f))) (q (q (w 0x27408e88110c66 0x1e040be41c7861a 0x5ac41381c7052a 0x9f4170c0ef0f4a) (w 0xa0605f828086eb 0x47424a82df03e2 0xbc40778811013a 0x2e64413459386ea)) (q (w 0x178c318827b02d6 0x27408e85930ca6 0x71c14a80ef0f4a 0x17aa0e3c37505e2) (w 0x49c329833f0862 0x16f40b4816b0c6e 0x25c45982b104f6 0x71c12388030152))))) (q (q (q (q (w 0x27408e87ed1052 0x49e07787a51022 0x17a43bf828105bd 0x49c15482e104f6) (w 0x3bc408809d023a 0x209a04ec37505e2 0x1af2077cac70eae 0x49e34783050612)) (q (w 0x2a60548ba104c1 0x2c04485820d0f95 0x2edc023808d0c2e 0x8f43c080c70186) (w 0x27407a811f0eb6 0xf146488824838f 0xfdc26f84d7049a 0x1f8443882790ca6))) (q (q (w 0x8244188633168e 0x20bc24e81f50622 0xcd417882a907ae 0x1e0441481c70666) (w 0x9fa0e3c23d0fda 0x9fa140c1c718b6 0xb863d281c7111a 0x20941828b6f104d)) (q (w 0x138420681db0716 0x8f43f68829163e 0x8aa0edc1f5048e 0x2a8c413856b0d66) (w 0x1043f083070b2e 0x7d417081db1062 0x7c3d48091093a 0x24ac401882f026a)))) (q (q (q (w 0xa0419882a907ae 0x2743f687811052 0x71c13f8247047a 0x1ea4061401f8f4a) (w 0x9fc00f80f5023e 0x97200fc7a5038e 0x10615482e30f52 0x71e0d88073104d)) (q (w 0x76e32382510c11 0x1202115c2a904e5 0x6c2ca4281855e 0x91c13d825f02de) (w 0x11bc1e387f2855f 0x2e74358844e85c3 0x5ac2628c5885c7 0xaec33582e2867f))) (q (q (w 0x9dc2f38a6c8577 0x205c2e481b085c7 0xb2410586ee86eb 0x1f3443b836f1042) (w 0xdd4408420b902e 0x77418a42c988b2 0x30cc66d881283bb 0x3441082f10a96)) (q (w 0xc561b7823d0f82 0x44098a470591 0xdbc3be8a3310ee 0x12fc5ce88108593) (w 0x16cc4de867d0c4e 0x2f6c40b816b1486 0x205416488210d26 0x1e8c1b7877d1466)))))) (q (q (q (q (q (w 0xa4457b42c9862a 0x74c63c893303f2 0x170c27288150d02 0x26f42d38a01102e) (w 0x207c31f8bdb1132 0x12ea0fcc3b90efa 0x13c1e887370816 0x40406384f7008e)) (q (w 0x13a44098b9f03f2 0x231425f84e309ce 0x2084313877d06f2 0x1914273867683f3) (w 0xdbc51942918c4e 0x1fa440c85ec862b 0xf5e039846886eb 0x8e4c48a4d0045))) (q (q (w 0x107c13b8aa1024d 0x5ac17141278bd2 0xfde16f876685c7 0xd5c2d185750a41) (w 0x107e04689ae86af 0x16720f7c1ef02b9 0x5442924431878a 0x118c41644698afa)) (q (w 0x12ee05d882c8903 0x79e4de81e70ba9 0x18ac2ab88550ec9 0x80449a44c58f4a) (w 0x3e43ad44e583fe 0x40e08187388afb 0x924553813d0861 0x52c3b741b5836a)))) (q (q (q (w 0x9fc3b1834d065a 0x24426a4249847a 0x266c28b88c90596 0x10c612385030aa6) (w 0x1e403b810700bd 0xdb41cb8aa507c6 0x1b1434e86e50442 0x21c347896d0d22)) (q (w 0x17402b87390e46 0x50c0d6804700b6 0x92421881350282 0x58c0b781710b06) (w 0x154c2818a13113e 0x8f40c187ed0f02 0x209c2e185b30fae 0x109c4f5405f8b76))) (q (q (w 0x68c04681b70946 0x208c16080c31022 0x20bc19d875b023e 0x12741988b7b01ea) (w 0x91c3f68829167e 0xb340a681d280ef 0x17c412807704fe 0x1e042e085bb0b86)) (q (w 0x308a02fc7d7047a 0x19f400684bf03e2 0x8c407a87c10ede 0x2a6c135400d8f02) (w 0x340a5827100ef 0x9fc0c1801f1046 0x363c0823101ea 0x176c39c83fb1791))))) (q (q (q (q (w 0x12fc03cc5830e5e 0x341238b3f0cfa 0x8f402f801f1046 0x1272006c7d70306) (w 0xcb408d804105de 0x7e315828d0666 0x10627685750d69 0x1e9400f88610e71)) (q (w 0x268a00fc041048e 0x1dbc59f85a5048e 0x7e2ed85d9003e 0x1d6c02380f7018d) (w 0x1ce409082a1010a 0x19f427083d31632 0x208c2ec87a50c56 0xff428b401f803e))) (q (q (w 0x16942f380cd104a 0xbc43b78b3f03aa 0x15443d28829003e 0x7e2ec85970bb6) (w 0xfec20a8bc90e71 0x10342704041897e 0x10633e80411046 0x105c44687770d69)) (q (w 0xbc41888b190e72 0x3ba020c7a50082 0x7a02fc7a50f02 0x5fa00fc05f0082) (w 0x16ec2e18827098a 0x343d2801f0b66 0x363eb84bb0fae 0x12f40ce85a106bd)))) (q (q (q (w 0xd142018212803f 0x2b8c214855d0f16 0x492020c57506b2 0x2dc3e7405f816e) (w 0x42c08a8729184a 0x23dc006408786b2 0x1ce4264874881df 0x13e407789c31472)) (q (w 0x2f443d940ef8cda 0x23407787470243 0x15d41ac842713d6 0x10541ff810108f6) (w 0x1482077c45707f6 0xa240ce890f03de 0x15d41ac861901de 0x159a077c4030816))) (q (q (w 0x4400a8401068a 0x496201840b0512 0x4820a6cbd10e9d 0x2dc610814d091e) (w 0x3bc09287cf011a 0x2b8c1ff847b0202 0x3be20a83fb06b2 0x128408a852b13d5)) (q (w 0x6dc39c8605009e 0x168400185210f4a 0x15d41ac861901de 0x100c205841508ae) (w 0x11ec63889ea81df 0x486483813512ca 0x1c090872d105d 0xfe401985970b42))))))))) (q (q (q (q (q (q (q (q (w 0x124c48386fd01ba 0xd6430c8ae3085e 0x3bc1c284570aea 0x4861fd84ee800f) (w 0x19f407985cd1989 0x1d04070873e824b 0x49425f84f9022a 0x3865a683fb0ede)) (q (w 0x3407087df006d 0x2341ec40e18c32 0xae433681259916 0x15d457180e1029b) (w 0x115c0038359082a 0xcc0778151026a 0x532003c42f0242 0x49413040e186b2))) (q (q (w 0xa2c04384f88243 0x19dc3b784bf08de 0x13ea043c4610cf2 0x1e2092c9650dce) (w 0x307c27c84f1173a 0x6cc0b18087024a 0x165c2e885cd035a 0x243c29285ff033a)) (q (w 0xfec2ba800717aa 0xe44201840b082a 0x115c1ac80ef169a 0x12d4250801e800f) (w 0xc08a8738803f 0x4d430140798812 0x16844ec84690a42 0x21e2ba83590c32)))) (q (q (q (w 0x11ec04384cb105d 0x3bc1fd84fb09f2 0x115c20a800700f2 0x10a4213855c800f) (w 0x27ac251875c80f3 0xaba043c08d0136 0x232406281df0566 0x142c04381731006)) (q (w 0x20f40c18c4f106e 0x1e4003882307de 0x117422b840b0806 0x174467881ac81df) (w 0x5443db84690fb2 0x15d41ac8ae301de 0x100c03c80070722 0x31a077c45d0816))) (q (q (w 0x1d72083c04f020e 0x313c083805f80be 0x1c3d384150e76 0x1174205840300f2) (w 0x21c07e80c8820f 0x313c3d3804f020e 0x1e400384150e76 0x1e22e840b0806)) (q (w 0x41e25180af13d5 0x6b2003c0ef000d 0x15c1ca8045195a 0x41c4f580b50e4e) (w 0x1f6411e80070946 0x20f42ba80870cda 0x11741ac845707de 0x4d45668650810f))))) (q (q (q (q (w 0xb1419d8bd70bc6 0x15d41ac80870eba 0x117422b83ef107a 0xa410a894a810f) (w 0xe543db80450fb2 0x1e64058872700ae 0x15d41ac8ae313d6 0x8ac32b402988ba)) (q (w 0x1864014847b087e 0x115c1f7883d000e 0xd64234859708ba 0x21c0a8890f0c0e) (w 0x1174043805f0aea 0x9fc2f687d88053 0x20dc3f880b70f72 0x117422b83ef107a))) (q (q (w 0x15c680404586b2 0x1e6405883ad00bf 0x313c022846b13d6 0xd6457181511396) (w 0x115c1f780070aea 0x20fa022c02908ba 0x8f43aa883d0fc2 0x1d74162838f0fb2)) (q (w 0x115c1f7883d0aea 0x2bc1d6408788ba 0x17c5718087016a 0x21e1ac8575000e) (w 0x3be3ec823d0bb5 0x259441f85c119be 0x165c04389eb08f6 0xd644e58525189e)))) (q (q (q (w 0xfbc41e80070aea 0x1174022802908ae 0x170407080ee810f 0xfbc41e80070aea) (w 0x4d422e804508ae 0x7142eb40ef810e 0x27ac23d89650b2e 0x1f643ae823d015e)) (q (w 0x208c41f80e117ae 0x11422b83ef107a 0x17c1d6813508ba 0x2b8c1ac8575000e) (w 0x17e077808702a6 0x482057c23d0345 0x2d9c3ec40e18572 0x17c62785a301c2))) (q (q (w 0xa40228087026a 0xfbc41e80070aea 0x542014c45d08ae 0x243c1ab833d0082) (w 0x18640148605084e 0x2ffc41a40298aea 0xd5c2ae85f3008b 0x17ec3028429084e)) (q (w 0x117401487a70c32 0xe541b9804480bf 0xd642d2815d004e 0xa43d380070aea) (w 0x374022408788ba 0x1e9c1ac8619010e 0x1d72043c45d0052 0xd6401584b317ae)))))) (q (q (q (q (q (w 0x115c1f7883d000e 0x572015c45d0052 0x128c4f580b5099e 0x1c2ba8bd70eba) (w 0x17c01480e10fb2 0x313c22b83ef107a 0x21c22e81350056 0xac48380448057)) (q (w 0xae22e80290f4e 0x17fc3228357189d 0xdcc1ee8834808b 0x3ac422405f86ca) (w 0x11c41a80c718fa 0xd6402f83950dfa 0xa43d380070aea 0x17e22e84571046))) (q (q (w 0x16cc25f898704f9 0x1c040b58c59173a 0x1822043c7a7106a 0x1f2403c834304a6) (w 0x141c1ad88a70dfa 0x2b8c02f8045010e 0x115c41185750c32 0x116015802908ba)) (q (w 0x17e2d281570a49 0x5ac1ee8c81032d 0x189409a88350e02 0x1e9c003804517aa) (w 0xd642ba845d0052 0x2dc06d875c808b 0x194423d89eb011a 0x17ec290859712ca)))) (q (q (q (w 0x15d41ac86190bf2 0x11441f86330056 0x117422b83ef107a 0x20d4380833e810f) (w 0x5ec66540b58f4e 0x192405881d30e4e 0x259423d826313d6 0x1f242cb8c4f00f2)) (q (w 0x241c1ad80dd0be6 0x20fc04380b50a0e 0xa4015805f008a 0x2b8c41183ef107a) (w 0x115c2ba83590c32 0xae2a5802988ba 0x5ac0cb8c810a75 0x17e2ab833e808b))) (q (q (w 0x114426803710a5 0xa4003857506b2 0xe2460640458006 0x206c38981550d46) (w 0x1e740618a511002 0x120c2bc87ab0f66 0xa421784c1008a 0x15d400380030a36)) (q (w 0x1c4c31e404586b2 0x55464384c70712 0x30c40080c707da 0x120c2bc87ab0f3a) (w 0x154260851b085e 0x213401b40878006 0x11402a80870aae 0xa4003857506b2))))) (q (q (q (q (w 0x11cc42940458006 0x9ec26085331712 0x17942ef85e7089a 0x2ee429085970b16) (w 0x1142f385e50a02 0xa42ba83590c32 0x13c41c440458006 0x9ec2f48b3b089a)) (q (w 0x5ac3d64055973a 0x165c02a8037109a 0x214c5ff804a80ab 0x149402a87b3006a) (w 0x15d41ac8045026a 0xd60018029000e 0x1b3c639820315b9 0x10bc01a89070066))) (q (q (w 0xd601580070aea 0x2afc2e983f5003d 0xd642d08a7511aa 0x64a00fc45d0aea) (w 0x17b441740458bf2 0x20a4418800d003e 0x1c22b80350097 0x12a01ac02b0a36)) (q (w 0xac28d800708ae 0x23423d8c38800f 0xd6408084f70186 0xae01480070996) (w 0x27aa020c4270081 0xa4464808d1372 0x243c0a88041026a 0xd5c01a833d0aea)))) (q (q (q (w 0x1e00386190056 0x2192015c67f0e55 0x132c41640358486 0x1c22e883b08ae) (w 0x31cc428404b88c2 0x112a02ac16302d6 0x13dc23d89eb0832 0x12c6138767016e)) (q (w 0x117441d8457105a 0x20ec0808461000e 0x12e230800708ba 0x18644f582690cc5) (w 0x28044a286ca810f 0x181404389470806 0x16844ec85210bfe 0x1864571804b10c6))) (q (q (w 0x1184003857506b2 0x1d9c00f80348097 0x20ec4a384b50806 0x1184003882d08ba) (w 0x337a00fc47b08ae 0x11bc1a740358b2e 0x21e18780f30cf2 0x2d643284c91591)) (q (w 0x169401a87e3010e 0x272c48785250bfe 0x15d41ac8ae317aa 0x115c416845d1076) (w 0x1c00f886308f6 0x2d201ac04b08c2 0xb84686408788f6 0x17743aa85f90bfe))))))) (q (q (q (q (q (q (w 0x18642d281e50a42 0x12c01a808706b2 0x117441d8457105a 0xd62ba8461000e) (w 0x2d62518b1b0ecd 0x1ec4120810d0191 0x42c04d80af0346 0x26e41d8767097a)) (q (w 0x1fcc2e089230cf9 0x2d404d84b30202 0x2b8c0438035061e 0x115c416845d1076) (w 0x1c00f847b0096 0xeec451401f88c2 0x20ec217847b003e 0x1184003882d08ba))) (q (q (w 0xd5c03c401f88ae 0xd6430c89eb1872 0x5540254035803e 0x1e6003842f1146) (w 0x218c55f80d310c9 0x20ec21788a300f2 0x1184003882d08ba 0x1e609a801f08ae)) (q (w 0x68c0208d2113d5 0x1c00f845d1076 0x8f40a9804b08c2 0xa34196404180f2) (w 0x214463d81e506fe 0x1043d8815d07aa 0x1184003804b00f2 0x3cc49888648083)))) (q (q (q (w 0x17cc1ca8365157a 0xd42fd84190806 0x56401389eb1872 0x1e40208005005a) (w 0x20ec2ba835915c6 0x1184003882d08ba 0x20ea013c01f08ae 0x117423080070202)) (q (w 0x9c4878c391536 0x1e00f83590aea 0x126a00fc2b90849 0x1cf2013c0c314fe) (w 0xf5c1cd402d971e 0x10617b8320806b 0xd43ce887f01f5 0x1e9c64e845d0f4e))) (q (q (w 0x130c310403588ba 0x1e622e85108097 0x1e7c03c85ed0f39 0x3642d740798f5a) (w 0x1ecc01a87a50446 0x1eb4209403580f2 0x1e7422e87a70f3e 0x16ac01a87b50906)) (q (w 0x1e622c87a6806b 0x29c4e285e90329 0x26e08281fa810f 0xbaa057c97d04e5) (w 0x102c2d388ef0b62 0x36431f8705016b 0x2782064c6270eda 0x10ac2738901019e))))) (q (q (q (q (w 0xe0c3d980c9094a 0x1eb420987b50c4e 0x1e4241879d0f3e 0x326046827280f3) (w 0x512067c1e30909 0x198206dc0a1162e 0xd743d240dd85d2 0x131c14b40e180f2)) (q (w 0x1832075c3d710e6 0x3843d384870906 0x1e8c03c87a507ae 0x28543d14079806a) (w 0xd603c874f006a 0x76c15284ab0ac1 0x16ec4f087510a12 0x1a2452086110f5e))) (q (q (w 0x23b203cc4e30c4e 0x3dc07140e18956 0x91c46480c304ba 0xc05d886481df) (w 0x116441880731042 0x2ec22e891081e7 0x10bc039809c81f7 0x43618b800c820f)) (q (w 0x34541548c611005 0x872090c8a50e12 0x12bc50782c918c2 0x3ec08681070006) (w 0x10c2092c45901e6 0xc24048809f16de 0x2234077881b060a 0x4841238613009a)))) (q (q (q (w 0xc10581250e12 0x3ec083810d0d2e 0x192c28d845901e6 0x21dc04e40ef862e) (w 0x2442077c45901de 0x117422c80ef0176 0x4c4096827281df 0x3ee631881081e7)) (q (w 0xf9a083c3051119 0x4361c085b509b2 0x2552090c4871311 0x1cc418412582c6) (w 0x45c37641459042 0x25d20abc2fd029b 0x5660c183e908f6 0x45c06180a30149))) (q (q (w 0x20c20aec4631046 0x1e04003847502b2 0x57423188230002 0x6dc67c81d282b3) (w 0x190c2d385a90dee 0x1e0432f86610c82 0x56401a85810c16 0x141420f87be82f7)) (q (w 0xd42c0815d00a2 0xaa4231882302b2 0x2cb4601894e82bb 0x16042ff86410a3e) (w 0x6945c941938b42 0x335c4a784430bf2 0x16842c083cb078e 0x65e43c8504832b)))))) (q (q (q (q (q (w 0x208c0cb86350c45 0x12940db419d9022 0x6540ce875b1122 0x160423181931582) (w 0x5742308159006a 0x19742fb81968327 0x1604305878105ae 0x11844088159006a)) (q (w 0x2824391419582ba 0x1efc16c87c7005e 0x196443c80510a0a 0x12dc25281b7032a) (w 0x20440ac80350b02 0xbe0c9815d08c2 0x18d441888790f89 0x1604017875b0327))) (q (q (w 0x118c4118159006a 0xbe230881102ba 0x56401a85810325 0x118c41184611022) (w 0x318c174415982ba 0xbc0bd81590eb6 0xbe24f84611022 0x20c456086311179)) (q (w 0x56607787d70732 0x5640aec4af0af9 0x5ee25f80ef0fae 0x176404385c50d95) (w 0x1d6c2028325042a 0x1f5c3c084af05ce 0x64e15485a101de 0x28c40cac2151239)))) (q (q (q (w 0x20c42d080ef0fae 0x12fc0ac41978732 0x65c0db840d09fe 0x20440c98ac10c82) (w 0xbc41684ed0052 0x10340bd84fe8053 0x52408141598052 0x190c0ac81b71462)) (q (w 0x1f5c3c08ac10c82 0x57401485a101de 0xa607787d70052 0x1f5c01480f5178d) (w 0xa61cc883101de 0x6542ec85b30cdd 0x1d6c20280f90606 0x280425782e70c62))) (q (q (w 0x16844188029119a 0xa607787d70732 0xe8c02082650501 0x464478804b0dd2) (w 0x3441840418c66 0x3e60d980348097 0x40e308836f04dd 0x4662f8860704dd)) (q (w 0xd20a4c23d0069 0x8b419a415182a2 0x57630083d682b3 0x1c1c385855900cd) (w 0x64e265881282f7 0xd20cac82b1039 0x6bc01a41978b02 0x6964858034833b))))) (q (q (q (q (w 0x13a42e385ff140d 0x15ac1e48c4f035f 0x1e0c56389d10716 0x153a0d9c5bb0522) (w 0xc442ff84530086 0xdf45818a07110a 0x10e31285bb09d2 0xa44021854d189d)) (q (w 0x10e3c185bb0366 0x10c25f80f11045 0x6846278645140e 0x3c63c1854d158e) (w 0xfcc50181631739 0x16ec0788b03097e 0x2c0c27580431046 0x189407886790c8a))) (q (q (w 0x12b2078c0430b76 0xbc4646827d06ca 0x18942dd86f5008a 0x19e447489d2808b) (w 0x6ce09e85fc8343 0xec20dbc0071065 0x178c4d38cb307ca 0x77e0128826838b)) (q (w 0x24320f2c1171101 0xfc39b41ef820a 0x13720fdc7390e8a 0x22c2101c5990782) (w 0x1164393420b8c26 0xd0422e82dc8427 0x88423187908443 0xd2110c4590682)))) (q (q (q (w 0x1c6c36885051486 0x16cc2e5861f111e 0x88439381c90ba6 0x1dcc01287250afe) (w 0x1c2c38383410176 0xf341e583a50816 0x24dc000422386c6 0x2aac06d81bc8457)) (q (w 0x1dcc08b8a511176 0x784281812f069a 0x294455540db806a 0x10f4074848701ea) (w 0x27f405e80a30552 0x8ac01a858301b6 0xb2c56f801703c2 0x18b42818b1d0f0a))) (q (q (w 0xcdc3818a870e4a 0x1c1c1a0806b0692 0xd8c1e783cb0772 0x8843938223100e) (w 0xd240ae40bd8e16 0x2f438582210e4e 0x15444d5862c817b 0x6f622b872281b7)) (q (w 0xdc38d4223817a 0x2f411187030006 0x1e42111c2210e4e 0x2f41a0822308c2) (w 0x10f4051861a817b 0x10f415480c88447 0x10f2064c4871326 0x4c424380c90146)))))))) (q (q (q (q (q (q (w 0x2f409987948193 0x88c06441318682 0xd243858131090e 0x2f4110872700d6) (w 0x2f41a08ae30682 0x2f629a8af880d7 0x1c6c05e89af0425 0xc4c68b40bd8ee6)) (q (w 0x187c53a83a9076e 0x1c9a064c1cf0392 0x32439080d308c6 0x1cc3c8806f0efa) (w 0x1dcc05e87230e86 0x174015406f8e36 0x2f622b87428057 0x1df405e80bb0f21))) (q (q (w 0x205ec06f0e36 0xaa064c53517f6 0x8f42c181ad008e 0xf5c29a80c9006a) (w 0x1c1c097812d017a 0x3bc393806b0e3e 0x1fca015c71b00de 0xeb41d9800308c2)) (q (w 0x6f438d802b074e 0x2f62c1803480df 0x28c22c89b50e4d 0x1bc3ba870b0193) (w 0xecc1d383ad0e36 0x318c38541318056 0x7261eb880a837b 0xaa0e7c3d70d2d)))) (q (q (q (w 0x1d3416a402b8026 0x88627184e08427 0x28ca0e3c36b038d 0xc4444e41338266) (w 0x8ae58487708447 0x27ca118c00708e9 0x3fc3cb423d8b0e 0x16603580588487)) (q (w 0x245a089c11307ad 0xce429f42498b12 0x99619c861484c7 0x432134c553142d) (w 0x140c45d410d86ce 0x8ce11980348503 0xd20a5c14b0069 0x15dc01a423b8476))) (q (q (w 0xa362b580348513 0xd2142c2850069 0x8fc01a427f84fe 0x8a61148034847f) (w 0xd202ec05d0069 0x15c01a405380a6 0x53e0a7803480af 0xd20bac1750069)) (q (w 0x5e401a417782ee 0x54e0a9803482f3 0xd202dc05b0069 0x14401a419f833e) (w 0x6ae0d5803480a3 0x24e201ac1ad0069 0x60c14741ad8306 0x60e0c18286851f))))) (q (q (q (q (w 0x22426e8af50879 0x1fdc38842878aa6 0x18241d782451226 0x1c84313863f03b6) (w 0x4c430883470a96 0xeb41d98775068a 0x1c6c01583a700de 0x1b8c37c8b6083b7)) (q (w 0xc8214bc2fd01fe 0x1c82150c3230df2 0x3bc03c8711052e 0xcdc38181db0e4e) (w 0xeb41d987750262 0x1bc38d802b074e 0xd1c035820a80df 0x2912037c06f0e36))) (q (q (w 0x544293407988fe 0xb0462741318c36 0x1c0c00384590e16 0xecc1d3806f066e) (w 0x116c40341db875a 0x13ec1fd8d2e8417 0xeb41d98459189e 0x1ac1a180bd074e)) (q (w 0x2f402e839e855f 0xabc2438aea858b 0x313c162872b022a 0xd0c037806b08b2) (w 0xabe1d683b3074e 0xb26272816f0a6d 0xb362ac80070e0d 0x4c20d6c2090359)))) (q (q (q (w 0x259439041318512 0x36c15742098dfa 0xd0c2a240db888a 0x1c841a385bb0f0e) (w 0x3260648aea85ab 0xb5e146862905a9 0x2eba16ac28d05a9 0x92e12d824b0bd2)) (q (w 0x1c8c0378703006d 0x96e22e87270192 0x25b425c81b510d5 0x1c543f780910d1e) (w 0xae40138a7f05a2 0xb5631282d4836b 0x2ec388825b0379 0xfc4cf8726837b))) (q (q (w 0x96c38580c90e46 0x3240de88068193 0x45c3a583688193 0x34c39088f300a2) (w 0x1c9c05d857f0e22 0x1bc381833708c6 0x201c51d80c90bea 0x6f41058722837b)) (q (w 0x2565498094837b 0x9f412681ff0389 0x70c17f41c584f2 0x4820e1c4fb07b6) (w 0x3cc294808d0b2e 0x186c0ed81f1025a 0xd1c0358001051e 0x5c222862b0192)))))) (q (q (q (q (q (w 0x1bc22c872709ea 0x21aa00bcaeb037a 0x3ce140812912da 0x3cc392846505ad) (w 0x2ab408b80c30126 0x9fc38380db0e22 0x1c0c19b80170262 0x32402c834700d6)) (q (w 0x6f422c872715d6 0x24c079401780de 0x1cac38881150186 0x6ac392805d0292) (w 0x2a1c096812f033a 0x36c55682af017a 0x111419b87070002 0x1c9c57580c900b2))) (q (q (w 0x5c03781bd08b2 0x4860e184f681b7 0x4ec3de82a9022e 0x5c06d861b03b6) (w 0x1c9c02c8aeb09ea 0x1bc064833708b2 0x1c941a18208802f 0x14842ab812d0b2e)) (q (w 0x1ac30d81310a4e 0x19c2a880c9068e 0x6f401f8727090e 0x16603780170e46) (w 0x2efc06dc2d50e41 0x1c1c0bd85530e4a 0x19c01f872700b2 0x5c39181bd085e)))) (q (q (q (w 0x5c43b872280b3 0x154c392812d81b6 0x16438581bd059a 0x4c61318838825f) (w 0x3242a1801b0189 0xf0c13280c48277 0x1b4c098813b0596 0xcdc37486b70d5a)) (q (w 0x14e402c80c90e06 0x43431982030a06 0x1bc097812d0e4a 0x4360de80170e46) (w 0x43421084d30895 0x1c8a086c0170e46 0x1cca098c017171e 0x117439381150406))) (q (q (w 0x11341b282c50e56 0x1c0c2f185e9049e 0x4c402c870b00d6 0x6f4037812d0e4a) (w 0x22209dc0170e46 0x45406188f104ca 0xb1422e872b0e4e 0x1c0c19b836506ce)) (q (w 0x16438580c900d6 0x9ec0b781cd0262 0x4bc09687250276 0x1ae00b872300de) (w 0xf9410188a904d1 0x1ac4eb8b27089e 0x4340988703066e 0x1bc097812d0e4a))))) (q (q (q (w 0x1ae0de80170e46 0x2114044cb5304f9 0x4560b58a43021b 0x16ec31285690de9) (w 0x1ac1a381150e4a 0x71208ac0170e46 0x18cc17e8cb30632 0x17c3c98724825b)) (q (w 0x5c39181150e42 0xaea098c06b037a 0x1c9400b87230ad2 0x125c0678a888277) (w 0x16641e089650fc2 0x4ac53240cf8c66 0x166c36a81390da6 0x13640678c370d6e))) (q (w 0xc1c09d863914ce 0x17c09681310616 0x4bc03581150e42 0x1bc0648703066e) (w 0x1640de80170e46 0x16438580070e0e 0x2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874047126208553),(1,139102516093015),(3,1876181),(5,119860593524869),(6,140202094542912),(8,119860593524871),(10,119860593524883),(11,9798992004),(14,468412297619251205),(15,563009331411722260),(17,4612100396325907300372),(18,2040039),(19,1842008535035355168),(20,1139536614907363414),(21,89619191332988),(22,477438191860375628),(23,139104932773974),(24,139102516387892),(25,139649050722388),(26,8560081975006121230376),(27,68726591070295),(31,123703179010133),(32,314474552821496182661750202385),(33,9408879932265526206560),(34,1148545463832264791),(36,130302598029444),(37,117656200593472),(38,1139536064412590180),(40,136901613223976),(41,79723788034088),(42,9408956496201593987111),(43,9195020328),(44,80273342496853),(45,9195003944),(46,9731907624),(48,572025876515299369),(50,9408956492909435781240),(51,66527433515093),(52,136353871233108),(54,1116978477548609557),(56,4422080338314117699579800034803847),(57,16979255381),(59,846777896021688352),(60,68725987041312),(61,252559717614711136174987091972),(62,7637744768020833730696),(65,1134986279256858665),(67,9335083872345307652125),(68,140195182403622),(69,98531217871284160153518086),(74,314473646126955815360006520848),(76,1144019866924884055),(77,170158797841039025614715523517748735393857),(78,8301998720050741059670),(82,16710811732),(84,46733271146501),(85,572024229395554336),(86,86321663205428),(87,604171565252566992884712636468),(88,117107988783156),(89,86321663090740),(90,77078356178969067452121245),(91,117108525670452),(92,117107988668468),(93,2040001),(94,1908776),(95,869299194304897169),(100,80273342496821),(101,139103590383803),(102,477415648314859524),(104,8486511185232728072233),(105,69825498636353),(107,309517049491786097645614063637),(108,140204712845519),(109,8523053361275547402280),(110,1139540462862049332),(111,1148555359436914878),(112,139103322087612),(113,37480611406061045452939292),(115,981897982156210240),(117,4464548964485428846632),(118,68725651152941),(119,16980385985),(120,1148544913606451296),(121,170161290143531123540902929677075100090372),(124,8560118009300698333224),(125,963886874261725237),(129,9334921797192131969076),(131,483381),(134,9408339433781197086758),(135,869298092913451057),(137,66526561099861),(140,1022420481855356980),(142,138552828133500),(144,37782510945674915326951456),(146,1368117),(147,262474421304676022566395363332),(148,3837386693622905561120),(153,139103590424764),(159,3837377684775725506565),(162,1144053407936053374),(163,10773348923201055662084),(164,12953460776),(165,95118829191208),(166,103910358917182),(167,90718635196456),(168,125905154768936),(169,125905155432488),(170,68723839246372),(171,103912372445249),(172,869298094524981408),(173,17613609744134317460637572168098660356),(174,53332153114692),(175,12396648917279309037584),(176,490947339595644932),(179,5704589317),(182,9334921797191058325556),(185,459414994304696340),(186,96218475716648),(187,127005338427432),(188,127004801294376),(190,1148544913673560226),(191,60480119693353),(192,126455515504774),(193,105565531840553),(194,36574064813484140019458089),(195,4685936921013477875753),(197,140204176105638),(201,1008922871139590228),(202,1144050659156983928),(203,16712015912),(205,8781695140107338227888),(207,101716034101288),(208,631424986976139923055492735008),(209,15369609392),(210,869295894293446696),(211,9408979005958091751510),(212,2150098844208105591415719610859524),(213,8560118009300832780328),(214,105014568730665),(215,1148545463832207567),(216,116556286443604),(217,37782916828106973918961705),(218,20771337532985029777001431222964264992),(219,123159597318240),(220,139104933036216),(221,2150158271677774314969489882955825),(223,572024229395554366),(224,307041168638452088749129302044),(225,309514329777766464941046857760),(227,1139537163924963430),(228,68177841807427),(229,139654620708951),(231,68177841971287),(232,4362584112),(233,102266259734690),(238,468429893160804397),(239,136903559790678),(242,123155771826209),(243,631425893670504636228209975458),(244,631425288912419899384035377314),(245,563003285440004149),(246,53332153114644),(247,123154966519841),(248,106115556941876),(252,64987585093062865529241641),(253,9150598488138068394000),(257,4612235524109293625421),(258,1139536064413335652),(259,127008962699471),(264,262474420603587150627922395140),(265,671110017394835484),(270,237588),(272,1148541615004549206),(273,1148524020469530799),(274,9408947493955041632418),(275,47833453944865),(276,11879702568),(277,9408979023550479794228),(279,168797668231356120405593561662920270807068),(280,1148557008569647156),(281,11879686184),(282,572025876515348512),(285,106114751537192),(286,4021840609816753848364),(287,11879456808),(289,532528),(292,33551455035463848864268334),(293,2109620688964945342835172097466404),(296,12550823988),(297,12013690932),(298,74357940935334443680751763),(299,8781713155606768705588),(307,9002857885867223318580),(309,846777896022474804),(310,9002839868169239298100),(311,9002857885867223187508),(312,106115557072948),(313,9002857882567748780084),(314,1135037413527888044),(319,106115287646248),(320,544992186538917895),(321,68725987008541),(322,136902151184424),(323,760208340902513771027316615550185953945097195584590512134),(324,15638241320),(325,136352328261685),(326,15638257704),(328,140203706245335),(330,9371959417022582866041),(331,69826102444097),(333,53330676514864),(334,6510272550),(336,477417848747573280),(338,74357940935341591244529842),(339,22542136090629),(342,14905446628854698606621),(344,55529364168745),(352,563008234047840322),(355,9335047910077265846336),(356,468430992672464943),(359,869298643609600157),(360,29139809861637),(361,103916399468596),(365,262474421304599456974683562005),(367,8301998720048258031644),(369,468430990793490473),(370,851275997957562420),(372,139100905775156),(374,7084410015748688412725),(378,1783483730917580844),(384,314474552821442132317919584288),(394,1139536612759453748),(398,20605184127606240271214904322329788444),(403,9150598488138068787264),(404,129757741850800),(405,68010121097625910757654649),(424,1459212463857246212),(425,1459221259950268420),(426,1099005318040682629),(427,134155788370125),(429,134155922612429),(432,14942159959822279352341),(437,1139537163924217958),(438,98531513050719486512644174),(439,139101174472756),(440,981902929958592674),(442,116556621840449),(444,9408839394919600980130),(451,119687567288493311418531906),(454,563017030140862524),(469,8486515701484524347494),(472,4095636594410358423596),(474,869299194036617249),(478,53332622811168),(479,4021840612566875078672),(488,954848891298914397),(491,8322211925),(494,66527366266921),(501,140203236532443),(502,57731273441367),(503,1139533865389334624),(504,2068969203677620443952951140073476),(507,9150598488138068492316),(512,1135026966690889852),(521,572015433302425665),(534,138555176222816),(536,4464575992128224919558),(541,563003285440143392),(544,9408911461862038323398),(547,56631359103017),(548,9371981942711529709673),(552,9298230997419579539660),(554,117661972291668),(563,779210707002597512),(566,6375858196),(568,1139533865390080096),(572,9039904516195933970589),(574,563003285440184340),(576,123709420404822),(582,77078356097894921062064160),(588,8486529217774857560160),(591,136903559659584),(595,959370087072161844),(596,1139528367697264668),(604,14905446628855839596585),(608,6510305367),(614,56631627472937),(622,544994935452770372),(634,6510256157),(638,138554371768461),(644,15436906723),(646,51682885386247),(647,1837513183423201296),(652,127008962355252),(653,67),(654,8523620444),(658,1062977070777794724),(663,105007722922001),(668,4686036001857030864941),(670,136897251409984),(672,139654687866976),(676,1071984270166769830),(677,1040481),(678,1148544912331382946),(689,6510092348),(690,68723839246356),(694,130857387614374),(695,64685353340895792359702593),(696,414377898989232148),(701,140203236532400),(706,563003285440168001),(711,17614360195766439160938313898084442116),(712,2150190453584585937947240675246101),(719,17281667831034415822194456043303616518),(726,1139548160047816861),(728,9408965512754483560623),(731,1648378493358686257),(732,1648386740299874350),(734,262463237744544753136515039236),(739,9408884439714182652111),(743,11073454133),(758,68726590816321),(762,16712114228),(775,563000536660975669),(776,16980549684),(779,16443416628),(781,16443547700),(782,1139548159443443764),(791,8265105201110352314453),(797,8523726907),(806,105561505751093),(816,139104060407996),(818,6510272582),(820,9408979022453518377122),(825,12684009508),(830,140203706269886),(833,8275532635339926829490472726577196),(834,1040422),(835,1769950938648330244),(836,1148557009711014095),(837,4362313748),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,9408978994413287260212),(842,19948751844240868136501252),(844,7896071240446439505981),(845,3911101603527679868948),(847,468400752277233669),(848,58830852235300),(849,207993875794555023565875363844),(850,68725181653069),(851,562985691106353184),(852,68726725238869),(853,7181320242),(855,140203236311206),(860,1783483730447679532),(861,846777894210412596),(862,1819512527466643500),(863,1842030525603495980),(864,292763115253374996),(865,869298094524833937),(867,1139528367697559616),(868,125351507066948),(869,1139514621251829812),(870,17047216301),(872,563003285440045109),(875,1787975785739788320),(876,2662693),(877,1022420481855488052),(878,2679109),(879,436900846203625504),(880,3252551),(888,3318097),(889,136353737015382),(893,1148557008704159797),(894,140203236565190),(895,563003286044188704),(900,1148557007965921332),(908,68725986951197),(920,9335151500565344010402),(922,869298640253255708),(933,68723839295520),(936,77078356160953570572337314),(938,140203303493808),(945,869298643609600052),(951,140200686117036),(956,9408708773485896532020),(957,1139548159443738676),(964,1148557008569606196),(966,7181320245),(967,139102919041076),(973,3557031941),(976,532533),(983,9408979010356273111092),(993,9002857885865813893172),(995,1139511871331786804),(998,139103723774005),(1001,8389042205),(1013,563000534513369133),(1017,1117012568181407864),(1020,68725986992195),(1021,631418941572175005021635248169),(1023,3557031965),(1024,262149),(1025,4026966036),(1031,7822284264151601283133),(1037,6912925703),(1056,1035953266741813289),(1058,56631157776425),(1063,454896551270432809),(1070,4161232934),(1072,6509895697),(1078,463924093772251215),(1080,8523849822),(1081,6308946005),(1082,68726255427661),(1083,1040471),(1084,5704745013),(1085,9408708775685859410080),(1086,5704687648),(1087,8523849825),(1091,1007678),(1092,1040478),(1093,6308945971),(1094,507957),(1097,572013781887393833),(1098,8523538517),(1100,9408979023550479835298),(1101,9150598491985956544632),(1106,1148557009576755388),(1107,140203236565127),(1111,539061437393782748522743209248337298997254),(1115,6509797396),(1123,463926289976598566),(1124,3557064724),(1126,139103590645948),(1127,4362461216),(1128,76473634987712128990503090),(1129,262470492037476332793191841836),(1137,7896071221203576725568),(1141,58337681351883070110957725),(1143,139101979771037),(1144,563003284902903825),(1145,1148554810553598136),(1149,574473094822490829554969542788),(1151,563003286044024861),(1153,382843355748802580),(1154,136353737015392),(1155,127008962683044),(1160,1139547059529613432),(1161,1148555360443310255),(1166,69823350833184),(1167,68725584339012),(1168,1139533859148005463),(1173,4026966052),(1178,4161183782),(1181,14647012054642926436356),(1183,3837377660034230853670),(1184,14647012054642926526482),(1185,486445391383175204),(1188,69827377725500),(1192,8117414155484147056661),(1193,62870636653085369849487502),(1194,434214),(1195,4612140932571314167849),(1196,391859351230611484),(1198,130857454665901),(1199,130300517498972),(1203,604184865318429912086009036892),(1204,68725181521973),(1206,1787965337157812228),(1207,414377898519330836),(1209,9298230997419579277484),(1210,69825498677313),(1211,68726725247014),(1212,2751725585),(1216,5704687652),(1218,495453140528119846),(1221,563007134804615245),(1223,563017027993190445),(1224,68725651431484),(1225,563003285440069692),(1226,12886466733),(1227,1139538264443338916),(1228,1071986469257322701),(1231,6510256181),(1234,105563586043937),(1239,6510092308),(1242,794644),(1244,14831853655),(1245,532518),(1252,4362510374),(1257,130857454641328),(1264,9408979023552426016954),(1269,1031445275242807444),(1272,68009198625294443101831325),(1275,9076870067985173766183),(1283,140204511650014),(1285,130857253478576),(1290,696349),(1292,140204511649887),(1293,118780872928278789386240038),(1299,32040223973969267557703684),(1300,38085258972469627065827366),(1303,8389140509),(1313,60480052568105),(1315,8523669545),(1316,631419546145666184945985667229),(1320,3837386691975785865248),(1321,507923),(1324,1148557008100319422),(1325,53332421550112),(1329,307041168527758110209454997532),(1333,9408974512256620175567),(1337,1823994134915096582),(1338,140204712829133),(1339,8523227183),(1340,3355779079),(1342,252559717614711136174987067396),(1343,2751725575),(1346,563003285440167968),(1349,14647097636781151133702),(1350,8389484636),(1351,53881573187643),(1352,68725651284027),(1354,50583239294995),(1357,1220640),(1358,50583239565331),(1359,56629211316271),(1361,2150190453584585924434242635448324),(1364,140203236540631),(1373,3099395315889445421062),(1375,140204712960220),(1379,1148544911525945506),(1383,9408974506756511072358),(1390,1148545463832150192),(1394,6510313559),(1395,139652271947872),(1396,1008892084881104917),(1398,130857387729111),(1400,46732801286149),(1409,140203236507838),(1413,1148557007496159389),(1416,563000535318634528),(1417,69827377872958),(1418,712771),(1419,1824004582758588422),(1420,335889),(1421,6509994013),(1423,140202632265903),(1425,122602056712224),(1429,1148545463832297679),(1432,140202833731774),(1434,6308945939),(1436,15089828512195668254741),(1437,68726725247027),(1443,1040437),(1444,8302034753246813757597),(1447,53330676531248),(1448,6510092336),(1451,9372080965826292457557),(1455,140202632142911),(1456,8523358268),(1465,139654687866964),(1466,1040434),(1468,8523358261),(1469,140204712960188),(1475,436884902144081949),(1478,53330676531260),(1484,140204511649982),(1486,6308945958),(1490,5839167558),(1491,1148545463832068262),(1493,139652406165588),(1494,1116968032187777040),(1496,252559716987521837668862312452),(1497,6308945982),(1499,434205),(1502,6510272597),(1503,69825498636373),(1504,563003285574426689),(1511,140203236565207),(1513,1148557009576632508),(1517,140204712976574),(1519,572025879535558743),(1521,77078319204407881946759340),(1525,16912310364),(1528,139101979811997),(1530,544994935452770340),(1531,53332622876701),(1532,2535563671855448907461402672087084),(1533,55528894308372),(1535,6912647209),(1539,1148555359906750654),(1542,5839044627),(1543,123709958095008),(1544,4094124070),(1545,57181517258799),(1548,311315),(1549,563017029335531597),(1555,68725987065885),(1557,9408979015856448610466),(1558,9408974493560760926310),(1561,8523726910),(1568,274853519207743932435632537604),(1574,136905774579814),(1575,1008926177124515936),(1576,139104194724045),(1581,1564725),(1584,116558701961237),(1585,5704785973),(1587,532500),(1588,119687567288493311217205314),(1593,140203236565158),(1596,56629010014249),(1598,6912720937),(1603,5838544903),(1610,1368126),(1612,29140413980717),(1614,6510272577),(1615,2398355985748044619813),(1617,121502545199169),(1625,69827176546369),(1629,110016861721360227189096492),(1635,747666814557536356),(1636,1819512527936544812),(1637,9076843046387410395302),(1638,9408974510600371904551),(1639,12027628455864977121286),(1642,563009332753956893),(1648,47834259169287),(1655,20605184107795874617124120365495451668),(1656,1368129),(1662,46733606690845),(1669,9335151509363719110844),(1670,1148555360443547701),(1672,6912745513),(1684,136351857418281),(1686,1122336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e0a480bd01f1 0x27c062801b04bd 0x1ae54a868e8037 0x3e2037c27f0659) (w 0x8a40e940cf8466 0xec04041158466 0x14cc4aa403b810a 0x1152040c5e5089a)) (q (w 0x224c0c34085807e 0x4b607887d88257 0x20ec2ac86fd1065 0x5e42a4412f804a) (w 0xc34619413186f6 0x5ee11f81ee8277 0x61e22683df0895 0x86c25c8cc910b9))) (q (q (w 0x65e0cb88f2833b 0x6f62cd81410a2d 0x178428b82590ca9 0x10c41a41c58bca) (w 0x1262021c83f0fb2 0x189c44c41cd800e 0x7be22b881283b7 0x1d7407b80c315d2)) (q (w 0x504419420983e2 0x2ffc18282891546 0x13a4627888d13a6 0x244c2e18b1f0c8a) (w 0xb3c0fa822d0622 0x24ac048809f0eba 0x82440182470fa6 0x1e0c41b87f10552)))) (q (q (q (w 0x189c0788835107a 0xb0c2e7803483eb 0x2440238aa3017a 0x3d406180c7060a) (w 0x5240b181fd0662 0x2ffc4aa801b05e2 0x91c41b87f1111a 0x1da104c0f1106a)) (q (w 0x1de43b780f50296 0x1e0c0a4827f00de 0x200453f868680ef 0x16e4198871701ea) (w 0x80412782f1044a 0x9ec13e85b307c2 0x8060b583dd02fe 0x1e0c3f8820900ee))) (q (q (w 0x1de31380f1106a 0x16c20fac83d03ea 0x2f4c32d86cb078e 0x826308863f0b4e) (w 0x296414f80cb0a11 0x281c3d789e111a2 0x18441048c4f09ce 0x189c06c863f0f06)) (q (w 0x342065c83d07de 0xfbc2738a59140e 0x21c41940d18c7e 0x204c05386c1027a) (w 0x3640688c4f14ea 0xac4419408787de 0x1d7447785ad0552 0x32c0688c4f010e))))) (q (q (q (q (w 0xfbc06c863f0fb2 0x11e43a84087907a 0x189c27384a513c2 0x39c2e182908197) (w 0x36431382090d96 0x29c2b840d183b6 0x11ec250820b8faa 0x2afc16387530552)) (q (w 0x2dec06881db01b2 0x39c53a820a8453 0x1d4c154847b0452 0x76c06c8abf058e) (w 0xaa068cb7b01a2 0x1982015c009001e 0xa4407385a703ce 0x36431385bb051a))) (q (q (w 0x29c244896e83b7 0x5fc40b41e7827a 0x198414689988417 0x169c3a982ed03ce) (w 0x76c154884e8453 0x91c11484b711de 0x2f6c3ed87d5132a 0x189c1048a750b76)) (q (w 0x296462d869283b7 0x52c3b7422989ce 0x2f42dd8130845b 0x74c0a580f88263) (w 0x100201ec175007a 0xac2dd854d0522 0x8ce2ff8aa882eb 0x4742dd8259980e)))) (q (q (q (w 0x68c200425b885e 0x894148867d09d2 0x1002112c6270056 0xa3414889d30eaa) (w 0x97e08e81490b76 0x98e2df81770ad9 0x99614681771995 0x1f52134c16b1309)) (q (w 0x25740f4428f81de 0xabe2dd8add03d3 0x23aa15dcc7d10a5 0xf40d542c5823e) (w 0x440058016807b 0x46202800b802a 0xa340a48add13a6 0x32200ac5bb07d6))) (q (q (w 0x3260098009001e 0x702163c8e30fa9 0xa820e0c3050612 0x1232150c51b05f6) (w 0x82400542cb8512 0x2840798160859b 0x24e48f86a90126 0x7dc13b83bf1675)) (q (w 0x1afc17c83230432 0x2c4427d83db0d06 0x2a443fc84f70876 0x482050c487151a) (w 0x3ce3f483d1101e 0x842090cc9d1021 0xae4353832105e6 0x7de07f82a082c3)))))) (q (q (q (q (q (w 0x21340fb421190b6 0xb3e42682c08433 0x36406580b50015 0x8a05ac6270c7e) (w 0x21f2011c2470fd6 0x121c01140cb822e 0x32405a87e505ab 0x32c05184f50ea6)) (q (w 0x1d7405a883c8197 0x32c3ec8cfd12d2 0x51a065c4590192 0x78428983530db2) (w 0x2a413089030922 0x28c15c860f003e 0x207c05a8758803f 0x1f5406482b9056e))) (q (q (w 0x207c04881608153 0x1e6c05480b504ba 0x45c3ff8759048e 0x1f543f488190192) (w 0x116406588171026 0xfbc00f883c8153 0x1a9426584f2803f 0x7b44368021144e)) (q (w 0x106c3ef811302ba 0x1f642a9811d090e 0xc9c16386c70fae 0x2a43158c630fba) (w 0x1d6408880f28043 0x1e843ea40a98faa 0x2342010c021016b 0x142400584e70f5e)))) (q (q (q (w 0x184406c82310412 0x24c04d40cb8c4e 0xf6c3528b110186 0x52c06740938dfe) (w 0xac06582108137 0xa1c21980c28057 0xbcc5478b4f083a 0x4a428d84f5063a)) (q (w 0x140c08b8a510502 0x121c5f581f6819f 0x7da015c02b0c96 0x2c5c06140f3906e) (w 0xc9417981dd0d7a 0x3ca0a3c51b0642 0x1f92015c0210056 0x1dcc3ec80cb0582))) (q (q (w 0x8428d802b0fbe 0xa0409481468057 0xb2c41280cf0a06 0x45c0338829023a) (w 0x121c0498584819f 0x1fb44118117019e 0xac16388271052 0x2ba015c0670042)) (q (w 0x149429183490c0e 0x116401540938c36 0xfdc34c8cd48057 0x20a40fb40af8c56) (w 0xac1638067019f 0x216c08b82a08057 0x2840794129907a 0xb3c24c414781fe))))) (q (q (q (q (w 0x4a40a3850b0aa6 0x8401580cb0a36 0x2400780588253 0x13d43b440598026) (w 0x164094415d907a 0x1f7c3e882c08253 0x121c4c8847c82c3 0x1f640b087e483bb)) (q (w 0x16401080cb0252 0x154c41240cb88b2 0x1cc1b587890253 0x3ae08980ea82c3) (w 0x12640758129104d 0x28608b80a08227 0x474089850b028d 0x32c015802102c2))) (q (q (w 0xdac1188128828f 0x1a6a094c05900e6 0x28441b882315d2 0x44c28d811d0a16) (w 0xac01081470252 0x3ac3ec40a18196 0x28606580a10fae 0x1fb409485ed0239)) (q (w 0x28401f83271052 0x84315802b0196 0x20640fb87d48043 0x139c00540218042) (w 0x20dc18b80e28057 0x32e01f809c8143 0x17611d805d01f1 0x91c13c858f1369)))) (q (q (q (w 0x4041de802c81d7 0x204c40c81930227 0x139c3228d0c8253 0x5243aa81a30016) (w 0x6020a3c627017a 0x58607c81ab00ae 0x6060a480bd0446 0x3245f882290015)) (q (w 0x126403b80a083c3 0x91c33380d5133e 0xaa40a380a31192 0x28543ae407790f2) (w 0x1de0108077133e 0x3420d878d0d35 0xc5c28d80a300ee 0x116406540778042))) (q (q (w 0x2a8a03bc02100ee 0x207c2a98503037a 0x78440a81fd060a 0x2440a3888d04f6) (w 0x31c061801918c2 0x2f40a487550202 0x205c3f488190042 0x6603b8813048e)) (q (w 0x64050c1291021 0x1d6200cc077102e 0x22343e982f1058a 0xa3c2ed881f0b86) (w 0x2f418b80190822 0x1dc06480210292 0x1bc11681808033 0x48a03bc27f0292))))))) (q (q (q (q (q (q (w 0x25cc2ed8a0b082a 0xdbc3bc87630b86 0x1df2064c27103e2 0x32403b405980b2) (w 0x6405e814904fe 0x272200cc0590042 0x5ec0d0402182c6 0x364148800b13a6)) (q (w 0xa4407340778c7e 0x16ec3f280d903b6 0x16ec010856c8197 0xb5406540218032) (w 0x2f3c01087d90146 0x2292010c01900b2 0x62c00584a5029a 0x33f40b183730952))) (q (q (w 0x314417889350df6 0xf5c08e882317b6 0x32e00c828d0b76 0x32c15c81eb003d) (w 0xd2c457401f8042 0x2a2c372870d0ab6 0x338421b80231672 0x1f5c3f2841b090e)) (q (w 0x1f7c3ec82c70d8e 0x14b4010801f0fa2 0x1034005401f8032 0x281c2ff82af0b8e) (w 0x1ce2010c3eb09c6 0x85411f86790a5e 0x1894208857b055e 0x7c010803f0b76)))) (q (q (q (w 0xc9c02c8019051a 0x18ac146801f0042 0x2a00fc01900b2 0x32e2dd8291035e) (w 0x193c27986311431 0x165c065811d090e 0x17544e98c2b07f6 0x16ec14680f115ba)) (q (w 0x7c00c80590292 0x7e00c801f002a 0x36410482910015 0x4a6128826681cf) (w 0x16ec07382110fc9 0x146c16041478c4a 0x5ee2438beb029b 0x51c31285bb01ce))) (q (q (w 0x51e00c801f00b2 0x11040bb82e50231 0x46614685bb174e 0x51c3ec8cf10ad9) (w 0x1f5a0a3c0190b76 0x6060a383d7019e 0x2cac0e9825501b5 0x186c1ad835504ca)) (q (w 0x199c283851902a2 0x36e098828d0c4a 0x6040bdc64b02f5 0x21cc25f80448303) (w 0x51c14681811046 0x274c06541478032 0x6060a485bb051a 0x3d412f83fb1509))))) (q (q (q (q (w 0x3c43bc822b15ba 0x51c13f8149051a 0x7c00c862500b2 0x62e34482cc828f) (w 0x2ba06dc05901b5 0xc9c0d080f501ca 0x174c2cb803f0c56 0x13f4151829f081a)) (q (w 0x174c08a82751732 0x10344e9895d055e 0x47406d8a6b0016 0xa341f580210316) (w 0x6431280590b76 0x51c00a8147003e 0x24403d401f8032 0x85409281aa80f7))) (q (q (w 0x55409a828b0536 0x1f5403b881f0572 0x204c312862b0302 0x6414685bb003e) (w 0x25542868a7c80ef 0x223425f809f0122 0x2044123804502e6 0x7c3f4852d00ee)) (q (w 0x2d203bc019051a 0x7c00c8077002a 0xb940cf827280ef 0x5dc2f886070232) (w 0x15b41bb8aa90426 0x204c05480d50262 0x604073881f0042 0x189403b828d0b76)))) (q (q (q (w 0x2a600f80590032 0x2be00f88130242 0x9e41578a191115 0x29ac19582fb081a) (w 0x2bc1f580db0316 0x2a4408828d0c4a 0x7c02c801900ee 0x204c5918044815f)) (q (w 0x2b7400a80f507f6 0x1f5413f81490ef2 0x2a4408828d015e 0x7c02c801900ee) (w 0x7e0fb87e48033 0xe3203bca8b0351 0x1ae2054c2b30c6e 0x2be06683050612))) (q (q (w 0x20d205ac2510549 0x472072c83d17b6 0x2f6c4244119834e 0x48600c85591082) (w 0x4845e780d110a5 0x49600c80590aae 0xe1a0a3c3570015 0x1b5c37f843b00f2)) (q (w 0x16f203cc7f90202 0x8240154097812e 0xae3138a5901b2 0x5de2438cbb1325) (w 0x290c26688c71451 0x1dc35c418182d6 0x146c184830514f2 0x3444214077848e)))))) (q (q (q (q (q (w 0x1da0c5c05910b6 0x340c5801915e2 0x1224035407787ae 0x29e40e086bd014e) (w 0x91c578851b0612 0x640c580770526 0x25a035c3d7001a 0x2fec49f82930d42)) (q (w 0x146c03582b1027a 0xbec1eb800d024a 0x1de00c8af105e2 0x6403b81371301) (w 0x1cd405f808280ef 0xac3f284f502ba 0x1641eb800d00ee 0x1de17d801905e2))) (q (q (w 0x10f2041c5bd12a9 0x1e200ec01d0d3e 0x64325848717d6 0x2ef4006407780ee) (w 0x208c5ff802a80f3 0x1641eb883d01ca 0x2e9441140978032 0x20cc0978bcf06ca)) (q (w 0x642ab8559106a 0x39633381f4814f 0x394092c2fb0fb1 0x192c05380671046) (w 0x1de1788077012e 0x2e642bd856903d1 0x32097c4110b76 0x57601f813788b2)))) (q (q (q (w 0x1dc01f82fb026d 0x17fc322814680ef 0x8433d88410bde 0x6402c862709c6) (w 0xeaa0c5c5511662 0x1642ab818b025e 0x1dc0e8412f8032 0x296463e8ace8317)) (q (w 0x2fc45fb8760834f 0x96a0d4c8530fba 0x6463c81a917b6 0x139c274800b097e) (w 0x1f940ba82ba8353 0x69c27481a90056 0x5d600c8059012e 0x17fc32281470001))) (q (q (w 0x19f433d85c10bde 0x3320a3c6270032 0x762438beb003a 0x336325801900ee) (w 0x192c06680e50fb1 0x33603b818b02ea 0x69e63988a70359 0x16400080d10575)) (q (w 0x69c00041a98032 0x19c00c888d0352 0x6a4325801c8353 0x62c00c80cd00ee) (w 0x6b663c8692803b 0x743ec804303ea 0x16433380cd0316 0x208a00ec0770032))))) (q (q (q (q (w 0x1dc00e800d169e 0x414043401d80ce 0xc5c191831f057a 0x33600e80770032) (w 0x19c00681a902e9 0x194c0f1864e82eb 0x51e0a3800c8317 0x5d424388870315)) (q (w 0x62e066801d00ee 0x7d43b78c790055 0x340c587d90086 0x199c00e81d5019a) (w 0x19c03b801900b2 0xb7a066c459003b 0x8840848c0f095e 0x17b2070c0f501c2))) (q (q (w 0x47441480f58a36 0x33419182a901c2 0x19c03b801d063e 0x48200ec01d02ba) (w 0x306c11e40cd979e 0x2d4405340e19676 0x4cc4294109803a 0x24ac46482a901ae)) (q (w 0x213442089350312 0xb0442941218aae 0x21343ee81210462 0x155c03b80591082) (w 0x6428d801d014e 0x19a408e41218212 0x1f6c1bb85f101ae 0x2e9c2a3892b1192)))) (q (q (q (w 0x58c0c48c73198e 0x1dc02c8667126a 0x742ac85570aa2 0x16ec31281090032) (w 0x168c06540778242 0x111400085bb04ae 0x1e4065c0190aa2 0x424090807700f3)) (q (w 0xeaa03bc01d014e 0x7400c855708b2 0x69c41240d780ee 0x4bc06b80210213) (w 0x15442ac8077007e 0x7600c8059003a 0x5dc18d843b02bd 0x1af434686f10e1e))) (q (q (w 0x57a03bc4871522 0x170c36540d7820a 0x4163138b7b01ce 0x48628d8b17135d) (w 0x484666885b0339 0x1e84082811714fe 0x4be00c801d00b2 0x162442181851099)) (q (w 0x1e84000415d8b0e 0x19c00c812f02bf 0x2e1c25f8b5e825f 0x1e24365875b0c5e) (w 0x1645bd82a917fe 0x286a0bbc0670032 0x16e409f8717024e 0x20942668a430a06)))))))) (q (q (q (q (q (q (q (w 0x20a408e816b02ee 0x86c043812f104e 0x743338317042e 0x49e03380190a36) (w 0x1ae00e8c9900d5 0x894097c5b302fd 0x16406888530fca 0xbc4033800d0032)) (q (w 0x702068c12702ea 0x1ac15881e703b2 0x400c801d048e 0x740ba80d102ba) (w 0x1ae03381270032 0x25c41e82f10359 0x1640358835010e 0x2a74041406b8032))) (q (q (w 0x2fac28d8af10152 0x20e24380ed0c96 0x1dc378887501ad 0x87c10b8a910972) (w 0x121c076864b17d6 0x17a412680e0812f 0xf841268bf90bc6 0x49413482e304ee)) (q (w 0x304c0b588370a36 0x304c0c087d90436 0x20dc41a882301ca 0x19c035864b02f6) (w 0x1ae00c801d0cce 0x209c5bd86730209 0x1da054c3d710a6 0x121c076821f042e)))) (q (q (q (w 0x21040a680a880ef 0x155c42680590322 0x1ac0538019003a 0x19c0af8bcf00d7) (w 0x328c30e40a98032 0x281c3d084bf0c5e 0x1ac054811d0c7e 0xbc412c40a980ce)) (q (w 0x16ec0548175001a 0x21a054c06700d6 0x1ac00c80a901e2 0x2c1fd819a810f) (w 0x51c25f84e709e6 0x8542af8207034e 0x34243806b0b76 0x740438083012e))) (q (q (w 0x20c00080670032 0x21c033801d0032 0xae40928c9e8107 0x21c32580e502aa) (w 0x1ac29686670086 0x20c00c80671046 0x191427380de812f 0x69c12b85a30016)) (q (w 0x312054c5bb040e 0x145c28a818f086a 0x105428085d70b2e 0x16ec10a85691552) (w 0x10c00e821f0e76 0x2a4419852d0cce 0x1ac0338823012e 0x25da04bc0830032))))) (q (q (q (q (w 0x10540b185d70b2e 0x1cec04b85690ada 0x20c4118043043e 0x643338067010e) (w 0x16ec296801d042a 0x42408c404380d6 0x24d406540838a5a 0xf5c04180cd05e2)) (q (w 0x10c0c6855900d6 0x1e2041c019003a 0x121c5f5807712aa 0x156403580830c96) (w 0x6400e8043031a 0x1164021c043014e 0x15ec0c083aa80d7 0x20a408e8029040a))) (q (q (w 0x854333821700d6 0x64021803f003a 0x1de1388200803b 0x10c01f801d026d) (w 0x1e62d28328803b 0x1fb441485ed0039 0x4dc021806b007e 0xc9200ec043007e)) (q (w 0x6d2021c21b057a 0x4f4125406b842e 0x7440c81f68107 0xa6c353806a810f) (w 0x2ffc03b406b822e 0x164333862703f2 0x21c3ea85570fd2 0x205c0508019003a)))) (q (q (q (w 0x15340054077803a 0x16ec148805909d2 0x25c1198a06812f 0x7404387d500ee) (w 0xbc40c98bb2812f 0x28600e80971022 0x17fc5ce89f7089d 0x2845818c07097e)) (q (w 0x204403b85bb0c4a 0x1fea03bc01d012e 0x82a04bc019003a 0x25c4088b9d0112) (w 0x6440b855702d6 0x1dc0be801d00ee 0x7404387d500b2 0x76250800a8033))) (q (q (w 0xafc47f848f0385 0x544144803480b3 0x240078016806b 0x54c07c40098026) (w 0x162007c05b0512 0x115c00c40138222 0x24146802080b3 0x27c048893a8043)) (q (w 0x2e344da821b05ea 0x25203bc1170536 0x32ca020c2350082 0x265a043c58d0b12) (w 0x267c03440899a16 0x267c22280a480d3 0x116441d406980d2 0x1f92034c06908b6)))))) (q (q (q (q (q (w 0x205a04ac7d9090e 0x208204bc853090e 0x2ec3ec40a196ae 0x12cc251800a814f) (w 0x1942d283788153 0x242ba81a30bba 0x32e00481d280cb 0x1d8a066c00905c9)) (q (w 0x242a640d18012 0x37e004877881af 0xdc2070c009158d 0x244f840e58012) (w 0x3c60048a4881db 0x1cc2084c0090461 0x241bc41118012 0x496004816c8233))) (q (q (w 0xc52093c00902f9 0x2410441378012 0x32600480c8827b 0xf208ac0090229) (w 0x24157403d8012 0x39e00480e6827f 0x412015c0090055 0x8dc03240098012)) (q (w 0x205c368885280cb 0x1860308852820b 0x3bc3b38b1b1075 0x1f8c43189111616) (w 0xaa443c414780d2 0x117440e81490662 0x20b40a381ca829b 0x16640e2414780d2)))) (q (q (q (w 0xfb4016844b0916 0x51c08080c30996 0x267c40e8007108e 0x1a4416885110ae) (w 0x11dc4a880c2805b 0x2a40f98645140e 0x2f8c07887f30baa 0x1c06b85bb0eaa)) (q (w 0x2c6c40e88650ece 0x2f4080899f168e 0xb43e687e30292 0x1d1206bc069105a) (w 0x38407886c312f2 0x20744328767000e 0x34a44cf8b471636 0x15a406b81010fc6))) (q (q (w 0x226c5a4402d805a 0x5342ed87550cea 0x47c20880bd0292 0x2ffc016883b0fc6) (w 0x117440e889510ca 0x1a44168bb70ece 0x35e428802d1076 0x219422e88951039)) (q (w 0x1a441680d7024e 0x1e843f1802d1076 0x35e5e083d6805b 0x18c4a9803b00e9) (w 0xbe017882e8077 0x5a03ac22f09ed 0x127a02dc05b00ae 0x20fa070c02d00d2))))) (q (q (q (q (w 0x20d2078c821133e 0x158c4114105820a 0xbc07082b908be 0x51e01680691022) (w 0x3860a38c6301c1 0xed20a3c53d0059 0x28c44680c305e2 0x5360168149050a)) (q (w 0x106c03980950871 0x51c0a680e10146 0x254231802c812b 0x51e64e8812812b) (w 0x1f7204ac7a10129 0xb401280bb17fe 0x11840e3414d812a 0xb4012806900c2))) (q (q (w 0x53406980e080c3 0x1184231847081c3 0x4ac0db4153885a 0x534070806108be) (w 0x204a030c02d012a 0x54c030846312d2 0xb4034814d01c2 0x11840dc810480c3)) (q (w 0x1840128c4d08c6 0x25401680bb0306 0x1c425402d829a 0xb45ff809480c3) (w 0x1a6207800a805b 0x1d6a04ac36b10a5 0x1f5a070c7690006 0xa3c40f410581de)))) (q (q (q (w 0x416082882e8257 0x5364338059105d 0x54e2c48bdf106d 0x5563f380590fad) (w 0x5764118059107d 0x57e42680371069 0x91c2c8416d825a 0x46206801082eb)) (q (w 0x5de414805910bd 0x5ee3f680591019 0x720bec9211079 0x414411401d8962) (w 0x6065d58830820b 0x41402c80ef107d 0x16441240ef829a 0x117400c41839096))) (q (q (w 0x6264cf8820830b 0xb45a3805908ae 0x63622c883e8317 0xb402c8b470316) (w 0x208c22e80fa8317 0x3ee0c5854b020a 0x62c07d80cf0095 0xe411380c681f7)) (q (w 0x7f45d88039990e 0x223404f809112aa 0xb407d81c902e6 0x260427a80e281f7) (w 0x3bc22b882110f2 0x111402c81770fce 0x5dc0fb8247005a 0x38e0168445168e))))))) (q (q (q (q (q (q (w 0x320c0c0a30301 0x2d1c3e688310f42 0x3601680e3012a 0xac409a89071091) (w 0xaa419741359256 0x1d1c070811b026a 0x21846948b1b05e2 0x25407d862b111a)) (q (w 0x1f9401680e3023a 0x11740be40e1801a 0x20bc08e80e102fb 0x386006802d01c6) (w 0xbcc04882b50b79 0x22344d7813512aa 0x45c168885b1012 0x3408e809501f6))) (q (q (w 0x5f4070802d01c6 0x38c006882f023a 0xb24075400d805a 0xa0428184310282) (w 0x112408080610f36 0x146c016852d168e 0xd4436e836c80c3 0x2fd426e85530286)) (q (w 0xe742c4858b1086 0x1c03085870742 0x34217802d00b2 0x1645a3818880c3) (w 0x12a030c02d00c2 0x512030c0610a96 0x1114001801910ee 0x26ba030c02d00c2)))) (q (q (q (w 0x1642228b790302 0x5d204ac061005a 0x2a7c28d82b50556 0xbcc0ba40e1848e) (w 0xc94190892b03ae 0x146c08b89af01c2 0x20a2070c247153e 0x38601680e1039e)) (q (w 0x382071c0190289 0x186030800d012a 0x41401f80030255 0x3bc0aa409587de) (w 0xb404a8445168e 0x204a030c0610f42 0x1640c64095839a 0x132c42d811281c3))) (q (q (w 0x1845a3814d01d7 0xb2006c02d001a 0x219c006883d030a 0xda006c061168e) (w 0x1ec063406182a6 0x9ec13c879b0186 0x1ee28d82470202 0x60a077c0191041)) (q (w 0xb0c4958141000e 0xc14061816f02ea 0x91c080827b04f2 0xb443f81770a36) (w 0x284051802281f7 0x21fc07d80191042 0x1ec006802d0c96 0x18627680608047))))) (q (q (q (q (w 0x23455d89eb0d91 0x14c459a847b0832 0x2b941ce86ab0186 0xdc08086650996) (w 0x3bc123895502e2 0x8c016899f00c2 0x176a011c00d00f6 0x38402540618292)) (q (w 0x1ee011802d168e 0x28658a83f102e5 0x11b407e8b350d29 0x3ba062c0c3018a) (w 0x3ee05180e188ba 0x6f441940fd805a 0x20dc04a8175000e 0x20405180ef01fa))) (q (q (w 0xe405080c50a5a 0x41c13d801b0612 0x2d1c1238b15111a 0x8c006802d00f6) (w 0x1a9c58a815a8037 0x193415c80ff0e96 0x6c048809f062e 0xe600d8c67001a)) (q (w 0x6a03dc2b916c1 0x28c01680e116f2 0x20403d815c8103 0x6c011800d005a) (w 0x3400d85650072 0x8e04e87d68037 0x3ec63384590095 0x1da01cc02d168e)))) (q (q (q (w 0x115c02540778572 0xb40bd817700ee 0x1dc00c818880ef 0xb401c815d005a) (w 0xe65a3801b001a 0xfe016803f01c1 0x6cc4ab83c50105 0x2d1c01f803880ef)) (q (w 0xb42ac8076807f 0x1fd403540778572 0x1dc00382b91066 0xfc01c801b001a) (w 0x2ffc0b6406b885e 0x340358037107e 0x6c01c803f168e 0x13e4013850e801b))) (q (q (w 0x1ff441b84cb0202 0x2c6400683a1073a 0x3601f80390036 0x34016801901e1) (w 0x922006cb47007e 0x21c209401b83fe 0x1f405440278a36 0xb6031823901d2)) (q (w 0xe6065800d0169 0xfe12980b104d9 0x263c0df8041169d 0x18cc28d82fd022e) (w 0x18e0bb81f68083 0x18c28d8087052d 0x3fc17d895880c7 0x3401f406b945e)))))) (q (q (q (q (q (w 0x30340c38cce807f 0x1b844b684231832 0x342cf40778a36 0x1f622e883480f7) (w 0x20600c81571041 0x181c0408a9b04e5 0x186c1ba881f132e 0xa240a88117000e)) (q (w 0x34b401a4081801a 0x1045318c1102c6 0x85453b81d909ea 0xbf448e80870642) (w 0x1060068081022e 0x64020885f0541 0x2082020c117000e 0x20600380190a96))) (q (q (w 0xd6c2df80390015 0x2ac2db403995da 0x67414c863b02d6 0x21c48e83210972) (w 0x20e38e811705fa 0x20c043c85f03ed 0x640408a7f0242 0x1060038041022e)) (q (w 0x6442f82c110cd 0x152c3f38137000e 0x1c00c851b0102 0x5a020c00d0082) (w 0x340f887c30d76 0x168417480888103 0x186c23d848710c6 0xa240a88007103a)))) (q (q (q (w 0x257c0494083801a 0x5444a482a9001a 0x259a044c00d0c66 0x6ec19140918db6) (w 0xf6c17d8a5b0e96 0x23c408b84f70b0a 0x1c08b881d10ae 0x33c401a40938106)) (q (w 0x24c3a28bad047e 0x15c0404035801a 0x186c0a4827f01f2 0x206006828902a2) (w 0x26004897510c9 0xd41eb8863105a 0x207404180810fc6 0x37201ac00d000e))) (q (q (w 0x11ec24388630b42 0x20e0068007103a 0x45c4a482bd0601 0x3430d80908127) (w 0x219402a89ba8123 0x215c041809300ab 0x146c01a8007103a 0x3400440358082)) (q (w 0xd41eb8863105a 0x104003881d0106 0x121c46688628013 0xd6003881d08f6) (w 0x343f181f10a3a 0x20b403281188107 0x2a1425f84cb07f6 0x404003881d09ee))))) (q (q (q (q (w 0x7c401a808310ca 0x2400688630fc6 0x7c409940358082 0x243f18035001a) (w 0x3409b40098082 0x2450a8766806b 0x260038041103a 0x42401780d30289)) (q (w 0x1c3ea881f08b6 0xba020c00d0176 0x2402083d708b6 0x3416981288083) (w 0x116c2b7882080cb 0x1c30d8051032e 0x6c43ea8d11001a 0x222041c62b000e))) (q (q (w 0x94c00b4089890e 0x454136800f007a 0x1dac21c8065011a 0x2244188a150836) (w 0x544028819708b6 0x20c24385730c36 0x209a007c00d0176 0x116c00780251a22)) (q (w 0x3e05d8083177a 0x116c3f38bbf0fad 0x3430d8051032e 0x116c14e87d6807b) (w 0x3c3ee803d02d6 0x3e05d80250106 0x2201ec2a90121 0xba004c041001e)))) (q (q (q (w 0x34137400f87ae 0x1060068272805f 0x2da041c00d04d5 0x3405c4089801a) (w 0x24e00685f48123 0x185a04ac00d0c21 0x3430d409f801a 0x28e006836e8143)) (q (w 0x342054c00d0199 0x3438440ab801a 0x2d600686a28163 0x37a000c00d0001) (w 0x343bd40b7801a 0x316006878e8173 0x1eba018c00d0061 0x343e340cb801a))) (q (q (w 0x34600684a6819b 0x1462069c00d0249 0x3405640dd801a 0x37e00681f0815b) (w 0x142059c00d0165 0x340a84051801a 0x3a6006827e81c3 0x53a078c00d0205)) (q (w 0x340a540fb801a 0x40e006813c81fb 0x322037c00d00dd 0x3404d40c9801a) (w 0xae006802a8137 0x36a073c00d01cd 0x146c14b400d801a 0x2400c883f106e))))))))) (q (q (q (q (q (q (q (w 0xd43ec40db800e 0x194a01ac00901b6 0x2043ae8495007a 0x204c070828901d2) (w 0x36c3ec8a47000e 0x20fc01a883d0c66 0xd600480070032 0x37428380a10071)) (q (w 0xd441a8629040e 0x225441140358012 0x204c00c883f006a 0x6aa01ac009000e) (w 0x20fc08a82fd192a 0x384028819700ca 0x1d7468885730142 0x204c0128835142a))) (q (q (w 0x20ec05380070012 0x1164004c009006a 0x2c4c2c48296806b 0x2cc00b40398a36) (w 0xa5443b8028807b 0x472014c0070032 0xa5417e80290072 0xd400480070032)) (q (w 0x47423189108053 0x118c0ca4039800e 0xd40148667000e 0x2fe421c40658012) (w 0xc82050c16f05b6 0x136c05080a7857a 0x1d2c17d8bb30836 0x28607f82fb04fa)))) (q (q (q (w 0x20b4432800d10a2 0x1c231881d10ae 0x19423180550072 0x2428d80350052) (w 0x58410681aa801b 0xa6074814900c2 0x2c4c1f2801b0d09 0x310200dc6330ce2)) (q (w 0x294c0b4816509be 0x1a1444481671866 0x8dc03c4039861a 0xa54042802280ab) (w 0xc9a011c0070032 0x302032c00708c6 0xfdc036804701ee 0x524040881d01f2))) (q (q (w 0x384144846301d2 0x1945238079800e 0x2400680350046 0x1f7401283268103) (w 0x6c444a882c810b 0x20404280bb000e 0x3401a8023000e 0x2c640fd40818012)) (q (w 0x872042c0df017e 0x214059c3f700da 0x219402a876f103a 0x8c03280790176) (w 0xd400680810012 0x3c4884007800e 0x77c4164009823a 0x8e077881c801b))))) (q (q (q (q (w 0x20c201ac15d1075 0x1a202ac82d0032 0x22032c07f080e 0x3ca034c11d01c6) (w 0x152c3ec4027804e 0x3a40d24027804e 0x28c0a4806e80f3 0x24407d808280ff)) (q (w 0x2340784017802e 0x5e06880168103 0x1e2042c54b03dd 0xf203cc05702f2) (w 0x100c47d403d815a 0x3e4072800b01f6 0x52405e8bf1018a 0x1c07480cd00b6))) (q (q (w 0x14e42a9801a811b 0x9342f3887511a6 0x222426b84df04f2 0x1a141868c3303fe) (w 0x20f40408cee8037 0x17a426f84d70036 0x9e44448a15048a 0x20dc3f88833061a)) (q (w 0x152c0748085000e 0x1c000401b804e 0xc3463e80388103 0x21400d80810fe2) (w 0x6c2a588228037 0x218c43f883a8037 0xc404640398036 0xe4013801b105a)))) (q (q (q (w 0x128420380708063 0x19200ec01d0962 0x198410786410092 0x14c00e81110172) (w 0x25400b86cd000a 0x1fc0a480e90146 0x145fb881c800b 0x199c069812309a2)) (q (w 0xe43b380e91076 0x400d8031004e 0x16003801b1076 0x21dc00280bb004d) (w 0x1f8c00187e4800b 0x211c02688488037 0x200403b401d800e 0x1164002402794fe))) (q (q (w 0x21dc00388250063 0xec410188d28073 0x7fc2f3824d0a72 0x2dd42c484df09ae) (w 0x146c09d88710d0a 0x3b2024c6330072 0x3a408f80df02b2 0xc4067404d8292)) (q (w 0x5a029c0310fae 0x3a42df80790156 0x154c2ac8061104e 0xe420880490aa2) (w 0x14c18b8105013a 0xe6018800509da 0x1401c80310901 0x210c2f6400590ee)))))) (q (q (q (q (q (w 0x212c02c801d000e 0x14003851b108e 0x2c06588d0803b 0xac06c81030cea) (w 0xc5c313809501ce 0x2e432852d0a12 0x18c00181cf003d 0x64043401f862e)) (q (w 0x218a00fc005003e 0x1c002882d0016 0x3274482400b803e 0x2c22289110057) (w 0x3d4005c01f10c6 0xb6a00fc00502ee 0x30c3a589bb014e 0x215c28d811705f6))) (q (q (w 0x2c00f86f30046 0x116401a4031800a 0x1400f882d0062 0xafc03681dc803f) (w 0xc600280230ece 0x2c2a9806700d5 0xac00ec01f003a 0x146c050402b803e)) (q (w 0x7c015802310ae 0x2e002801d0016 0x1aba00ec005010d 0x113c0b1801f86ca) (w 0xae02284bf173a 0x740058219051a 0xe6379801d80c6 0xf4017819f0081)))) (q (q (q (w 0x15b42f886070152 0x16ec55482630262 0x2194416800b10a2 0xe40188005003a) (w 0x16ec01a80e710c6 0x2c42886250042 0x1400e882d10ca 0x2414017cc9d0043)) (q (w 0x4fc0d04031803a 0xfac00880ff08a2 0x2144312828d0b76 0x2444017883b10ca) (w 0x840058031088a 0x2e0028007003a 0x24c0cb800516e6 0x20c2008c00b00a2))) (q (q (w 0x2c008845b177a 0x1440498197000a 0x142a040118016 0x440288093032e) (w 0x3a402f400b8016 0x3a401f801180b6 0x2c3f38033013e 0x760028023000a)) (q (w 0x1f9c034808d10cd 0xb04002842f0016 0x203442f84f50ed6 0x1daa010c01d000a) (w 0x2c3f3804d142a 0x8441f801d000a 0xdc00d401d800a 0x14011800b0fbe))))) (q (q (q (q (w 0x15c04d876e8043 0x2f4064801700de 0x8400bc14901d2 0x8c00e80590096) (w 0x1f8a010c0050016 0x740058021002e 0x1f62010c0050046 0x8400b800b08ba)) (q (w 0x5e0028023003a 0x48a010c0fd0edd 0x4402e8083015a 0x324196876f01fa) (w 0x52407480b7017a 0x5c21780190fc6 0xcb2008c01d0016 0x104406480290042))) (q (q (w 0x540a480e9017a 0x10bc00c87e30022 0x4600e800b002e 0x24c02881970fcd) (w 0x2ec002800b0022 0x10c35c400b8022 0x45c3a588cf004e 0x46003800b0002)) (q (w 0x217c001803710cd 0x1c00580050002 0x219405d8098802b 0x140058001002a) (w 0x262c6344015800e 0x5457340178e32 0x446164015800a 0x1aac1b2816302d6)))) (q (q (q (w 0x93c2118c0d1832 0x26bc53f8801016a 0x1c0058001022e 0x199436f80748023) (w 0x7642d81010996 0x15a4010c44702bd 0xa6003800b0002 0x74014802b0041)) (q (w 0x4001851b0982 0x76003800b01aa 0x29cc009885b0559 0x45c4d7801114fe) (w 0x156400b40118016 0x1f7c3a98027184e 0x18ac4d2801b0fb6 0x4e003800b0002))) (q (q (w 0x132c075808b0cc9 0x1a44372800b14fe 0xa9c45b8a7f011e 0x2c00087690216) (w 0x4bc3b04017800e 0x1054120802b0bb6 0x1d7c39480290ab2 0xc009801710c2)) (q (w 0x1c005851b0002 0x146c00880170506 0x5400e80010006 0x11b2001c0070016) (w 0x211460c827d00f6 0x4b403e816b1036 0x208c28d80d501e6 0x2c419855900b2))))))) (q (q (q (q (q (w 0xd843454011800e 0x4e00581e5055a 0x20d40b5810d02fd 0x443ae8013025a) (w 0x20cc41b88230ab2 0x5402c851b0006 0x2a001c0070016 0x4e64e80118102)) (q (w 0x46c120802d10f5 0x21840638745008e 0x2c06f81010112 0x58c00f8850802f) (w 0x5e23080168037 0x1f8c43189b90161 0x1c2b48be2803b 0x7c4a18850803f))) (q (q (w 0x192c0ea859b0272 0x2bc003800b108e 0x2c3a2824110ae 0x30c0478941003a) (w 0x1d9c08588611002 0x5423087e3002e 0x6c33240158016 0x2c265829d108a)) (q (w 0x146c0098014802f 0x20ea008c0030022 0x1174001801108c2 0x118c0a380a48007) (w 0xc01180bb0faa 0x401a4003800a 0x60058007000a 0x1f9a008c42f0005)))) (q (q (q (w 0x2009c005010e 0x6441d87e301ae 0x5600880030026 0x854121401b88b2) (w 0x215c05088510af6 0x440018019100a 0x4400c800900aa 0x29aa004c0050006)) (q (w 0x2cc001401d8726 0x6c004401f8022 0x4c00c87e3002a 0x31f400540098022) (w 0x5622d80088027 0x2b92009c2fb0025 0x4c41a800d012e 0x3c325862b004a))) (q (q (w 0x440018009002a 0x3e5de8002801b 0x3400a87d70fb2 0x342318008801b) (w 0x212c00c88468013 0x3600280070022 0x154009c4590001 0x342aa801580ce)) (q (w 0x2400280030176 0x20b200dc00b0022 0x2405d801b0026 0xea007c00f0027) (w 0x21ec1888467003a 0x47c2088241017e 0x1e004800701be 0x13c0cc810f04f9))))) (q (q (w 0x15540b5800703f6 0x1cc2228865001a 0x20ec06f811f0026 0x2405d801b001e) (w 0xc00280110016 0x1114007883b003e 0x2405d801b0026 0x21942ac8014800f)) (q (w 0x2400280bb001a 0xe00580030022 0x49c41d80170001 0x1c001801910a2) (w 0x480110176 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h91 h100 h108 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4093,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R u121 Z2940 121)⟩,⟨Z403,Z1433,Z2333,Z3263⟩,⟨(R u15 (R u12 Z784 12) 15),Z1562,Z2488,Z3746⟩,⟨(R Z988 u91 91),(R u100 Z1845 100),(R u120 Z2691 120),Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1204 u56 56),(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨(R u12 Z474 12),(R u85 Z1484 85),Z2361,Z3413⟩,⟨Z823,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2588,Z3854⟩,⟨Z1020,(R u37 Z1880 37),(R u120 Z2790 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4141,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1228 120),Z2161,(R u121 Z3137 121)⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140),Z1517,Z2383,Z3545⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),Z2639,Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u120 Z2840 120),Z4041⟩⟩,⟨⟨⟨Z284,Z4161,Z284,Z284⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u100 Z2263 100) 108),(R Z3208 u128 128)⟩,⟨Z710,Z1541,Z2411,Z3645⟩,⟨Z934,Z1758,Z2675,Z3954⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),(R u100 Z2048 100),(R u121 Z2945 121)⟩,⟨(R u1 Z415 1),(R Z1442 u91 91),Z2342,Z3321⟩,⟨(R u12 Z789 12),(R u27 (R u15 Z1570 15) 27),Z2537,Z3794⟩,⟨Z993,(R u108 (R u100 Z1855 100) 108),(R u37 (R u21 Z2716 21) 37),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z479,Z1500,Z2368,Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),Z1643,Z2592,Z3896⟩,⟨Z1036,(R u101 Z1891 101),(R u120 Z2794 120),Z4026⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4146,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1524,Z2388,Z3598⟩,⟨Z908,Z1712,Z2643,Z3917⟩,⟨(R u85 Z1065 85),(R u101 Z1934 101),Z2850,Z4045⟩⟩,⟨⟨(R Z298 u69 69),Z1331,(R u37 Z2278 37),Z3227⟩,⟨Z723,Z1545,Z2425,Z3663⟩,⟨(R u27 Z944 27),Z1783,(R u120 (R u100 Z2679 100) 120),Z3959⟩,⟨(R u85 Z1106 85),(R Z1983 u167 167),(R u57 Z2928 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2976 121)⟩,⟨(R u12 Z462 12),Z1447,Z2346,Z3327⟩,⟨Z793,Z1588,Z2553,Z3811⟩,⟨Z1002,(R u108 (R u100 Z1862 100) 108),(R u101 (R u85 Z2742 85) 101),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1219,Z2124,Z3105⟩,⟨Z495,Z1506,Z2372,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),Z2604,Z3903⟩,⟨Z1040,(R u101 Z1896 101),Z2804,Z4031⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4151,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1268 121),(R u108 Z2201 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1530,(R u15 Z2392 15),Z3613⟩,⟨Z924,(R Z1734 u36 36),Z2647,Z3944⟩,⟨(R u85 Z1073 85),(R u101 Z1939 101),(R u120 Z2901 120),Z4065⟩⟩,⟨⟨Z333,Z1338,(R u101 Z2307 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u143 143),Z1553,Z2439,Z3670⟩,⟨(R u27 Z956 27),(R u100 Z1796 100),(R u100 Z2683 100),Z3987⟩,⟨(R u85 Z1111 85),(R u101 Z1988 101),(R u121 Z2932 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1190,Z2064,(R u121 Z2980 121)⟩,⟨(R u12 Z470 12),(R u21 Z1456 21),Z2353,Z3353⟩,⟨Z797,Z1614,(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1874 37),Z2770,Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1224 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z505,Z1513,Z2376,Z3521⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R Z2617 u179 179),Z3908⟩,⟨(R u21 Z1049 21),Z1905,(R Z2830 u56 56),Z4036⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4157,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1305,(R u108 (R u100 Z2254 100) 108),Z3204⟩,⟨Z684,Z1537,Z2399,Z3639⟩,⟨Z928,(R u100 Z1752 100),Z2662,Z3950⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R (R u120 Z2909 120) u128 128),Z4070⟩⟩,⟨⟨(R Z378 u136 136),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2325,(R Z3259 u128 128)⟩,⟨(R u15 Z780 15),(R u27 Z1558 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3694⟩,⟨Z972,(R u100 Z1800 100),(R u100 Z2687 100),Z3992⟩,⟨(R u21 Z1131 21),Z2009,(R u121 Z2936 121),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2941 121)⟩,⟨Z404,Z1435,Z2335,Z3317⟩,⟨(R u15 Z785 15),(R u15 Z1563 15),(R u57 Z2490 57),Z3747⟩,⟨Z989,(R u108 (R u100 Z1846 100) 108),(R u120 (R u100 Z2692 100) 120),Z4000⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1205 u56 56),(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨(R u12 Z475 12),(R u85 Z1487 85),Z2362,Z3417⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2589,Z3866⟩,⟨Z1022,(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1229,Z2168,(R u121 Z3138 121)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1518,Z2385,Z3546⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),Z2640,Z3913⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u120 Z2841 120),Z4042⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,Z1322,(R u108 (R u100 Z2266 100) 108),Z3209⟩,⟨Z720,Z1542,Z2414,Z3649⟩,⟨Z936,Z1763,(R u100 Z2676 100),Z3955⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),(R u57 Z2925 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2973 121)⟩,⟨(R (R Z429 u11 11) u137 137),(R (R Z1443 u76 76) u91 91),Z2343,Z3322⟩,⟨(R u12 Z790 12),(R u27 Z1571 27),Z2541,Z3795⟩,⟨Z995,(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37),Z4007⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1216,(R u121 Z2102 121),Z3052⟩,⟨Z484,Z1501,Z2369,Z3493⟩,⟨(R u21 (R u1 Z849 1) 21),Z1644,Z2593,Z3899⟩,⟨Z1037,(R u101 Z1892 101),(R u120 Z2795 120),Z4027⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4147,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1245 57),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3158⟩,⟨(R Z643 u5 5),Z1525,(R u15 Z2389 15),Z3599⟩,⟨Z920,Z1729,Z2644,Z3941⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2858,Z4047⟩⟩,⟨⟨Z300,Z1335,(R u37 Z2287 37),Z3231⟩,⟨(R u15 Z734 15),Z1546,(R Z2430 u79 79),Z3665⟩,⟨(R u27 Z945 27),Z1785,(R u120 Z2680 120),Z3960⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R u100 Z2055 100),(R u121 Z2977 121)⟩,⟨(R u12 Z463 12),(R u21 Z1449 21),Z2347,Z3328⟩,⟨(R u12 Z794 12),(R (R Z1600 u79 79) u91 91),Z2560,Z3816⟩,⟨Z1008,(R u108 (R u100 Z1864 100) 108),(R u101 (R u85 Z2745 85) 101),Z4013⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u120 Z1221 120),Z2126,(R u57 Z3106 57)⟩,⟨Z502,Z1507,Z2373,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),Z2610,Z3904⟩,⟨Z1041,(R u101 Z1898 101),Z2806,Z4032⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R u121 Z1271 121),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1532,Z2394,Z3632⟩,⟨Z925,(R Z1735 u36 36),Z2649,Z3946⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R (R u120 Z2906 120) u128 128),Z4066⟩⟩,⟨⟨Z336,Z1339,(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 (R Z749 u11 11) 15) u143 143),(R u27 Z1554 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨Z959,(R u100 Z1797 100),(R u120 Z2684 120),Z3988⟩,⟨(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2933 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1193,(R u57 Z2067 57),(R u121 Z2981 121)⟩,⟨(R u12 Z471 12),(R u21 Z1461 21),Z2354,Z3359⟩,⟨Z817,Z1620,(R (R Z2566 u58 58) u178 178),Z3823⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),Z2771,Z4017⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R Z507 u76 76),Z1514,Z2377,Z3522⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3909⟩,⟨(R u21 Z1052 21),(R u37 Z1906 37),(R u120 Z2837 120),Z4037⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4158,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u100 Z2257 100) 108),(R Z3205 u128 128)⟩,⟨Z687,Z1538,(R u15 Z2400 15),Z3641⟩,⟨Z929,(R u100 Z1753 100),(R (R Z2670 u36 36) u56 56),Z3951⟩,⟨(R u21 Z1079 21),(R u37 Z1960 37),(R (R u120 Z2910 120) u128 128),Z4071⟩⟩,⟨⟨Z395,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2329,(R Z3260 u128 128)⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1559 15) 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z981,(R u100 Z1801 100),Z2688,Z3995⟩,⟨(R u21 Z1133 21),Z2011,(R u121 Z2937 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4097,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨Z405,Z1438,Z2340,Z3318⟩,⟨(R u15 Z787 15),(R u27 (R u15 Z1565 15) 27),Z2511,Z3756⟩,⟨Z990,(R u108 (R u100 Z1849 100) 108),(R u100 Z2693 100),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨Z476,(R u85 Z1488 85),Z2365,Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2590,Z3868⟩,⟨Z1026,(R u101 Z1889 101),(R u120 Z2792 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2170,(R u121 Z3143 121)⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1519,(R u15 Z2386 15),Z3550⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),Z2641,Z3915⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u120 Z2842 120),Z4043⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,Z1325,(R u108 (R Z2272 u76 76) 108),(R Z3210 u128 128)⟩,⟨Z721,Z1543,Z2416,Z3651⟩,⟨(R u27 Z941 27),Z1765,Z2677,Z3956⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),(R u57 Z2926 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R u121 Z2974 121)⟩,⟨Z459,(R (R Z1444 u76 76) u91 91),Z2344,Z3323⟩,⟨Z791,(R u27 (R u15 Z1572 15) 27),Z2547,Z3800⟩,⟨Z996,(R u108 (R u100 Z1858 100) 108),(R u37 (R u21 Z2720 21) 37),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u108 Z3088 108)⟩,⟨Z491,Z1503,Z2370,Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),Z2594,Z3900⟩,⟨Z1038,(R u101 Z1894 101),Z2796,Z4028⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4148,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3178⟩,⟨Z650,Z1527,Z2390,Z3602⟩,⟨Z922,Z1730,Z2645,Z3942⟩,⟨(R u85 Z1068 85),(R u101 Z1937 101),(R u120 Z2888 120),Z4048⟩⟩,⟨⟨(R Z323 u5 5),Z1336,(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z740 15),Z1547,Z2435,Z3666⟩,⟨Z946,(R Z1787 u36 36),(R u100 Z2681 100),Z3982⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2930 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u120 (R u100 Z2056 100) 120),(R u121 Z2978 121)⟩,⟨Z465,(R u21 Z1452 21),Z2348,Z3351⟩,⟨(R u12 Z795 12),(R (R Z1605 u79 79) u91 91),(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z4014⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1222,Z2135,(R u57 Z3111 57)⟩,⟨Z503,Z1511,Z2374,Z3517⟩,⟨Z883,(R Z1658 u128 128),(R (R Z2615 u59 59) u179 179),Z3905⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),Z2823,Z4033⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4153,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1280 121),(R u108 Z2250 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z671,Z1533,(R u15 Z2395 15),Z3633⟩,⟨Z926,(R u100 Z1749 100),Z2651,Z3947⟩,⟨Z1076,Z1957,(R (R u120 Z2907 120) u128 128),Z4068⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1340,(R u101 Z2313 101),Z3257⟩,⟨Z777,(R u15 Z1556 15),(R (R Z2457 u44 44) u176 176),Z3690⟩,⟨Z968,(R u100 Z1798 100),(R u120 (R u100 Z2685 100) 120),Z3989⟩,⟨Z1129,(R u101 Z1998 101),(R u121 Z2934 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R u57 Z2070 57),(R u121 Z2982 121)⟩,⟨(R u12 Z472 12),(R u21 Z1462 21),Z2358,Z3375⟩,⟨Z818,(R (R Z1627 u28 28) u160 160),(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨Z1016,(R u37 Z1876 37),(R Z2776 u56 56),Z4019⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1226 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3129⟩,⟨(R Z509 u76 76),Z1515,Z2379,Z3524⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),Z2630,Z3910⟩,⟨(R u21 Z1053 21),(R u37 Z1907 37),(R u120 Z2838 120),Z4039⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4159,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R u100 Z2260 100) 108),(R Z3206 u128 128)⟩,⟨Z690,Z1539,(R u15 Z2401 15),Z3642⟩,⟨Z930,(R u100 Z1754 100),(R (R Z2672 u36 36) u56 56),Z3952⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R (R u120 Z2911 120) u128 128),Z4072⟩⟩,⟨⟨Z400,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2330,(R Z3261 u128 128)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u27 Z1560 27),(R u108 Z2474 108),Z3742⟩,⟨(R Z983 u91 91),Z1808,(R u100 Z2689 100),Z3996⟩,⟨(R u21 Z1140 21),Z2026,(R u121 Z2938 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u121 Z2943 121)⟩,⟨Z406,(R (R Z1441 u76 76) u91 91),Z2341,Z3319⟩,⟨(R u12 Z788 12),(R u27 Z1566 27),(R u121 Z2516 121),Z3774⟩,⟨Z992,(R u108 (R u100 Z1853 100) 108),(R u37 (R u21 Z2710 21) 37),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1213,(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨Z478,Z1496,Z2367,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1637,Z2591,Z3872⟩,⟨Z1030,(R u101 Z1890 101),(R u120 Z2793 120),Z4025⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,(R u57 (R u27 Z1239 27) 57),Z2181,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1521,Z2387,Z3551⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),Z2642,Z3916⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z2849,Z4044⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4167,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1328,Z2276,Z3211⟩,⟨Z722,Z1544,Z2420,Z3661⟩,⟨Z943,Z1782,(R u120 Z2678 120),Z3958⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),(R u57 Z2927 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1169 85),(R u120 Z2053 120),(R u121 Z2975 121)⟩,⟨(R u12 Z460 12),(R (R Z1445 u76 76) u91 91),Z2345,Z3325⟩,⟨Z792,Z1583,Z2551,Z3810⟩,⟨Z1001,(R u108 (R u100 Z1859 100) 108),(R u101 (R u85 Z2736 85) 101),Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1218 120),Z2117,(R Z3100 u128 128)⟩,⟨Z492,Z1504,Z2371,Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),Z2598,Z3901⟩,⟨Z1039,(R u101 Z1895 101),Z2797,Z4029⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4149,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z654,Z1529,(R u15 Z2391 15),Z3604⟩,⟨Z923,Z1732,Z2646,Z3943⟩,⟨(R u85 Z1069 85),(R u101 Z1938 101),(R u120 Z2889 120),Z4049⟩⟩,⟨⟨Z332,Z1337,(R u101 Z2304 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1551,Z2437,Z3668⟩,⟨(R u27 Z954 27),(R Z1788 u36 36),Z2682,Z3984⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2931 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1187,(R u120 Z2057 120),(R u121 Z2979 121)⟩,⟨Z469,(R u21 Z1455 21),Z2349,Z3352⟩,⟨(R u12 Z796 12),Z1606,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),Z2753,Z4015⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1223 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z504,Z1512,Z2375,Z3519⟩,⟨Z894,Z1659,(R (R Z2616 u59 59) u179 179),Z3907⟩,⟨(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56),Z4035⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4156,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1288,(R u108 (R u100 Z2251 100) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z681,Z1536,(R u15 Z2398 15),Z3635⟩,⟨Z927,(R u100 Z1750 100),Z2656,Z3948⟩,⟨(R u21 Z1077 21),Z1958,(R u120 Z2908 120),Z4069⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3691⟩,⟨Z969,(R u100 Z1799 100),(R u120 Z2686 120),Z3991⟩,⟨(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z2935 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,(R u57 Z2074 57),(R u121 Z3026 121)⟩,⟨(R u12 Z473 12),(R u85 Z1475 85),Z2359,Z3385⟩,⟨Z819,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3825⟩,⟨Z1017,(R u37 Z1879 37),(R Z2777 u56 56),Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1227 120),(R u108 Z2156 108),(R u121 Z3132 121)⟩,⟨(R u12 Z576 12),Z1516,Z2382,Z3525⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),Z2636,Z3911⟩,⟨(R u21 Z1057 21),(R u37 Z1908 37),(R u120 Z2839 120),Z4040⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4160,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2261 108),(R Z3207 u128 128)⟩,⟨(R Z695 u142 142),Z1540,(R u15 Z2402 15),Z3644⟩,⟨Z932,Z1755,(R u120 Z2674 120),Z3953⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R u57 Z2923 57),Z4073⟩⟩,⟨⟨Z402,Z1431,Z2332,(R Z3262 u128 128)⟩,⟨(R u15 (R u12 Z783 12) 15),(R u15 Z1561 15),(R Z2485 u128 128),Z3745⟩,⟨(R Z986 u91 91),Z1817,(R u120 (R u100 Z2690 100) 120),Z3997⟩,⟨(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2939 121),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
