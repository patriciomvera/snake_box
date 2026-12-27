import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (lf 35736342700049) (lf 139100906021045) (lf 12986944728738600452128)) (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 680003) (lf 16040911055)) (node (node (lf 29138736029701) (lf 17046683683) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 5436448781) (lf 1711436586065559612)) (node (node (lf 828750302635278472) (lf 15436636262) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925158) (lf 1761367) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 1008911880453062808) (lf 35738356244535) (lf 130307497435301)) (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483373) (lf 15369543813) (lf 1007699)) (node (node (lf 10537312389) (lf 139649252048936) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 7449862223) (lf 140203773386943)) (node (node (lf 981886983818403986) (lf 125358687682646) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703129) (lf 6241869851) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (lf 88255274378863047984037892) (lf 96111964126363120197550110) (lf 1108016365720617126)) (node (node (lf 9961593105863934074886) (lf 14362001438) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 127008023109831) (lf 17114800375)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 53331750363153) (lf 3416479)) (node (node (lf 846764701413228692) (lf 16644866148) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228341787) (lf 12839492372788972978204) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 125353990062096) (lf 22541666164743) (lf 22541666164743)) (lf 56628540153895) (lf 1441187618913386528) (lf 13429720636300764741676)) (node (node (lf 1812127763) (lf 1335363) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 114362699776136) (lf 8523849851)) (node (node (lf 963853893275631750) (lf 125357211287616) (lf 963853893275631750) (lf 963853893275631750)) (lf 103915996881045) (lf 8265082710607389065360) (lf 3211543)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 139101174472885) (lf 15101313232)) (node (node (lf 110511187370117) (lf 15771828248) (lf 110511187370117) (lf 110511187370117)) (lf 92919941079177) (lf 1728707) (lf 16040714415)) (node (node (lf 86321931657363) (lf 105564391079976) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 15906513101) (lf 16980590828)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 1540282755446259734) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 417827) (lf 35738356211743) (lf 1062975421309026468)) (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 1433773) (lf 56630687899719) (lf 1666398938913718322)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 16040730831) (lf 1148555359906676926)) (node (node (lf 51129237069845) (lf 16644751446) (lf 51129237069845) (lf 51129237069845)) (lf 136901614280857) (lf 14967070875) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 99517145063557) (lf 140200686117047) (lf 6912811049)) (node (node (lf 44533509398537) (lf 1925150) (lf 44533509398537) (lf 44533509398537)) (lf 7315234829) (lf 7896134315035445444742) (lf 17114783975)) (node (node (lf 47832446984199) (lf 125356540198966) (lf 47832446984199) (lf 47832446984199)) (lf 6863008549520194945170) (lf 15101206735) (lf 3547567)) (node (node (lf 34636696870935) (lf 15772467302) (lf 34636696870935) (lf 34636696870935)) (lf 12685107355) (lf 53332690034719) (lf 3506497))) (node (node (node (lf 40133852209157) (lf 85772107743256) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 106115691323553) (lf 16980484301)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 12175328519692063703106) (lf 8523833403)) (node (node (lf 10330320810210796666888) (lf 16644571200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 12470404365078690807826) (lf 3424537)) (node (lf 18144022437905) (lf 35738221912093) (lf 140202833862871) (lf 3277139)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 103915996946589) (lf 123709957996704)) (node (node (lf 110512261177481) (lf 10469228572) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222793) (lf 13758963909) (lf 9372022478413690945710)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (lf 11215841098488869093392) (lf 15906480269) (lf 16980476092)) (node (node (lf 10404369013426501156891) (lf 117661166649416) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297269) (lf 1108007568553951430) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 1466531) (lf 69823350956063) (lf 61029808365607)) (node (node (lf 95118293049477) (lf 286750) (lf 95118293049477) (lf 95118293049477)) (lf 1532079) (lf 98530627489893313900199942) (lf 2023603)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 16040845519) (lf 3187075)) (node (node (lf 51131384569877) (lf 126458870415456) (lf 51131384569877) (lf 51131384569877)) (lf 136901614182553) (lf 68725987057755) (lf 3408183))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 1144019871287689390) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 11274616867) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 5436416071) (lf 16577781943)) (node (node (lf 100615582834835) (lf 16644489270) (lf 100615582834835) (lf 100615582834835)) (lf 1387137825643986964) (lf 14027432137) (lf 3293453)) (node (node (lf 52231030431767) (lf 2031723) (lf 52231030431767) (lf 52231030431767)) (lf 12550824091) (lf 69825498701903) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 869299194305118384) (lf 139104127590573)) (node (node (lf 14161240211) (lf 15302156388) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 1695939) (lf 17114816731)) (node (node (lf 1261025489527685128) (lf 13423370312) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036711958) (lf 14698602707) (lf 3195163)) (node (lf 53328528793617) (lf 68723570810925) (lf 1144037465621479630) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 7084401006900703232156) (lf 8634112179769926238370)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 828755251310133384) (lf 13490495621) (lf 130857723101360)) (node (node (lf 99516071190661) (lf 11275165736) (lf 99516071190661) (lf 99516071190661)) (lf 12953460911) (lf 6376005711) (lf 1720444884831944766)) (node (node (lf 120407060603027) (lf 16644636744) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 1108007568553853078) (lf 3260715))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 34638307647519) (lf 1108016365720846534)) (node (node (lf 17043571204103) (lf 12214255646) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 113812943986823) (lf 1859795)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 3959873587) (lf 53331750412361) (lf 3260675)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 9150418326558640242840) (lf 53332555702301) (lf 3391803))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 8412526040113556504708) (lf 1441187619047702576) (lf 2056427)) (node (node (lf 7674638256168252833928) (lf 12214255651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 114362699792580) (lf 16712122552)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995749) (lf 15101206729) (lf 3522833)) (node (node (lf 86441664369572614550798350) (lf 17046683755) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738222026805) (lf 52232909938719) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (lf 127005875298439) (lf 869298094524989600) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 2031651) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 1053962173398220994) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 1720468) (lf 3391773)) (node (lf 53328528777241) (lf 106115557187765) (lf 53332689952801) (lf 3490139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 139100906021021) (lf 1585320401457250336)) (node (node (lf 92918464454789) (lf 125354526933016) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 811075) (lf 16040911023)) (node (node (lf 29139004465157) (lf 17046986878) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 7315628109) (lf 14020088513050138345532)) (node (node (lf 828750302635262088) (lf 1925187) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653869361651925142) (lf 1540282755446358086) (lf 3408159))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 1008911880453062800) (lf 35738356244511) (lf 129757741859012)) (node (node (lf 9887797121271134789636) (lf 117658213859356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 483375) (lf 8412634141899923931268) (lf 1007667)) (node (node (lf 12147990677) (lf 100067638165556) (lf 12147990677) (lf 12147990677)) (lf 12953460909) (lf 7449731087) (lf 1148555360443678942)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 136902151184565) (lf 6376087579) (lf 3326257))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 106115691405495) (lf 9076870067985174806694)) (node (node (lf 96216999387271) (lf 15033171998) (lf 96216999387271) (lf 96216999387271)) (lf 4094009381) (lf 118211393151111) (lf 16712130791)) (node (node (lf 30238650327047) (lf 109963377180726) (lf 30238650327047) (lf 30238650327047)) (lf 12550856883) (lf 12396576851988690042896) (lf 3449251)) (node (node (lf 846764701413228684) (lf 138553766936676) (lf 846764701413228684) (lf 846764701413228684)) (lf 94905178124558541550665754) (lf 1826911) (lf 3408193))) (node (node (node (lf 40133852209159) (lf 126453501706256) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 106115691421881) (lf 16980484325)) (node (node (lf 82814444134824463330082835) (lf 1597603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719375) (lf 647245) (lf 8389615707)) (node (node (lf 963870385950048390) (lf 126456722931776) (lf 963870385950048390) (lf 963870385950048390)) (lf 846777897163571364) (lf 1728595) (lf 3277079)) (node (lf 18144022470673) (lf 35738221977645) (lf 123710025195735) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 106115557073053) (lf 123709957996704)) (node (node (lf 110512261111941) (lf 16644243480) (lf 110512261111941) (lf 110512261111941)) (lf 101716705222823) (lf 1859779) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 11274838056) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 14027432077) (lf 139105000063164)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719541) (lf 12617996332616565440534) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 811043) (lf 69823350956087) (lf 129757741613220)) (node (node (lf 95118293082253) (lf 16644276252) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 47833655336967) (lf 2056439)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 11879653521) (lf 14027448463) (lf 1148553160883421374)) (node (node (lf 51131384569883) (lf 138552827412566) (lf 51131384569883) (lf 51131384569883)) (lf 106115288604825) (lf 14698569883) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 125906229469349) (lf 140200686117039) (lf 6778593321)) (node (node (lf 82209907356971112272592904) (lf 2031646) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686309) (lf 8486430125394151096454) (lf 17114783959)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 123709085573265) (lf 3383707)) (node (node (lf 52228882915351) (lf 16644882534) (lf 52228882915351) (lf 52228882915351)) (lf 16845873339) (lf 53332690001999) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 10200793112) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 106115557171361) (lf 16980484269)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 4228243471) (lf 1695949) (lf 17114833147)) (node (node (lf 10330320810210796666888) (lf 138551351017536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163456660) (lf 1761491) (lf 3473689)) (node (lf 35736342749209) (lf 68723839311917) (lf 140202833862863) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 123708011454621) (lf 139100905971885) (lf 15101198496)) (node (node (lf 110512261243017) (lf 10940022812) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 125907840344261) (lf 16040960209)) (node (node (lf 86321931657349) (lf 123156577386536) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 1062963875027648652) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 123158724870216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719529) (lf 999917328870719638) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 1859747) (lf 34638576148511) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 1335326) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925295) (lf 98531217785703672605851654) (lf 2056419)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 14966972559) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 15033262176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084382990303170461848) (lf 53332555816989) (lf 3424567))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 6641602578041397330052) (lf 1144019321196298414) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 11275624488) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 5436416009) (lf 16577650871)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 15101206733) (lf 3326221)) (node (node (lf 52231030431759) (lf 2031851) (lf 52231030431759) (lf 52231030431759)) (lf 16845856923) (lf 53332689936415) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 98966247473176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774343) (lf 869299194305118368) (lf 9298226494919463764140)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1794255) (lf 17114816699)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396146124410372118) (lf 14430134419) (lf 3244315)) (node (lf 53330676293663) (lf 68723570810909) (lf 1144036915530088654) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 9298023808194401632412) (lf 1876069)) (node (node (lf 15944059559941) (lf 105563585773596) (lf 15944059559941) (lf 15944059559941)) (lf 828759099802173576) (lf 125907571875973) (lf 130857723101360)) (node (node (lf 10268876933) (lf 15771959336) (lf 10268876933) (lf 10268876933)) (lf 11879702673) (lf 7449747535) (lf 1720444884026638398)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 9076798001593970114710) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (lf 55528894308389) (lf 69823216672815) (lf 1108016365720846502)) (node (node (lf 25840603766799) (lf 12885426206) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 127008023060679) (lf 1859763)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 53331750412305) (lf 3293443)) (node (node (lf 103914386186389) (lf 139653010145376) (lf 103914386186389) (lf 103914386186389)) (lf 9150449853405433495704) (lf 68725987057693) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 1441187619047702560) (lf 1941613)) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 936859236700815496) (lf 16712122552)) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447589) (lf 123709085524113) (lf 3358995)) (node (node (lf 86441664369572614550765582) (lf 17047576702) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026781) (lf 69825364451359) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 6715398561535624495238) (lf 1597507) (lf 69826438094895)) (node (node (lf 29139004465171) (lf 2031779) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1679437) (lf 68726792364093)) (node (node (lf 720660063086346376) (lf 15301640259) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107859607) (lf 14094467220) (lf 3440925)) (node (lf 35736342732817) (lf 106115557187741) (lf 1585320401457348688) (lf 3178845))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 106115557138605) (lf 1585320401323032608)) (node (node (lf 110510650499205) (lf 126454038577176) (lf 110510650499205) (lf 110510650499205)) (lf 2751782921) (lf 1614019) (lf 17114718415)) (node (node (lf 10182728842672787832836) (lf 98967321215016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622121) (lf 7315496973) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 2031683) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 1540282755446358038) (lf 3490079))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 303139) (lf 69823350956091) (lf 129757741858980)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 876591) (lf 1630279) (lf 811091)) (node (node (lf 12147925125) (lf 105565196386356) (lf 12147925125) (lf 12147925125)) (lf 11879686289) (lf 14027448519) (lf 1148555360443678910)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 95119098552453) (lf 140200686117051) (lf 6913040457)) (node (node (lf 113261375783055) (lf 15301640222) (lf 113261375783055) (lf 113261375783055)) (lf 7315234853) (lf 127007486173319) (lf 16712130775)) (node (node (lf 47830836371463) (lf 117659958689846) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 123709085573321) (lf 3457285)) (node (node (lf 846763051944411276) (lf 139653278580836) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819341499) (lf 53332690034775) (lf 3440961))) (node (node (node (lf 13745036271621) (lf 16644177936) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137479) (lf 106115691421857) (lf 15906676941)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 745549) (lf 8389615675)) (node (node (lf 1253401) (lf 12885778496) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 6107619411) (lf 3375385)) (node (lf 35736342749213) (lf 35738221977629) (lf 140202833862875) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 139101174472877) (lf 15101313184)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 1613893) (lf 140203773452463)) (node (node (lf 10268876947) (lf 13087604776) (lf 10268876947) (lf 10268876947)) (lf 35737416572945) (lf 15906480325) (lf 16980590780)) (node (node (lf 10404224882845128286226) (lf 17046683715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 122609976533143) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 1351843) (lf 35738356146207) (lf 1892455)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 56630687948871) (lf 2023651)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 14966972615) (lf 9408965512754617893054)) (node (node (lf 51129505521685) (lf 139652339056726) (lf 51129505521685) (lf 51129505521685)) (lf 136902151184553) (lf 16846119067) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 125905424130181) (lf 140200551866551) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 16912449566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 8486466157489704943750) (lf 17114783927)) (node (node (lf 84023517438318590189256710) (lf 12214689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136125476) (lf 14027448465) (lf 3178761)) (node (node (lf 52231030431771) (lf 138553901154406) (lf 52231030431771) (lf 52231030431771)) (lf 12819325083) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 10200834072) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 106115557105825) (lf 15906480301)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 1794253) (lf 16980599003)) (node (node (lf 1261025489527685140) (lf 139650862661696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1499191) (lf 1794259) (lf 3490073)) (node (lf 53328528793625) (lf 68723839311901) (lf 140202699612375) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 106113677861009) (lf 139100905971869) (lf 6913040483)) (node (node (lf 7379382255801213173892) (lf 92369446043676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828759099802173604) (lf 112713432342661) (lf 15973843152)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 1695823) (lf 1720444884832075870)) (node (node (lf 10404369013426501148690) (lf 125357748158536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719513) (lf 1108007568553951382) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 69823216705591) (lf 13208364209366475784230)) (node (node (lf 918828892453707908) (lf 11274616862) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532067) (lf 118211393167559) (lf 2056403)) (node (node (lf 47830836387863) (lf 15772057652) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 16040714383) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 15772418144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9150449853405433594024) (lf 68725718605853) (lf 3506487))) (node (node (node (lf 11208417415) (lf 9663922192) (lf 11208417415) (lf 11208417415)) (lf 8412490009117514285188) (lf 1581121) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 12101424440460528091144) (lf 2040054)) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (lf 1387141674136010772) (lf 123709085556881) (lf 3211535)) (node (node (lf 86441664234464075638292494) (lf 16912449643) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 869299194305052832) (lf 1957999)) (node (node (lf 1220629) (lf 15436374118) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 1925327) (lf 16846119099)) (node (node (lf 88520954929289) (lf 14362894422) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973036613654) (lf 14698569875) (lf 3293467)) (node (lf 18143888220177) (lf 68723570745373) (lf 1843297) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 864779649611399312) (lf 9298010295745849426076) (lf 13134568224772871192612)) (node (node (lf 24740152582149) (lf 10469531676) (lf 24740152582149) (lf 24740152582149)) (lf 828759099802157192) (lf 15369609413) (lf 15973613744)) (node (node (lf 12147957909) (lf 16644374568) (lf 12147957909) (lf 12147957909)) (lf 106114751766697) (lf 5436465167) (lf 14093884496544365527102)) (node (node (lf 102265051635858) (lf 139651399532616) (lf 102265051635858) (lf 102265051635858)) (lf 136901614297241) (lf 1794139) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 55528894341157) (lf 69823216672799) (lf 1071983720075411622)) (node (node (lf 43432789811215) (lf 548894) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 118210990497927) (lf 1728691)) (node (node (lf 30238650327059) (lf 105565330604086) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 53331750395977) (lf 3326211)) (node (node (lf 103914654638229) (lf 126459138850916) (lf 103914654638229) (lf 103914654638229)) (lf 9150449853405299277976) (lf 68725718491165) (lf 3211583))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 11806208975238779502624) (lf 68726792429645)) (node (node (lf 1543675923) (lf 12885426211) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 110514207752328) (lf 2039992)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447573) (lf 14027399313) (lf 3178773)) (node (node (lf 86441664369572064459407374) (lf 16913465468) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723839311931) (lf 69825364418591) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 8486285992611741450374) (lf 565315) (lf 13503516619794991923246)) (node (node (lf 15944596496389) (lf 16912449571) (lf 15944596496389) (lf 15944596496389)) (lf 12819226767) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 828750302635278484) (lf 15302418532) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 14094467220) (lf 3490077)) (node (lf 53328528777233) (lf 139101174472891) (lf 12986944728738600452128) (lf 3277149))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 106115557138589) (lf 123710025113761)) (node (node (lf 92919001325701) (lf 10201423896) (lf 92919001325701) (lf 92919001325701)) (lf 3288670217) (lf 1630403) (lf 17114718383)) (node (node (lf 10182836931262867980292) (lf 100066832859176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737416622097) (lf 14027432133) (lf 139105067180221)) (node (node (lf 17044376608787) (lf 2031811) (lf 17044376608787) (lf 17044376608787)) (lf 9076653869361651826838) (lf 1540278906820018198) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 319523) (lf 35738356211759) (lf 125909249589412)) (node (node (lf 95117487743109) (lf 125354795368476) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318609442) (lf 47834058006599) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 14966989007) (lf 1148555360443547838)) (node (node (lf 33537051025429) (lf 15772336214) (lf 33537051025429) (lf 33537051025429)) (lf 136901614280873) (lf 16846151899) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 125905692598437) (lf 106115691372719) (lf 6913040425)) (node (node (lf 113261375774854) (lf 15435874334) (lf 113261375774854) (lf 113261375774854)) (lf 7315365933) (lf 127008023044231) (lf 16712130743)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 14027448521) (lf 3514795)) (node (node (lf 846764701413179532) (lf 15435915366) (lf 846764701413179532) (lf 846764701413179532)) (lf 12685107379) (lf 69825498701915) (lf 3473729))) (node (node (node (lf 22541666164741) (lf 138548129792016) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 106115691389089) (lf 15906676909)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 745551) (lf 8523833435)) (node (node (lf 13745439023113) (lf 15772155968) (lf 13745439023113) (lf 13745439023113)) (lf 828761849185206420) (lf 5839151123) (lf 3408153)) (node (lf 53328528793629) (lf 68723839311925) (lf 123710025162959) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 139101174472861) (lf 123709957996704)) (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 11953832472922519257092) (lf 140203773255855)) (node (node (lf 10537312403) (lf 109962437656616) (lf 10537312403) (lf 10537312403)) (lf 11215908654132681343016) (lf 13758931085) (lf 139105000063164)) (node (node (lf 10404368998033204142098) (lf 17047249022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 135804653068439) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (lf 1368227) (lf 69823350956079) (lf 6912794663)) (node (node (lf 112711552868493) (lf 139648446742556) (lf 112711552868493) (lf 112711552868493)) (lf 1433763) (lf 56630687883271) (lf 2023635)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 16040714439) (lf 3162371)) (node (node (lf 33537050976269) (lf 125359358771296) (lf 33537050976269) (lf 33537050976269)) (lf 136902151184537) (lf 1126021967331868826) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 125906229502117) (lf 140200551833775) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 17046683678) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 1646665) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 15772074038) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136125460) (lf 123709085556937) (lf 3244301)) (node (node (lf 34636696838159) (lf 139653412798566) (lf 34636696838159) (lf 34636696838159)) (lf 16845889723) (lf 53332690001951) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707719) (lf 7121298999747529801888) (lf 139104127590605)) (node (node (lf 14161207443) (lf 15301640227) (lf 14161207443) (lf 14161207443)) (lf 7449468943) (lf 1925325) (lf 16980598971)) (node (node (lf 1261021641035644936) (lf 13422362691) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036711974) (lf 1728659) (lf 3522841)) (node (lf 35736342749201) (lf 33538661785629) (lf 140202699579599) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 139100905906333) (lf 15504023779)) (node (node (lf 7379454313395251101828) (lf 98966515908636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 792726454291169416) (lf 15369576645) (lf 15973843120)) (node (node (lf 10537345173) (lf 126455112319016) (lf 10537345173) (lf 10537345173)) (lf 106114751783057) (lf 5436465223) (lf 1720444884832075838)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 1108003719927611542) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078370853) (lf 69823216705567) (lf 131407143297191)) (node (node (lf 1171471) (lf 12080021534) (lf 1171471) (lf 1171471)) (lf 1053944579064430754) (lf 127007486189767) (lf 2056371)) (node (node (lf 30238247673863) (lf 16644472884) (lf 30238247673863) (lf 30238247673863)) (lf 3557187603) (lf 1712209) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 16644833376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9150449853405433594008) (lf 68725987057741) (lf 3522871))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 8412526037914533249156) (lf 11806208975238779502624) (lf 1925347)) (node (node (lf 7674638256168252850312) (lf 12080930868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 110514274869385) (lf 16712122552)) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (lf 101716973740181) (lf 14027432081) (lf 3457297)) (node (node (lf 86441664369572614550798358) (lf 16913358972) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 69825364451415) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 127005875364007) (lf 869299194036617376) (lf 69826438291535)) (node (node (lf 15944596496403) (lf 1925283) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 1794243) (lf 9372081034554964132026)) (node (node (lf 101715631349909) (lf 15033172035) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579116744491030) (lf 1720516) (lf 3326235)) (node (lf 35736342732825) (lf 95509714830349899919622172) (lf 53332690051105) (lf 3359067)))) (node (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (lf 1008894837687255184) (lf 1564735) (lf 130307497681093)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 385069) (lf 13758931077) (lf 15839396016)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 11879686313) (lf 7449731143) (lf 140204578824415)) (node (node (lf 119857237680274) (lf 123159664394326) (lf 119857237680274) (lf 119857237680274)) (lf 106115288703145) (lf 6376104027) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 55528894275589) (lf 69823216607263) (lf 1108012517094375590)) (node (node (lf 43432789794823) (lf 13422362654) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 127007083520135) (lf 1126035161941164210)) (node (node (lf 47830836371475) (lf 12214362166) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 53331750395921) (lf 3350935)) (node (node (lf 720662262378037388) (lf 15772450916) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228358203) (lf 12839366271999406604316) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 109960827043856) (lf 13745036271623) (lf 13745036271623)) (lf 30239321546759) (lf 1441187619047604256) (lf 68726792429613)) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 114362699792520) (lf 2056315)) (node (node (lf 819738705199775878) (lf 123158187999296) (lf 819738705199775878) (lf 819738705199775878)) (lf 101716973625493) (lf 15101206673) (lf 3277077)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 69825364353055) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 8486322024707295297670) (lf 581699) (lf 17114718439)) (node (node (lf 29139004497941) (lf 16912769148) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 7315529805) (lf 1711436586065690684)) (node (node (lf 828746454143238280) (lf 15435874371) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010591510958326464662) (lf 1605780) (lf 3522845)) (node (lf 53330676293661) (lf 103916399665309) (lf 1585320401457348640) (lf 3293533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7944f1c42908b5 0x279e254858293cb 0x27a625685cb0b05 0xe1a4f5c3d70e1d) (w 0x202a1bfc37f0d62 0x17fc1c3c7691066 0x27be19e838293db 0x10f44f8c6e10e31)) (q (w 0x111422582b693e7 0x27d63508718888b 0x1622409c83d1025 0x27de3b2874b0fd6) (w 0x27ee2e789f982e2 0xd924fec5cf0b11 0x17bc2c849ff8742 0x211c3f54a018d96))) (q (q (w 0x281642387ae9407 0x5b41b88a078eca 0x17544f94a098666 0x282e41e883a93e7) (w 0x283e37e8a0d9012 0x19742db8a118bfe 0x10ec12e836e9427 0x1e243cb8241054e)) (q (w 0x1cbc39a87310e6e 0x1aec31d47898006 0x1ad43914a158d62 0xcc2514a178d5e) (w 0x1c242bb85790cc6 0x68a50cc56d0dda 0x6fc0e381a38792 0x16145018764837f)))) (q (q (q (w 0x287603681711437 0x287e38c86a306e1 0x1d0c3a3884b0f6a 0x2472510c7ef0fe6) (w 0x1d403d8865061a 0x289635385849447 0x1c24513c6b50af1 0x28ae19983709453)) (q (w 0x1bac3844a2d828e 0x28c63658594945f 0x20e4519c8471089 0x17743808719146b) (w 0x51c2c34a378dc2 0x164c35785989473 0x16662f384b50b27 0x28ee09284990af5))) (q (q (w 0x3fc1a74a3d8d6a 0x290635383e5147f 0x2422521c13513f9 0x1c22522c9690762) (w 0x20f43bc4a478d56 0x2926375870c8ef3 0x1dea525c11d0af1 0x1f0a3bdc7a91066)) (q (w 0xebc5224a4d907a 0x29461d686dc949f 0x24723edc8370fb5 0x29165228a4f0756) (w 0x2922527c5590c11 0x211c4034a538812 0x180c52bc84514ab 0xe941d4891c94b3))))) (q (q (q (q (w 0x1ea641987a8874b 0x188a52dca050f49 0x1faa52ec4970cc6 0x297e2c18a5594aa) (w 0x1f24406c80f1019 0x1174531c60314c3 0x299e52687a694cb 0x222a534c4bb0b2d)) (q (w 0x29144388877075a 0x29b6350871494d7 0x24da537c4910aed 0xe961d289050762) (w 0x1c62538c6eb0e15 0xe9c36e4a738856 0x29de42387c094eb 0x52a3b8c8370ee1))) (q (q (w 0x28143e0414b8ec2 0x1f143d483548ec3 0x47444b4a7988ae 0x29ee3588364912f) (w 0x15fa53ec31d056d 0x15643094a7f8922 0x2a0e08e89049503 0x24da542c6c70db5)) (q (w 0x198c3884a87823a 0x1df63a3877c9513 0x1f82545c24b0539 0xa9c274879b100a) (w 0x2a3e36286d8951b 0x2a46088834106c9 0x5a549c111002d 0x107c1c14a95897a)))) (q (q (q (w 0x2a66204870c952f 0x1e76153873f0f39 0xe0a54dc56b0af1 0x27d42c14a9d8d9a) (w 0x2a8620a870c953f 0x225a551c6ef056d 0x141c26f4897822e 0xb2c15b4aa589ba)) (q (w 0x2aa641e87a6954f 0x261e47d8987002d 0x1eaa555c6690e21 0x43c2bf4aad901e) (w 0x17343014aaf8922 0x2ace22682b69563 0x117c53bca771089 0x2ade5338460956b))) (q (q (w 0x2a5255cc3a70dad 0x8bc14c4a95890e 0x211c40a4abb845a 0x2af63738718902b) (w 0xe1255fc6630d29 0xa9a560c6af0d7a 0x1b0436c479b8f36 0x2b1629786909587)) (q (w 0x16ba563c50d0d29 0x1612564c5750332 0x1fac4228acb93ea 0x16ec0db47eb8e96) (w 0x2b3e3698384959b 0xa6a568c2d50d2d 0x103c23c4ad38652 0x1d8422d4ad58416)))))) (q (q (q (q (q (w 0x1d2c3d7837295af 0x1ea63d4883e95b3 0x2a4a41fc3550e02 0x16ec3804a93824a) (w 0x2b76047818095b7 0x20e256fc56b0b29 0x10ac380836f140a 0x10ac1b74ae18dc2)) (q (w 0x2b963e0845a95c7 0x2b9e2158ad706dd 0x116c526ca4d1075 0x2bae089818295d3) (w 0x1edc2c587490fe9 0x2bbe24b862695db 0x1382578c6f50d7d 0x207a579c4910aa2))) (q (q (w 0x2bd633e84e90fb6 0x1d1c42587f3153d 0xdbc3d987b50e86 0x1fba3a1c42b0b9a) (w 0x1fbe42587479066 0x1a8c3538a730b06 0x117a3a1c5cd0e86 0x1f5254fc1f30862)) (q (w 0x1bac39147d59066 0x212c41987b295ef 0x2be638c836f0f67 0x1cd2428c06f10a1) (w 0x2bee00187971062 0x10062008413056d 0x1c02507ca0f0bf5 0x1c0257ec7411076)))) (q (q (q (w 0x2c063028aff941a 0xd9a581c3330699 0x17342c14b05867a 0x2c26199836e960f) (w 0x2c2e2018417056d 0x180c586ca570e31 0x1cf2587c4310baa 0xd04079473d8e7e)) (q (w 0x2c461a186be8e7f 0x1ed43f9c80f0fe5 0x2c561a182b69627 0x1c0258bc42b1611) (w 0x28343024b198dc2 0x2c7622184729637 0x2c7e2ff8a6108b5 0x11d252fca5f0bfd))) (q (q (w 0x2ba43804b2187ae 0x2c96533845a9647 0x19b427c4b27869e 0x121c34e86970a4a) (w 0x2cae57f85fe9653 0x2cb634e82cf0d29 0x1b52597ca550bfd 0x2c4c2c44b318d86)) (q (w 0x1a5459686729667 0xbc4145827a966b 0x2cde37982b68517 0x118459cca4d0dfd) (w 0x2c4c1b94b3b87ce 0x4ec1998589167b 0x27ee09a89fa967f 0x1dba5a0c0f50389))))) (q (q (q (q (w 0x196c34b476f8e92 0x1cdc39a80029687 0xbdc17884708e6b 0x27b64f681728e6f) (w 0x19ca5a2c5370d29 0x2d1e34b869d0a12 0x2bc25a4c06b02e1 0x196c34c4af18ae2)) (q (w 0x9dc58a83829697 0xcf41b14b4d845e 0x1ede3a487b6969f 0x1eb25a8c26d056d) (w 0x2bec15347498e92 0x1e5e3cb82a68f5b 0xada3eec7dd09d1 0xffc15b4afb87f2))) (q (q (w 0x293438244118822 0x1e9c41e876696a7 0x2d5e168836496ab 0x29ca3ebc8290fad) (w 0x21145718b598d46 0x180c403874b0f5e 0xe1c302474b840a 0xe444f747af82e6)) (q (w 0x2d6e3388624908b 0x1c625aec13306e9 0x281c0b84b5f8d46 0x1cc4397800296c3) (w 0x1cc621e8b5c8e5f 0x161a5b1c1f90bfd 0x4ec1998b3d967a 0x2d9e094858896cb)))) (q (q (q (w 0x27ea59bc659166d 0x20cc3b449fb83da 0xf525b4c7c50ed3 0x10a41ba4b6b8686) (w 0x2dbe375872496db 0x22e2145c22f0515 0x2d541a84b71826a 0x2dd6034817296e7)) (q (w 0x15e25bbc33306e5 0x123426a4b7981ea 0x1b6a5bec57d16f7 0x1b0c36d4b7f8722) (w 0x2e0e25086269703 0x1a625c2c6a70b0d 0x2da40b84b878c42 0x2e2e0388b8988c2))) (q (q (w 0x2c8a5c6c07102e1 0x5ca5c7c6e10856 0x4cc56c4b918202 0x2e5635187009727) (w 0x1e9c41d8b97869e 0x2ab41a747418e82 0x295430147a78eda 0xe5c36d483b8b12)) (q (w 0x2e66250857e955b 0x24825cdc28708c1 0x1afa5cec9110b9a 0x2e5a5cfc56f068a) (w 0x1b6a5cbc8410f56 0xebc36d4ba18762 0x2e961d886dc9747 0xd325d3c4291611))))))) (q (q (q (q (q (q (w 0x79c5954b25964a 0xf4435f4ba987e6 0x14f42fd43d187a6 0x13a43ed880287a7) (w 0x200e1d486da8fb7 0xd3a57dc40515f5 0x12342bf4bab94b6 0x2ebe2b5857a975b)) (q (w 0x2ec61f681f708c1 0x2ece2ee84310e31 0x2ed634e85090d2d 0x162217cc2f9018d) (w 0x11125dbc4a90bba 0x2ee623984790642 0x1c2c35b82cb06c5 0x156c26d4bbb859e))) (q (q (w 0x6240c58a8c89b7 0xaa41558450977b 0x1c0028160977f 0x2f0e34682b69783) (w 0x16425e2c5e70b21 0x165a5e3c5710bc6 0x2f26369815b0ae6 0x261a5e5c56b0b2d)) (q (w 0x1ac42f4bcd82b6 0x102c15b4bcf80e2 0x1dbc0b543fb87f6 0xcfc12a836297a3) (w 0x84c23c4bd38556 0x15c02c838497ab 0x19dc33c8a8c97af 0x2a4e2438a9297b3)))) (q (q (q (w 0x11da5edc6170c75 0x111c1fd4bdd8632 0x2c725efc47708f2 0xc8c18c82b707f6) (w 0x4741b34b1d97be 0x2f8e2a7861297c3 0x184240cc8291031 0x179c3084be58a92)) (q (w 0x2245754be78a92 0x2fa605d8bbc95d7 0x61c05c80bb0f59 0x78c0eb81db0312) (w 0x61e25286428173 0xada0c4c02b0afd 0x11e422184470646 0x9dc1c04beb88e6))) (q (q (w 0x2fbe22182b697db 0x2fc636684490701 0xbdc1be805504f5 0x2fd6331870a97e7) (w 0x18fa553c2f3154d 0xcfc5534bf7809a 0x2fe623c836506d6 0x1c5a5fdc11d0af5)) (q (w 0x1acc3924bfd9092 0xd9a5ffc6c90c86 0x15ac5fd4c018d76 0x300e2ac869c97f7) (w 0xa602c5110169 0x9844e5473d8e7a 0x3026364863a980f 0x2bea605c5e30b25))))) (q (q (q (q (w 0x9e41c24c0d8632 0x11dc2238afa981f 0xf142284c1188f2 0x28de2188a369827) (w 0xd9a559c44f1565 0xbec1c04c1584a2 0x27bc17b8384982f 0x29dc38d4c19867a)) (q (w 0x2fb63688bec9837 0x304e4f78c191825 0x58a5abcb5706cd 0x162a60cc007000a) (w 0x1f2a60ec84d0fe6 0x213c22e87cb8f9a 0x308655989ee983f 0x1612611c02d038d))) (q (q (w 0x1b842ee8bb30fde 0xcf46098364984b 0x30863668c209827 0x27be22486cd13dd) (w 0x952613cb370e49 0x30a61b3857b092e 0xe02615c55909bd 0x20cc40b4c2d80aa)) (q (w 0x8b41188be0902f 0x199424986229067 0x30c62e1860c985f 0x30ce20683fd056d) (w 0x30d615482b10839 0x18e261bc6b70e49 0x307c5d94c398c2e 0x1e1a60fc4310dc2)))) (q (q (q (w 0x1b8438b47878f9a 0x30f625f8c2a9877 0x226261fc6e11765 0x2cda620c95307da) (w 0x310e39587270d0e 0x31164e683ed1151 0x311e4cd83ed1141 0x2ad661f84311569)) (q (w 0x30366088c0d17d5 0x3046202832308f1 0x312638486b30c51 0x2fe435b86530e15) (w 0x2fe6204847306ca 0x1ca639486ab0e55 0xbe2395c5dd13e1 0x8bc5f9405180a2))) (q (q (w 0xd26118834885f3 0x1a4237bc6590ded 0x121c26646918caa 0x132e24384ca899b) (w 0x132230cc48b0c31 0x121425144c9890e 0x9ee117827a8947 0x9f213fc22f04fd)) (q (w 0x194c339427d845e 0x95611682548ce7 0x95a129c22d04a5 0x8b412c4257845a) (w 0x2b1632a8ac484b3 0x1b52422c6c71089 0x1b1c5bf4bf38d8a 0x27be1c589ee96ff)))))) (q (q (q (q (q (w 0x1982553c22d154d 0x89c13346618c9a 0x15a6240856884cf 0x12ca258c47f0961) (w 0x11f424744b388fe 0x19f6327867c891f 0x2a12120c2250481 0x4d45db4c4b8736)) (q (w 0x31360a38b6c976f 0x2d325ddc4131775 0xab45944b4d8da2 0x2f4e15a8bd29653) (w 0x2ea227bc4f71431 0x193c5ec4a198b76 0x1e2611287889753 0xa39dc73b0005))) (q (q (w 0x1ce400147338e66 0x963a280248007 0xa9a071c75b01c5 0x1e5415347398f26) (w 0xa9e3cc82a68e8b 0x13a21e1c7b90785 0x1f7c274475b8fb2 0x1e563f084e88f27)) (q (w 0x15a2274c7e309d1 0x1fdc2d245698fd2 0x16963fc85a48f33 0x1aa23dcc82b0d51) (w 0x20b435447d9905e 0x1e0642387808d53 0x1e62071c84701c5 0x20f41e14799908e)))) (q (q (q (w 0x1ee641e87b88787 0x923abc8290ead 0x203c3b640259052 0x1e1640787848edb) (w 0x1dfa2d2c80f0b49 0x1f343ac477f8f9a 0x1ce641a87388eb3 0x1cca3adc8350eb5)) (q (w 0x20dc3a24733906e 0x1e2e418878a8e8b 0xa3e6c8310fa1 0x208c15340039046) (w 0x1e4e4118792854f 0x1dd23a8c8050ea1 0x20143ff4775900a 0x1cee402873a8fa3))) (q (q (w 0x1dda3cac8050f29 0x1efc3a947778f7e 0x1e8e3df87a28ea7 0x5a278c4f1002d) (w 0x121400b44898912 0x11ee23d8016890b 0x5a243c487002d 0x243400b448b8916)) (q (w 0x1f7e4be80168f7f 0x5a3f0c971002d 0x262c00b47e392b2 0x1fde4c780168fd3) (w 0x5a3fcc975002d 0x260400b47ff9282 0x203e43d8016900b 0x5a411c979002d))))) (q (q (q (q (w 0x227c00b48299252 0x5600a84f8802f 0x13e2415c8e309f1 0x4427c400b8016) (w 0x13e647b882a8023 0x11ea30cc2330c31 0x8cc245447b91c2 0x1efe46987be8917)) (q (w 0x1f823efc8f10fbd 0x237c3f147e191ce 0x1fa647f87e88fc7 0x1fe23fbc9030fed) (w 0x236c3ff47f991d6 0x201647a88048fff 0x208a407c86f101d 0x235c414482391da))) (q (q (w 0x5e44980169053 0x13da415cb4d06fd 0x7cc58744f789da 0x28b43b08456905b) (w 0x1264244482f8852 0x20c62bc857f0ade 0x20d61f283e71159 0x1eb619b83350f59)) (q (w 0x20de1aa834f0472 0x156441ec49709c1 0x2d5c0148254908f 0x544c3487b86ce) (w 0x224e4e9800b0022 0x227e0aa81510909 0x22b60aa8151130d 0x238e214814706e1)))) (q (q (q (w 0x9c4476c6d10c7d 0x24363db837091ef 0x154c34a4929909e 0x17ac00849418cca) (w 0xb6438649598bca 0x25d621e8a2c92e3 0x1bcc5ab841b06c9 0xd041b349798d6e)) (q (w 0x26065598a9c92fb 0x262e086811b0f7d 0x16242b384ab0e69 0x10a44aa498f8b0a) (w 0xccc4714b0f8862 0x2f661248366969b 0x17ac627c5490c11 0x314e2b7848498a3))) (q (q (w 0x2f40eb8be903b5 0xf9441740bd83b6 0xccc5d58a2c905f 0x18ea62ac42917d3) (w 0x112c23b4c5784e2 0x2ade55b834c98b3 0x11cc18b832117dd 0x111c23b4bef88f2)) (q (w 0x317629b80d898b7 0x317e17982fd019d 0xcfc630c03106c5 0xbcc15b8bd397a6) (w 0x2fe423c84731776 0x1c341678aa297f3 0x1bac3934aa38e22 0x2fe62048bf898c7)))))))) (q (q (q (q (q (q (q (w 0xd9401882d504a9 0x1c4438686b706c6 0xcfc5e9836498cb 0xc8418b82b697a7) (w 0x31a6096873498cf 0x165a55ec5c71579 0x3f40b94c6b8d6a 0x31be2e485fe98db)) (q (w 0x53e0a780030ec5 0xdc2638ca570bfd 0x4b60968c738676 0x318a63ac5c70bfd) (w 0xe2c5a74c778d96 0x31ee2f6889298f3 0x1b2c5b78c770a62 0x31f6353837098ef))) (q (q (w 0x1d7a63fc6ef0e19 0x16cc63a475f8006 0x3206091857898eb 0x320e088812508f5) (w 0x165c2e18129143d 0x12d45004c858b22 0x32260928578990f 0xdca645c0f70e75)) (q (w 0x21406c4c8d84be 0x10dc38c4c8f814a 0x31a609b8c68886f 0x232a648c13306e1) (w 0x28cc3b24c938baa 0x325e3c381d6992b 0x28cc50f4c99909e 0x326e40888070f6e)))) (q (q (q (w 0x193432886ff13a9 0x143c01784a293ab 0x327609181c70afa 0x1c02328c6510df9) (w 0xf861f08c9f8dca 0x2a6a650cc9313bd 0x5745e64ca38246 0x150c3ad87e4979b)) (q (w 0x1b3c25d8590994b 0x123c39e87ce994f 0xd92011c47d0046 0x2b7a247c33d0716) (w 0x1e8c27447cf8252 0x194632686508f47 0x327a654c2bd0e09 0x1d7c0834c9f87ba))) (q (q (w 0x1d7e33f869c820f 0x2d3a655c5390fb9 0x150a656c38b0812 0x1c62272c4e709ca) (w 0x1ca2273c4250dd2 0x64c0eb4caf8cfe 0x180c28d87149963 0xd42424cb38ba2)) (q (w 0x32de0388172996b 0x32e61ee842308b5 0x29a2654c2c11951 0x4943f44cbb8ad6) (w 0x1b2c33f8640997b 0x330620f8718997f 0x19f265ac22d1969 0x1d4c3f34cc39042))))) (q (q (q (q (w 0x150e28080a10a86 0xdca3a9c6e90e2d 0x1a1457b47e78266 0x104c3358a70998b) (w 0x33265e982b6998f 0x1982665c015090d 0x19f2666c795103a 0xe1c0b84827904e)) (q (w 0x165c2e181290bfe 0xa1e143856b0b22 0x1002667c67f0c75 0xc243cd4cd18d0e) (w 0x9dc31d4cd3860a 0x111c2384cd58d06 0x1f04519871899af 0x166c35c863899b3))) (q (q (w 0x1a6266dc4bb0cfe 0x1cb42f688930aae 0x15ac35f86190cfe 0x196c32e8a8d0a2a) (w 0x1c1436f86e3083e 0x26144e98b2b08b6 0x277c4a8833d0da6 0x219418188110f96)) (q (w 0x282c64f8305061a 0x27444e085ff1012 0x22aa66ec30911f2 0x33861f68cdf9946) (w 0x1cb266fc5bb19bd 0x18e417c8ce38d66 0x1b3c33f8cbf19b6 0x170c65082f98976)))) (q (q (q (w 0xfb44554cdb8502 0x337c6708cdc99cb 0x3374670846099bb 0x337c2ff88110f96) (w 0x1a7c2ae886499bb 0x232a670c303061a 0x338422f8ce78862 0x337437086fd0cb6)) (q (w 0x204440487cb1416 0x272c4b48cdb0bfe 0x192c4cc8cdf0c8e 0x1edc1ba4cdb9382) (w 0x232c40884290266 0xbe412d85c30bfe 0xa1a65fc4bb197e 0x192c4cc84bb0d9e))) (q (q (w 0x2d12143c6471396 0x1bf430286750cb6 0x28cc505880d0e2e 0x1b843e087c30f92) (w 0x2d14143845e968b 0x336c65f89df0856 0x192c4e5899919be 0x27044d482810c8e)) (q (w 0x2f342ca428792d2 0x2d5c6144b458da6 0x30a651d83410222 0x12f42c886cb1941) (w 0x2d141dd8c29130e 0x15ac51d88fb0b86 0x12f40ae85969943 0x4442bc4cbf8da6)))))) (q (q (q (q (q (w 0x28ec65f898719b7 0x2a944494cdd8ad6 0x16442cb85ed0092 0x12f42b586cb190e) (w 0x337e3e5845a954b 0x2acc5b78cd11491 0x27744e988fb198e 0x336422d4cd18da6)) (q (w 0x2a32674c3db19c3 0x100466444e789ce 0x224c33487089993 0x1a1c57b85ed0bde) (w 0x1b2c3758cc71992 0x33264ee89d311f6 0x33ae3b487c508b5 0x2704676c64b1331))) (q (q (w 0x33441dd8cc899df 0x3346519871a9993 0x1c3a60dcc1b08bd 0x33744a84cf18dde) (w 0x33ce67789a919bb 0x328614081651941 0x1f140eb81ab08b5 0x5b43b287690f02)) (q (w 0x15e407a88cb0266 0x301c5714cf58ad6 0x29cc64286a30d9e 0x204440387b71466) (w 0x22ac25e8cf50bfe 0x30a451d8c81130e 0x10ac47d82810ad6 0x33cc1b683bb1942)))) (q (q (q (w 0xa1c66489df19de 0x25a40b282811352 0x28cc5ac8370850f 0x11146214b59940a) (w 0xc642228c26980f 0x1ad42bb4c278646 0x101c091848e9853 0x2d865b08374891f)) (q (w 0xbe4642c6471395 0x26a414089df05f3 0x33bc4e08c930b86 0xbe614082f89943) (w 0x19fc613867f1769 0x17bc4498c851993 0x277c36582f90bda 0x26a44e089d311f6))) (q (q (w 0x329a143ccef050e 0x19d438a42f98ad6 0x281c3984ca78d3a 0x1a044494a0782e2) (w 0x281e0998a0699e7 0x33d61eb841f08e1 0x191c4e584bb09bd 0x17403588650aba)) (q (w 0x26a467789c119ef 0x1a8c33a871c99f3 0x28cc12d83710c82 0x1d9421e8a07140a) (w 0x165c09481711196 0x33ee25d86cf0ad6 0x33f62a385511125 0x272c1308a071195))))) (q (q (q (q (w 0x328466e8cf919f6 0xa1e14389a919de 0x1cc4503c7b313e5 0x33760f688ca9943) (w 0x2ba458c4287850e 0x31c663889f095d3 0xadc200866b0e15 0x33ee3708b2a99f3)) (q (w 0x4465a4cff8baa 0x340e00584a29a03 0x2c8a682c6b30c75 0x116a591c5bb07da) (w 0x171c3ca4b399672 0x171c3ee4d078ba2 0x33444034d098ba2 0x342e07a8a9a99a3))) (q (q (w 0x17fa686c84f0e35 0x1db40b44d0f94c2 0x1cb2689c7b51a23 0x1da40b44d158a5e) (w 0x34662dd85fe9a2f 0x346e1918319056d 0x11125c9cb930ec9 0x83c23c4cc7998e)) (q (w 0x347e1c386029a3b 0x49400b4d2182e6 0xcb423c4d238246 0x12d425e8cca9a4b) (w 0x1f0450283709997 0x116c694c6a31a4f 0x34b62b58a3a9a57 0x11825a9cb5308c1)))) (q (q (q (w 0x4446914a4d949a 0x2d662158b589a47 0x34be03c855d09bd 0x2314698c647118d) (w 0x34d632389629a67 0x195c30c4d3792c2 0x137c01584d88c33 0x2d643e0845e9a73)) (q (w 0x4442bd4d3b8856 0x318663083649a7b 0x122269fcbf3050d 0x295c38a4d418ae6) (w 0xe8c36d4d438bfe 0x351e37087149a8b 0x1c926a4c6851669 0x19a45174d4b8d0e))) (q (q (w 0x48c20883649a9b 0x354636086d49a9f 0x15e26a9c6471345 0x1aac357870d06ba) (w 0x354a6aac6d50dba 0x355e4d086d50d86 0x2302143cd3f050e 0x10a41b84d3f8266)) (q (w 0x14342514d598266 0x27946948b229ab7 0x76a694c1330852 0xdba6aec1330852) (w 0xdca6afc42704c6 0x1e5c39d8c6904ca 0xc2c2304d618f36 0x35962e986029ac7))))))) (q (q (q (q (q (q (w 0x2db26b3c5ed0b21 0xf9c37f4b6d8266 0x14b42c684c89ad3 0x125c12a458d80ae) (w 0x35b62a086029ad7 0x14fc3004d6f8406 0x35ce08d81829ae3 0x31a6bac7b91091)) (q (w 0x1332299c533009e 0x1b345b74d778a5a 0x35ee33187089af3 0xff46198d1b18b5) (w 0x1b446074d7d97d6 0x35fe29284c8981f 0x3606364867f184d 0x2fda6c1c04d0995))) (q (q (w 0x199434f4bf78096 0x283650686009b0b 0x16126c3c6a10b09 0x28626c4c5ff14aa) (w 0x212250cc5d50dc2 0xfcc4f886e115fa 0x1a845954afd8b76 0x363604081829b17)) (q (w 0x2b060ac8ac10b2d 0x132a6c7c07d0911 0x165c2ca8d918a5a 0x304422284729b27) (w 0x5f402481829b2b 0x36663508d889b2f 0x12646b54d9b9656 0x2c6e58d87049ad7)))) (q (q (q (w 0x3676333824f0c49 0x367e0f985cf0c05 0x16126d0c6170c49 0x185c3114da39406) (w 0x305e17f8c169b4b 0x369e09281110f7d 0xcf43638c2d1089 0x201c3508da2908b)) (q (w 0x1622616c603105a 0x15413e4da38952 0x36ae2078a489b53 0x11c2586cb0d0bfd) (w 0x291c36c4dad859e 0x15ac2bb4daf8cc6 0x36ce24b85769b63 0x2f2a6dac5590d3d))) (q (q (w 0x15946c44db782ba 0x36ee2d885c51b73 0xfac654cca908c1 0x18462ac86109b7b) (w 0x21726dfc13b0b0d 0x14dc2af84d500da 0x1afa6e0c47d08fe 0xcc2bc4dc38c2e)) (q (w 0x8643064dc58aee 0x37260fc86049b8f 0x1b414d832710b9 0x238c45e4dcb80ba) (w 0x3fc0b64dcd8666 0x3746102816c9b9f 0xe9c0b880711215 0x1774510858a9ba7))))) (q (q (q (q (w 0x375e073847a9bab 0x16ae2d58dc50af2 0x37662e6842b1441 0x51c61f85dd1839) (w 0x1ca260ec48108fe 0x46c6eb4ddb8d0e 0x173c0f38d889baf 0x15fa6efc1471bbb)) (q (w 0x378e0908de18932 0x25ba6f2c55f0c1d 0x11fc51c4de78ab2 0x2040bd4a398902) (w 0x37ae25b86389bd3 0x68619f83410341 0x37b6364867f0e45 0x51c64bcc970fe9))) (q (q (w 0x37a251cca390b9e 0x8340cf4de98226 0x120423f8dd49bdf 0x325c2c54dd5828e) (w 0x1ca264bc48108fe 0x37ce3428df18bd6 0x37d600a800b08f5 0x1b3c2cb4df78a92)) (q (w 0x37ee16a82529bf3 0x29a26fec40f0e21 0x103c3864a698d9e 0x37de2a98df69bff) (w 0x1c2a700c4970af5 0x48423d4e03881a 0x37046f34e0581ce 0x243648687f49b83)))) (q (q (q (w 0x1c326f3cd591179 0x173451041a38346 0x120423f813b160e 0x38262b58dc49c0f) (w 0x11ec6e286b50345 0xec4325890a8347 0x10a451c4e0b8306 0x68a51cc1df117a)) (q (w 0xebc36e41a38b56 0x165429685969c1b 0x4cc64d85fe9c1f 0x2632708c2050852) (w 0x1dec0d94e139aa2 0x3c42bc477b869e 0xd9270bc0e71c2b 0xccc6484e198746))) (q (q (w 0x1fd43db8a2c9923 0x2a6c4b94e1b8b16 0x68e70b81a29c3b 0xccc1f980ff0ef5) (w 0xc0c23089569c2f 0x1c4485829b1b96 0x387e0b8805d1ba6 0xdc12482851215)) (q (w 0x15e407884890932 0x238412d8e1f12de 0x1dbc0b8805d0f96 0x1dfc0da80990276) (w 0x11fc2408dbf0fea 0x249c6418a9b12e6 0x26242dd81851c2e 0xa1644e897703f2)))))) (q (q (q (q (q (w 0x4ec1428b951679 0x12046df87ed1416 0x320c54d897308fe 0x16ec0fc8e17124e) (w 0x6144c4889d12ee 0x255c0d08e18850b 0x320c14283d707da 0x16ec0c28e17124e)) (q (w 0x22744bb81f91312 0x15e4078819e8343 0x3c60d088791bae 0x25ba0d0c6af1745) (w 0x1264015897b1c16 0x255c51c857f0942 0x24fc2b589730342 0x261423d8e05030a))) (q (q (w 0x15e20d0ce050af2 0x26140d180f11c0a 0xa5a142c93f0b56 0x118412d82350606) (w 0xccc1f38b65069a 0x1b6c4858dd3124e 0x1743a487cb00e2 0x36fc3fa876f02e2)) (q (w 0x4ec102847f0902 0x28e46f0896e9473 0xa14357856b12e6 0x21e423d8e051312) (w 0x26140d180f10342 0x6864bb893f0b56 0x192c36d83ad1215 0x25ec4b785790d5e)))) (q (q (q (w 0x255c2bf84a10932 0x3c423d8e050342 0x24fc2d589850346 0x24fc0788e051c2a) (w 0x3c60d189850b56 0x116a0d0c20512ad 0xc3422f42859a4e 0x19245d0890a88f7)) (q (w 0x260c6fb4a398d82 0x29ce3708a72967b 0x386a5cacb3d0c11 0x22f44b98429028e) (w 0x170c240847f0bd2 0x1b846ba8a729743 0x170c5d0898d1747 0x2e5419984830902))) (q (q (w 0x3c436e83a9124e 0x16ac4c281a31312 0x38344ab4c83927e 0x162a641c9851906) (w 0x2cc44bf4d758276 0x120423f8d749baf 0x378621e8c909aeb 0xccc3ec87b7117a)) (q (w 0x1f6637084830902 0x37de36a86c512e5 0xe8c36e4e059aea 0x213453989571c17) (w 0x1f644938e050fe6 0xccc3544e058b86 0x1aa637084830902 0x68c4c48e051729))))) (q (q (q (q (w 0x3c464188790b56 0x26147098985127e 0x68e2b5859081e3 0x16ae2c880570b29) (w 0x16aa5cac3a3124d 0x1ed2641c6c50ad6 0x10a40eb8e058f0a 0x18926acc1331ab2)) (q (w 0x1542cb4e158cc6 0x325c21489569c2f 0x325e0a381df0426 0x6866e983a30341) (w 0x6721adc35b0c49 0x1aac38683c90376 0x1b520ddc00d0daa 0x386e2bc8e198d5e))) (q (q (w 0x19a425141bb8376 0x154c0084e1f8cc6 0x183430985a90a4e 0x388e03681709c43) (w 0x30744c686c11885 0x6744ab82ab079a 0x37bc10682190b52 0x67a60ec8bd11c2)) (q (w 0x6142e185a9192e 0x3704304419f917a 0x36fc3f887d7033e 0x26247108c1d10f2) (w 0x12044c1847f0376 0x2fcc4b98977001a 0x255a0cfc93f01e2 0x1fcc21586a9172a)))) (q (q (q (w 0x120423f8dbf1c0e 0xccc1308af88377 0x255c493890b0856 0x21e41d783a90762) (w 0x384c2e686e10376 0x2d92354c9890dba 0x249c43c890b04c2 0x11fc1d183af075a)) (q (w 0x29744bd4b958902 0x21e41d8890b0c8e 0x2e544ab842b1c0e 0x1b5435686c1131a) (w 0x11fc6df4a5d8dba 0x29743544c1d8902 0x25fc49f8bf312e6 0x2b0a354c19f1662))) (q (q (w 0x2c1c43c898d0762 0x325e240847f183a 0x21e4102813b02e1 0xa6c5ca83b112ae) (w 0x1a7433a863504b6 0x150442e832b00ee 0x120c23f853709a6 0x1fc440c87f50ede)) (q (w 0x2ac44c64b95992e 0x81c03688791472 0xcac194885d12ae 0x2c5c23889569563) (w 0xadc49383c9079a 0x96c135824b048e 0x28e414d829d131a 0x25ec4c188e10762))))))))) (q (q (q (q (q (q (q (q (w 0x2d9449343c98c8a 0x372c14e825b0496 0x174240847f075a 0x249c0d08a8a879b) (w 0x4ec1e689571b9a 0x17455883c910f2 0x19144bd8b9509aa 0x1edc3b787d7100e)) (q (w 0x325c3fa87f11406 0x1aa44b786491216 0x25cc078847d08fe 0x2cc44bf893f17e6) (w 0x173453940f1833e 0x686199834e833f 0xf2603d83ab0535 0x15e21e6c56b14dd))) (q (q (w 0x1aa62b5847d822e 0x1c324bdc54709c1 0x134c41d4a398d6a 0x2ac60f685fe9517) (w 0x2e5635586b50b55 0x325e0eb8e0506e1 0x26126e0c1f708b5 0x101c0e040f181e2)) (q (w 0x7ac22d4dcd8426 0x2cf2703c4291bdf 0x125c2bf4b3d8022 0x38962f486089c43) (w 0x37d2713c56f0af1 0x198c6784df58022 0x15244c18b3c9c53 0x260e4c18df4967b)))) (q (q (q (w 0x260a6fac56f1c01 0x1ca2715c5e30bce 0x25d2716c5270a52 0x1c224bac14715da) (w 0x38be2bb8aed8d6a 0x17ca718c5070a12 0x2b0c27684eb151e 0x2a6a719c6090752)) (q (w 0x2e842f98a8f02ee 0x249c309821912ae 0x13b427586091c66 0x35d409d890c9c67) (w 0x10ac6fb890d8666 0x261443c8ba1131a 0x344a5d0c5c3127e 0xeb44858c9100d6))) (q (q (w 0x25ca689c133151e 0x24362e18d13121a 0x2634561846b1491 0x227407f890d087a) (w 0x86c109885d117a 0x184c0ef8ba112ae 0x261471988790c12 0x1f64709485d927e)) (q (w 0x21744c4893f130a 0x24fc4c28e3310f2 0x2a3c56185f28fb3 0x217627684eb0746) (w 0x1abc4b78dd30db1 0x3d42bf85790922 0x1dbc30981df02da 0x21e46ba813b0fea))))) (q (q (q (q (w 0x3254539489d9c66 0x1c44038898902d2 0x15dc248850d12de 0x2a6c2b580f506ba) (w 0x4cc0f583a71216 0x17a454788bd131a 0x21744ab889d12e6 0x18242e18e3310f2)) (q (w 0x261449f87d9124e 0x217621583708fb3 0x243609d889d8666 0x25d64c689751179) (w 0x170c240847f0bca 0x260c2f589749743 0x170c240847f1742 0x384a4bace2b12e6))) (q (q (w 0x1fd43db83750856 0x255c130813b1aea 0xea41d1890b10f2 0x25cc4ba8927074e) (w 0x25fc30485c31c56 0x24fc4c287d91662 0x16aa3ecc9850dba 0x1b544c249758ae2)) (q (w 0x3c42d78b3c9743 0x1f645d086ab0d5e 0x22f421e8dd481e3 0x25cc4c185e5131a) (w 0x24fc0788e2b0a4e 0x3c63ec85530fb2 0x34323ecc3e70699 0x15cc53449838f6e)))) (q (q (q (w 0x2e8652c871a967b 0x120c24085cd1745 0x24fc19980f112ee 0x120e5f989731c26) (w 0x1ac4700809310f5 0xea408e817f0d5e 0x162c43c81291006 0x29cc4258747183a)) (q (w 0x249c6a8898d0b9a 0x25dc240847f0906 0x24fc5f9897301e2 0x2974361897e8907) (w 0x3c44bb893f0daa 0x26264c48bf312e6 0x6ec36e44838906 0x25cc0788977127e))) (q (q (w 0x26246a8898d17e6 0x6ec70688788377 0x1d0a0ddc48312ae 0x26344bf848384c2) (w 0x11fc36a86c10d86 0x255c0788977127e 0x1b741d8890b1c1a 0x77c4fc47439bee)) (q (w 0x255c1948dcb08ee 0x1b044c685cd1bb2 0x12045b2825b0dae 0xccc1b8841f08fe) (w 0x29d449387f50f6e 0x25dc0dd896f183a 0x21e449f813b01e2 0x2b406c40f18e86)))))) (q (q (q (q (q (w 0x255a4bbc557015b 0xccc07883ad1bce 0x1fd43db8a75124e 0x24fc3a18879183a) (w 0x242c3248dd681e3 0x37dc0dd896f01e2 0x6ee2a3869c81e3 0x26123a1c333147d)) (q (w 0x125c26c40f181e2 0x24fe3448696924f 0x17fa4abc1ff08b5 0x132c2c8496f8b9e) (w 0x262608e8a9a92ff 0xe224c6c4971b61 0x15c42ca4a5d883e 0x2e8e08d817e96cb))) (q (q (w 0x3076369815915bd 0x188a686c3450709 0x1ae4689c6271bf6 0x372e2ac84e09aeb) (w 0xe226e9c10d1be9 0x1bac6bd4dd58da6 0x379e224837e9baf 0x3c46fac39d1509)) (q (w 0x9c41c24df7930a 0xac019817e9bf7 0x12c0268ac09c57 0x13b42f84ac18da6) (w 0x11fc2e785829c67 0x1aec1c24e358902 0x29c66d68a709c6f 0x3ca662c5eb1989)))) (q (q (q (w 0x18d20ccc5750332 0xf9c22d457584b6 0x24f409d8a6a9b5b 0x13ac2a48d489c73) (w 0x38ee51283729a93 0x164c2ca84c71a81 0x17dc57c4d418d9e 0x10ac3708ae715c2)) (q (w 0x29f61898a7c8bef 0x2c2c34183150d2d 0x1b441c04e3d8e22 0x14bc02684cc9c7f) (w 0x18e2720c4d909c2 0x1b3c2644e438d92 0x13a2722c63b0c7a 0x32ea723c5030b3e))) (q (q (w 0x1b243204cbb8d9e 0xd41294e498cfe 0x393631182d11c97 0x1c243598e4f8c4a) (w 0x23da728c6631512 0x48c1b34e538c2e 0x33c272ac33d0722 0x42678c2b71616)) (q (w 0x35e272bc5450a9e 0x28941b84d799566 0x39665018a050276 0x1c2416c83c5056d) (w 0xd5c1a44e5b8e1a 0x7846e7435781d2 0x1eb63d6834e9b9f 0x359e36585711acd))))) (q (q (q (q (w 0x2b6e37083f315b5 0x39762a081f10c05 0x1e2c0a48c8d0481 0x1e2e3cd87970e76) (w 0xfc41a682c50e09 0x12ca646ca0b1552 0x173456544b38a2e 0x191c4794e5f8856)) (q (w 0x1f62730c6d50d86 0x2b7a3ecc2250452 0x14140514e638d8a 0x16ec1f68b2a8147) (w 0x33ae675816c9ccb 0x399e03884a913f5 0x165a734c5d50bfd 0x4945ec4e6b82b2))) (q (q (w 0x9bc076816097b3 0x39be0f2845a9cdb 0x16125edc27717b5 0x1ac0b94a6d94da) (w 0x39ce3318da09ce3 0x22c273ac6bd06cd 0x4ec1b948b1828e 0x23a65f988e89cef)) (q (w 0x2dba73cc6b915dd 0x1c5a73dc67f0d92 0x39fe2158e7d8f66 0x3802740c21908ed) (w 0x23944778aef06be 0x1b0c47986490c8e 0x234436a86ad0d5e 0x39da741c6dd074e)))) (q (q (q (w 0x2f82742c229044e 0x1c52743c6db0d62 0xdca744c6e10b9a 0x149472248b19162) (w 0x19fc5a34e458c7a 0x2bec2228bdc9d17 0x23e25eecd951822 0x14bc2644d959d06)) (q (w 0x4a40be4e838c76 0x3a3e36e88f89d1b 0x1f666ca87d911a9 0x23e2748ce8311ed) (w 0x2cc44794e9394a2 0x3a4c468864911f2 0x380473088ee91e7 0x3a4c46848ef91f2))) (q (q (w 0x3d447988e511de 0x158c3ec88dd06a2 0x8ac11282290f72 0x8ae5548d9511aa) (w 0x6ea3ecc1ed12dd 0x354447c41bb8d0a 0x8ae11586e11202 0x23e436386d511f1)) (q (w 0x234473b88d891a3 0x8ac3d88229044e 0x89c45888d891a3 0x8ae11587b10452) (w 0x21b4115839d11f1 0xe02115ce8f11a2 0xf5c38648b18686 0x1aac472c34d11a3))))))) (q (q (q (q (q (q (w 0x365446a82250452 0x2aa436a822b11fa 0x23644368e850f62 0x21b636e8397075e) (w 0x2b8c3d88aa911c9 0x1b1c36088d91202 0x89411482270d56 0x8ac47e8d9511aa)) (q (w 0x89636a886d11ba 0x2eb2113c6b50af9 0x1a1c619422981ea 0x21b629386128457) (w 0x170246ac43108b5 0x89447c48d989fa 0x145c3508b06844b 0x1b445ed48dd9966))) (q (q (w 0x89611288e891cb 0x1a42474c1531679 0x23be34b869f0a52 0x1a7a479c66b0e21) (w 0x379247ec6690aa6 0x103c5554901842e 0x2eb608d8578967b 0x21e2112c22511f1)) (q (w 0xe4442248799bee 0x23e63698db6908b 0x3a1a5edc64d1c8d 0x7944174d958752) (w 0x25e63758978905f 0x35226aec1eb1ab9 0xe2c60644f589ea 0x2c8e0ff8b22981b)))) (q (q (q (w 0x3562664c6c91991 0x17346164d4983d6 0x18f43568640985b 0x19062b78cda8c7b) (w 0x261a277c4ef1991 0x32b2664c91d00fe 0x3f46454cdb8486 0x546804c8b844a)) (q (w 0x48c5138aa09a03 0x2f3c428887c9543 0x2f3e11f835090a3 0x356633583250d3d) (w 0x1c426dbc26106e5 0x280c71d4df78a1a 0x19144b04e47940a 0x39de2ad86129cc3))) (q (q (w 0x161a742c3a90db9 0x3a1e2548567025e 0xa443d807b0911 0x5ba43dc22d0d7a) (w 0x104c3884e8f8276 0x37401144138cd6 0x8e112817302e2 0x184a749c12f0b09)) (q (w 0x161a74ac5590426 0x2a4c2bc4e978952 0x363608c8d8c9d33 0x371274dc2190305) (w 0x3a761d08bd90d7a 0x26b274fc4850af9 0x233a750c5d50b9e 0x3a844608ea38b9a))))) (q (q (q (q (w 0x47443d8e9e9d43 0x29542c4487b845a 0x177421e8aca94ab 0xf2443d4ea5828e) (w 0x92c74e83a10536 0x11b414681828793 0x21ec32083c890f7 0x15e21e4c11d0742)) (q (w 0x4741b3887b8d7a 0x122474f4ea78742 0x1541168e9d1c4e 0x474753828902fe) (w 0x1ec5694e9f8742 0x1af41a0857b090a 0x3a741d0811d06ca 0xf2474f8ea7045a))) (q (q (w 0x22421e4cea71d3e 0x214a74ec85503fa 0x3a7674e81e703e2 0x1b2432186551785) (w 0xccc1f385f69787 0x21b6436860c8bef 0x358a74fc5530c1d 0x349c22c4d638402)) (q (w 0x532693c42b0666 0x5361b8836f0086 0xdbe36784bb178d 0x3a9e21e814706e9) (w 0x3aa609a85dd14d9 0x176609a85d90b09 0x4d4755c1eb02e1 0x180c27e85fe9d5b)))) (q (q (q (w 0x2e611280b89d5f 0x2ea25dec2251779 0x89441b4ba9844a 0x1cbe112872e906f) (w 0x1cca001c2250005 0x89439e4733844a 0x1cd611287348e7b 0x1e6a39dc2250e75)) (q (w 0x89405e479b844a 0x1e76112879c817b 0x1ce23cbc2250f2d 0x8943a24739844a) (w 0xa9e11282a68e8b 0x53a4c7c225131d 0x894273414f844a 0x2a361128a8c89cf))) (q (q (w 0x41a669c22519a5 0x8946344107844a 0x35861128d6098d3 0x1e2a3d6c2250f59) (w 0x14e45464225844a 0x37be2188dee8f17 0x252a758cbf31221 0x44c4c34eb38d86)) (q (w 0x7cc59341098212 0x44e21885d516be 0x99a75aceaf09d1 0x1ff23c8c73b0f22) (w 0x3ade46c87fd8f26 0x75c0ec80410e79 0x3ae608181a901f6 0x1060eb804103b1)))))) (q (q (q (q (q (w 0x1d6c3fd8eb911b1 0x180c757851b09d2 0x1f043c0864f0bfe 0x1e6a46cc7c9101a) (w 0xc2c5464eb98e76 0x38d470e4ebb994a 0x116c3e088d91406 0x27c455e811301ea)) (q (w 0x1754218871b03e6 0x236650a83848227 0x213a62bc61718ad 0x10c40898cdf99be) (w 0x1cbc3a6411383e6 0x1cec3c6407380e6 0x1b0c4e742418482 0x1cf4274474d8d82))) (q (q (w 0x34660ff8d188f1b 0x22125eac3fb17a9 0x83c23a4e1d8c8e 0x10ec73e8b089c6b) (w 0x165273ec2630cf2 0x3af62b986d302b6 0x2dba75fc23b06a1 0xa414a422b8456)) (q (w 0xb640e34ec18536 0x8bc5a84ec385b6 0x1fec2df4b518c7a 0x132c2c945bf8eb6) (w 0x84120475b9a82 0x33a120c34d069e 0x33e0408c67014e 0x10620a5c7330295)))) (q (q (q (w 0x2d3a20cc2a90562 0x9a458a47fb871a 0x305258ac37f1302 0x2792633c119071e) (w 0x10a41b88d418ec2 0x37ee3688dfa9d8b 0x3b1e24c811b0afd 0x3b26199813b06e1)) (q (w 0x132262bc6d118ad 0x16431c4ecb809a 0x3b3632b86550c76 0x60a767c1590709) (w 0x2c22768c18101ca 0x9845ae4ed384c2 0x18947058e4a96bb 0x195c32982ad0c46))) (q (q (w 0x3b5e0f481709dab 0x3b564df8ed513a5 0x246a76cc6c10e49 0xe0a76aced50c8e) (w 0x3a6a6d4c3811b52 0xca476a4e9b8236 0x1b741cb828a9dab 0x3b6e10d86128517)) (q (w 0x195431d8ecd0515 0x3b544e486c30cae 0x1b0e36487248517 0x1622766c13b1c8d) (w 0x12945b34ed58276 0x1c3c4eb4b678712 0xa2e14589d293af 0x3b763128e4b0c45))))) (q (q (q (q (w 0x195e32b8653055a 0xda76fc5670f71 0x161201bc0a50942 0x4340bf4ee18282) (w 0x5640c04ee382a6 0x3b9e59889d29dcb 0x39e01980e7090d 0x1734102813b1a75)) (q (w 0x17346ec85889a77 0xcf41c78be09dd3 0x31f663e8dbe9dd7 0x194c32c83e713ad) (w 0x7ac22f465987ae 0xbb454649d78862 0x3bb66a889d29b7f 0x3bbe1ec83e30f39))) (q (q (w 0x280c51989f513cd 0x299e53384589de3 0x196469381331191 0x259c4a78303126a) (w 0x276c6258a750516 0x222232cc9d31dda 0x19664e98659174a 0x157c4da85cd0e95)) (q (w 0x1b144d386950a6e 0x232632389be8e97 0x24d648d8ee71392 0x1b5432986550e95) (w 0x195c36e83a91112 0x27244b38261126a 0xab4197891b1dce 0x2322145c2b30516)))) (q (q (q (w 0x246c77389c90cae 0x1b6c145894f0722 0x1964145894f0d8e 0xab611c834c8517) (w 0xf74159c3eb1519 0xa2e14589d2865f 0xa2e1458eed13b5 0x27e232bc20508bd)) (q (w 0x1d2e0f58659826a 0xd8a444c15906fd 0x360c0bd48c98d62 0x16470b491b8b2e) (w 0x253e02c84ca926b 0x1a5a4b3c6c70da9 0xa2e32a86530516 0x1c6a329cad71d91))) (q (q (w 0x10ac6ec8a251252 0x3a5a32ac5cd0276 0x18cc57c49a79406 0x17346ec8ee9144a) (w 0x26d609d842b0caa 0xd524dfc5b11751 0x128c2bb49c9846a 0x276e2e685fa93a7)) (q (w 0x118256bc11702f9 0x2da47564d0f9a1e 0x28944944b6988be 0x29cc6c1ca211253) (w 0x60270bc42b0276 0x8ec1a64ee780ea 0x3bce01882529ddb 0x1e3276ac5cd1da9)))))))) (q (q (q (q (q (q (q (w 0xcd41a64ef581f2 0x174433b87149def 0x206e39c881a9df3 0x1a403187330f41) (w 0x10943a94efb8622 0x1e5c12f87348ea7 0x4bc09c873c9dfb 0x1b941ef86fe9dff)) (q (w 0x3c0e02b84c89e03 0x2d8a6d6c2051b59 0x10943cd4b638b76 0x4845cc4f05885e) (w 0x135e26b862a9e0f 0x238a784c55f0d35 0x3c2e2e78147144a 0x412786c1490e69))) (q (q (w 0xd32082c72f0eba 0x1d2422c8b090506 0x1d8a141c7cb0f6e 0x2b5a001c14d0006) (w 0x81c23d414d8416 0x1d7632f86fe8e5f 0x1d8e13b86830c79 0x230a56bc40918c9)) (q (w 0x1b344e74f0f8426 0xd52788c3850da2 0x1eea789c23b07ca 0xd52153c3f7054e) (w 0x1d721fbc3e3047a 0xe546f347bb87d6 0xe5422483829bcf 0x3c5e13c863e9e2b)))) (q (q (q (w 0x1aac36f8cc10705 0x111c11782b69983 0xa2c1c183850886 0x10de37484369e33) (w 0x8ec19982370f11 0x19fc30b8e428f13 0x3c563668f149e37 0xe2278ec20d1501)) (q (w 0xe540be4f1f8d9a 0x112446f8ab29e43 0x3bda78fcf1f0516 0x10b43cb4ef787be) (w 0x27246244f238846 0x3c963318a8907ae 0x3c9e366844918c5 0x3ca6118822f0701))) (q (q (w 0xfbe11b83ef06a9 0x1b0a795c3370e79 0x185c6674f2d8cfe 0x11243934ccf8d92) (w 0x1acc3114f2f8d9a 0x31ce0a08c729e63 0x116a799c67104a5 0x11120d8c1b1035a)) (q (w 0xa2c15b44458516 0x20ae145882a856f 0x2c2a5a3c28b168d 0xa2c2084b0b8516) (w 0x2bee1458afa8823 0x2cd21fdc28b07f5 0xa2c5ef4b358516 0x30361458c0c97bf))))) (q (q (q (q (w 0x2aca553c28b154d 0xa2c5f54ab38516 0x30ce1458c3297d7 0x3082200c28b0801) (w 0xa2c4c04c218516 0x2e145800a9303 0x2fba5fcc28b17f1 0xa2c5dc4bef8516)) (q (w 0x2a8e1458aa29773 0x52008c28b0021 0xa2c4ac40158516 0x309e1458c2692b3) (w 0x301a67cc28b19f1 0xa2c6814c078516 0x353e1458d4e9a07 0x2f7268dc28b1a35))) (q (q (w 0xa2c6634bdd8516 0x36061458d80998f 0x2c726bec28b1af9 0xa2c6654b1d8516) (w 0x396e1458e5a9997 0x29f26bcc28b1af1 0xa2c71e4a7d8516 0x395e1458e569c7b)) (q (w 0x3402678c28b19e1 0xa2c7454d018516 0x2f561458bd49d17 0x33a5a8c28b16a1) (w 0xa2c11540cf8516 0xa2e1458b148457 0x37643c80dd0295 0x1fa20a5c67f1c85)))) (q (q (q (w 0x3c3c4484b15802a 0x3cd633386249e1f 0x3cde00580150f7d 0x11e4239844314f9) (w 0x30cc53e8c5a9e73 0xe0262dcf3907fa 0xadc1a183d51cda 0xd32145c6cd0516)) (q (w 0x4458a4e6d8d46 0xaec22c4b158016 0x1e6a120c34d0482 0x225279dc3d907c6) (w 0x39b43804f3d87da 0x161e25585869cdb 0x3cfe118822d06cd 0x3d06448820910a9))) (q (q (w 0x5c27a1c0ed0381 0xc7c15b4f4580be 0x4d46e74f47862a 0x161e0a285869b9f) (w 0xa2a3fdc24b0ff5 0x11242388313063a 0x14b429787228517 0xb443884f49899a)) (q (w 0x3d3661984709e97 0x214a7a7c3451bf5 0x3cda7a8c20d042e 0x110c15b4f378022) (w 0x37ec35d88f69ea7 0x99e17382669eab 0xb9e1168cad11fd 0xa4a7a9c4471ea5)))))) (q (q (q (q (q (w 0xd327abc26b00f6 0x198c7984f59858a 0x96414a4f319af6 0xc4c1fd4f5b9d82) (w 0x18fa5efcf3917be 0x113c72d4e839d06 0x30864568c209e73 0xcf45ab8f191825)) (q (w 0x309609a8c249ebb 0x2d6a765cecb0535 0x1a0c31d4f5f848e 0x152c2aa88929ec3) (w 0x3d9609d816c9ec7 0x1a727b3c55f0c25 0x1a2434d4d7f9afe 0x3dae02589869ed3))) (q (q (w 0x11ba276c4ed0be5 0x10441b54f6d841e 0x7b46c44115822a 0x84c5ef44118b9e) (w 0x17942f5889297bf 0x102c3438b469edf 0x3d1c7654f7187f6 0x3d541a18a150a5e)) (q (w 0x13326fdc2711bf6 0x3b2e26e84e10a4a 0x13227aac6750c79 0x29842304f738d16) (w 0x2d540b64a618c0a 0x3dde178827e9eeb 0x133240dc81b0cc1 0x1cd47914f798376)))) (q (q (q (w 0x2c6451a819e9ef7 0x3df617e8476946b 0x2f7a7bfc5530c25 0x17944494bdf8726) (w 0x3e0e0f5816c9f03 0x3e1610583fb08f1 0x3e1e116822f0529 0x12b625784ad0f19)) (q (w 0x306a3c6c4a51ea9 0x14a44494f55860e 0x26dc5f189989f13 0x35ec3598e149f17) (w 0x177479389de9f1b 0x107c5904f278b86 0xefc16182a69643 0xb0e2e788ca854f))) (q (q (w 0xca43358f5308e1 0x1bac1454f8f8726 0x64c0ee428b8726 0x3e463b2816c83bb) (w 0x1c327c1c1351f05 0x8b470a4f939616 0x1e2611c87889f2b 0x318a7cbc2f31545)) (q (w 0x318e37587250a62 0x39c25a4c2031691 0xf5c1aa4e718406 0xe0439b8da89f33) (w 0xe8c1cb89228e6f 0x3e76340863c9f37 0x11123c4c78906a1 0x2d540b74f9f8cd6))))) (q (q (q (q (w 0x35566aa89249f43 0x346c7d1c6810d39 0x1bb4377889319fa 0x124c7258e0311f6) (w 0x185c33186230c4a 0x188c79986269c97 0x3e960a388ca9e67 0x19fc73d8f9f0d2d)) (q (w 0x192c4e04f9f9b02 0x1f603e89869f4f 0x126e24d82510c4d 0x124c68085470d3d) (w 0x189431186ed1a36 0x24c0ba8dfa9a03 0x3ea67c382710536 0x2aee55d8a7d0535))) (q (q (w 0x2fd471486b31a01 0x18ac4e04d018cc6 0x3eb609a88ca9f57 0x1f8266dccdb1ea5) (w 0x3ebe00a800b0022 0x3d6a5b8c13b16e1 0xd527adc39304d2 0x38a468d4fb196aa)) (q (w 0x3e7625b8f9c9c53 0x3d1c1e383c51c7d 0x3e8e2a38fa2878f 0x1c447d9c66b056d) (w 0x1c3435986ef19aa 0x3ede18d869c9f6b 0x3ee633582cd0d2d 0x1f246cc6d111b1)))) (q (q (q (w 0x1a046f5407d8112 0x105c3438d789bd7 0x29dc5af4fbb9616 0x2b9c7dfc45b1f7b) (w 0x393c5fa4fc18856 0x393e33186ab0d5a 0x3f0e76e82cb0c49 0x2ea23c6c25b0f19)) (q (w 0x3f1638c8715084a 0xada7e3c4a90905 0x3f2635986ef19aa 0x35e27e5c647139d) (w 0x19bc384468d8d1a 0x1c243598edc9af3 0x18603081709dbb 0x348610280711a41))) (q (q (w 0x2d6e3388f4b16b5 0x1d920c8c5a30321 0x3e0430645a39cb2 0x3e0611b834c9e97) (w 0x2c9a0e1c2db0385 0x299c1a74fbd9f7a 0x319a7e6c3330856 0x8cc7ca4c67867a)) (q (w 0x33563688cd49f2b 0x2c722ecc5650bb1 0xe4c62d4fcf8426 0x30b60f98c2c98b7) (w 0x12b2067c009019d 0x1adc66044ad88fe 0x2f60f180bc9983 0x1054091887b06c9))))))) (q (q (q (q (q (q (w 0x33e10a80ce9fa3 0x3dc2208c1350821 0x1c47474f71881e 0x30c60ef8c309d1f) (w 0x1c3438886ef1f65 0x2ab27e9cb0b1f67 0x1ecc5164aad8d8e 0x1aac35b83889fab)) (q (w 0x37ec2978f029faf 0x247262bcc571ca6 0x15140054cb7996e 0x7dc0b64dfb8a9e) (w 0x2b6656c87649ca7 0x35f2781c23906a1 0x21b47a54fd9872a 0x116a7a5c9b71f16))) (q (q (w 0x8144344f8b9f7a 0xbdc6674fbd83fe 0x2d5c6104fdb9cf6 0x23ec1c7833d18ce) (w 0x19e44c18d5e9843 0x3ee438549838856 0x39ec33f8ab30cd6 0x1aec1c1470b8dd6)) (q (w 0x39346d04c678d5a 0x107c38d4d5f8c2e 0x18f435d86750712 0x161425281290c7e) (w 0x1b445018a33160e 0x198c71e4e4d8b9a 0x31fc15b4fb99f2a 0x19fc6044c7f8802)))) (q (q (q (w 0x302611782331206 0x3ed27eec6d513bd 0x33545858fdf8da2 0x3f7c3b18b0a9fc3) (w 0x29723b1cb07094a 0xf5c585845b04ee 0x1dbc0b681291fbe 0x1aec3b187f50f96)) (q (w 0x1d8e10286d11fc2 0x26da52ec6d51155 0xf945cd4b078daa 0x5cc36a8937123a) (w 0x1b443fa87cb0ede 0x1b544654fdf840a 0x3f7c2c281351fc3 0x1734368876314ba))) (q (q (w 0x3abc65286028ec7 0x1db44068cb31ce2 0xd443d287ab1466 0x24dc48e89c10476) (w 0x12042b286d513a2 0x17343b186a70d42 0x232a3b1c2050da2 0x32ce1f28a5d8226)) (q (w 0x1c2c7ee84cf0ec5 0x339c7c547638da2 0x293c1eb81df0b86 0x2cc449b8fb51502) (w 0x1c2c7ee8763160e 0x1b5447d470b8da2 0x2c1e36a888a8ec7 0x39c67c181351435))))) (q (q (q (q (w 0x1b443b1870b160d 0x1d8e677891c8e17 0x3e62583c6d51331 0x1d9c7da823b1552) (w 0x1b5465b891d1382 0x1b5449b4cb78da2 0x3f8265bc6d1196e 0x2c1c65b86d103d6)) (q (w 0x239a583c70b0da2 0x2c1c46988f10c96 0x192c43e48d38e16 0x1c2c46988711106) (w 0x25441d98b808e17 0x5b2385c4550e16 0x3dd41a848d39436 0x159c09788d29437))) (q (q (w 0x27de4fb816c91a7 0xfdc1aa823f0f59 0x1eb6782845a87ef 0x15fa583c56d1125) (w 0x2bbc7998cb78062 0x2a22799c617092e 0x1c2c6afc6631abe 0x3e6659889368e17)) (q (w 0x24927eec10f1c4d 0x5b27efc923155a 0x173c09a8603070e 0x3f86341869c870f) (w 0x2aa41aa83d71f69 0x5b27f1c6d10ece 0x8ec47d8fe31f5a 0x13dc24e8cf29fc7)))) (q (q (q (w 0x198c3118fc30d2e 0x3f8a679c6171c96 0x24dc67989c119ba 0x2e0a679c91d1116) (w 0x25a2725c4a1196e 0x2cc44a8870b19e6 0x30cc2368fe099e7 0x1b442ac8a811f6a)) (q (w 0x357c4e08ced1f87 0x2a8a7f1c91d11f6 0x26da551c475062e 0x21927f1c9691fc6) (w 0x232c30981e90ab6 0x3f8a7f2c1df136e 0x1c2c598895119e6 0x1bac4b88a2e8e17))) (q (q (w 0x33ce7c188b492e3 0x3f8e118822f0709 0x36fa46ec8dd0c05 0x4840e34dbf8a3e) (w 0x4d445a4fe7814a 0x11cc7cb84789fd3 0x2ecc2ee8d869f2f 0x3b0416a82589fd7)) (q (w 0x39c44654ec1852a 0xada7f6c34f0d4e 0x19d45364fef85e6 0x201c31e8a031466) (w 0x173441d8603094a 0x3fce59889509fe3 0x1ad43768a6f1125 0x3fde6258fac9feb)))))) (q (q (q (q (q (w 0x5b43b38aa91fd9 0x9c43688e909fdb 0x3fe66f789de9d23 0x292436f8bb313bd) (w 0x170c7f64ffb8e1a 0x277c20f86eb0e4e 0x3fec1eb8def19d6 0x1d943b68a330f92)) (q (w 0x3fdc4658f8303d6 0x312c49b89690da2 0x3fde2188f8a9fdb 0x3fb63858fed1fe5) (w 0x14dc1948f8f0d3d 0x160414589df1fe2 0xa2e62588fb04e2 0x24403b86171d21))) (q (q (w 0x11b410f8abb1eb6 0x103c20683fd1866 0x9c41c98c5b0516 0x160462589b711f6) (w 0x26dc465813503da 0x3d6c619428b9896 0x3ed41948c57081a 0x23ec36883931f86)) (q (w 0xa2e2c0828b1896 0x2544236c3ad1701 0xa2e3858fed0516 0x19d431e8a1516cd) (w 0x1a844fa8715083e 0x280c36885cd1c9a 0x121c47b4abb9466 0xfa43cd48f78916)))) (q (q (q (w 0x141c25143db87b6 0x19a45768a6e96cf 0x315e19a834e95db 0x107c32186bb1c7d) (w 0x29b44fa84a50cea 0x280c51985850b12 0x61c2c14e4d8da2 0x61e38d89f50cea)) (q (w 0xa2c43a8c4b1115 0x156c270428b8e16 0x3a462b387908e17 0x3b54723878d14d9) (w 0x15bc6ff81268f1b 0x125c6d9857f0d6a 0x3fb608789869f87 0x3a427f8cb3112d1))) (q (q (w 0x396472385850876 0x4ec1b680f11406 0x3fce59888ca9d23 0x238c7f94ffd9f06) (w 0x3fc47fe8765140a 0xaec2304ff18666 0xa2a7f9c3e306aa 0x28cc3c64ff19fe2)) (q (w 0x1e362e6813b1406 0x3ff63db884f0e31 0x1b7c4658ec90bba 0x23ec551870d083e) (w 0x22ac6e788ca9547 0x77c4328aa3081e 0x5bc036813b02da 0x232a551c46d0276))))) (q (q (q (q (w 0x1d945018a331d4a 0x3962551c46d1546 0x232c3b285dd087a 0x2a8c4cc8fe502da) (w 0x2a8e09d85f508da 0x26dc09d8cdd02d9 0x1e343b24cdd9546 0x1e3655189b719ba)) (q (w 0x23ec3c68f9f13bd 0x11b61458ff108da 0x1e3621481eb0ca5 0x2702236c46d1f31) (w 0x3a3c4cc8f331d7e 0x1ec43da8aa90eda 0x346a551c91d0666 0x10f44654cdd87fa))) (q (q (w 0x3e7c4ef8aa31d92 0x159c3c44aa391f6 0x3c42e684350b0a 0xccc1b9825f06da) (w 0xa2c2368aa284bf 0x222c7cc8b311fe2 0x11602285888517 0x3b72145cb310515)) (q (w 0x3f4c44c446d96b6 0x1e26117827104da 0x15e2551c5dd1195 0x3f4c66a8b5b8d72) (w 0x13b627584ec9d4b 0x3cce2bc856d0be5 0x2d427ccca4f1f3a 0x3aa42c48675094a)))) (q (q (q (w 0x2d4609a8a031466 0x2d443e08def12d1 0xf5c20b84031196 0x3d44558a270e1a) (w 0x105e551828b01fe 0x12125a8c2111bc9 0x127427c8011002a 0x39343b24de58942)) (q (w 0x3aa646581351d5a 0x340c00a84890af9 0x340e27c80110016 0x3aa27cec2771fa5) (w 0x9dc7cc899900e2 0x23ec4b4891d1fa6 0x22ac389858112a2 0x3d407f83bd1546))) (q (q (w 0x105e20b89b70516 0x198c551c3151d81 0xedc71e8fd30f12 0x22aa3c4c8db1132) (w 0x3d43c488fb1d4a 0x3e723c4c28b01fe 0x3eb47264ea5845e 0x38fc179869c9d53)) (q (w 0x201c3018537142a 0x3a947e986831d52 0x23ec4558969040a 0x3fc3c483bd12a2) (w 0xbce20b85cd0516 0x105e23f84810b05 0x29b44c7851f1985 0x12ac4fc447f8b12)))))))))) (q (q (q (q (q (q (q (w 0x28cc7f5448180c6 0x84c7cb44ab9406 0x330e513870c8f13 0x3d44558ea5881e) (w 0xbcc754c28b01fe 0x18609c806085e7 0x27d2240c1390901 0x11fc536858505da)) (q (w 0xbce179893688ff 0x3f4c71e826d1545 0x4ec72f49f59f72 0xf5c7fd88ca9547) (w 0x357c4e0823b069a 0x2aa442789f5123a 0x25a444e87b10f6e 0xccc07f88fb1156))) (q (q (w 0xa2c1db89370276 0x892179c2f306da 0x1e22112c23b046e 0x3aa417943b7881e) (w 0x391c0228e9085e7 0x24da022ca030276 0x1ecc56542f385e6 0x10ac44e8dd90f13)) (q (w 0x28cc23f49f58b9a 0x2cc4179447f9406 0x357e1008e2285e7 0xdb407883330449) (w 0x25c43468f92844b 0x3eec555468d8dd6 0xf5c3e08e069c7b 0x25a44a888cb1cb2)))) (q (q (q (w 0x1a3420f85c30e1a 0x1bac73d8ded1b56 0xbcc47d89df1156 0xa2e598828b01fe) (w 0x24da179cd1f02e1 0x1612346cb310516 0x397e2eb8d1f8aca 0x263a082c8790209)) (q (w 0x3b82748c735028a 0x31d46554ea98ace 0x222a655ceaf0c06 0x159c2c2468d8d1a) (w 0x1a3206ec10501ba 0xbc0df468d9662 0xe640a88f4e805f 0x190c29a805a837f))) (q (q (w 0x6844a844c5898a 0x3d3e29486389dc3 0x13e4008800b11ed 0x184c43684f70aa6) (w 0x3ea20dfc1bf1502 0xe640df8fb5078e 0x15da0dfc6d104e2 0x5427c8489090a)) (q (w 0x154c1e3c0110016 0x184c43684f711ef 0x3bb44e04f979502 0x1b7c0df8d7b123a) (w 0x28b45d98b5f12a2 0x1f0c5028a331552 0x17741f2845b0f82 0x25a446588ab0862))))) (q (q (q (q (w 0x77c2c088fb13be 0x1a347cb820d0432 0x209e3ce8826837f 0x26da415cf531055) (w 0x6fe5988937037e 0x3bb241bc039106d 0xccc7764a6794ce 0x69c5548ebe9f33)) (q (w 0x30ca0d3cc970f62 0x3e7623b847905ee 0x15da7d4c10d0af1 0x9847234fb58ada) (w 0x1d9c5548a409f73 0x39c607f8dcf1ce2 0x6827f5c5270d35 0x16227f8c16d16aa))) (q (q (w 0x18be5018e470c5e 0x3fee19483ab08e1 0x3fc3d3c7a702d9 0x3ffe199813b03f2) (w 0x2aa45018a25069d 0x2662800c7670eca 0x191c4e050038c92 0x4006800816ca00b)) (q (w 0x402609a900781fe 0x28b27dcc1471f71 0x402e21e81471666 0xccc0a38b3311c5) (w 0xca41cf847091c7 0x403609d8b489667 0x3c2e5028a031e15 0x403e432806d1331)))) (q (q (q (w 0x404615482ab08a5 0x8ae20684450455 0xd242be80071ab5 0x12a44fc434986ae) (w 0xcec06f8d4886af 0x1b5e1d686d6a027 0x21aa80ac7a51d7d 0x15f280bc1470276)) (q (w 0x2c0088489024e 0x19bc6f284f9002a 0x37146ad85768cdf 0x97c72c50198e12) (w 0x1d945548a051406 0x1b1c759425f8ece 0x406e72786d49d67 0x3fc7d8cfb102e5))) (q (q (w 0x391c7c8501d87ca 0x1aac35790189f23 0x3cc43768de4a033 0x97c7474f319af6) (w 0x245212fc13b0b9a 0x2cc447a501f8c8a 0x408e00a8126a043 0x408a812c2191f2d)) (q (w 0x13dc2a98d030016 0x11ac540861310da 0x3da2681d025081e 0xff61fe8c331a36) (w 0x3ab27b4c5e51bd9 0x409e4cc902380e2 0x272a4ffc11d13fd 0x34a5aeca0516ba)))))) (q (q (q (q (q (w 0x30cc7d950298186 0x40ae09d8ff09f67 0x3d7c7a3893f056d 0x24fe33186b30dde) (w 0x3d6a7afc44b1be1 0xd8a7adc2a90652 0x8b41188409073e 0x402e2ee900aa05b)) (q (w 0x274a817c1352001 0x24fc79850319b8a 0x3cc610c886c927f 0x1822347c68f1ebd) (w 0x3940934f5f8a8a 0x36cc7af8b06a067 0x2eae5d58ec8960f 0x3ab281ac38b15ad))) (q (q (w 0x3a3a81bce590eca 0x8ec80e4b7396e6 0x1acc1ad4e8f83ee 0x35ec6d78a891ca2) (w 0x1ad4818435b8cc6 0x340c388870d0cd2 0x36be323890e9a07 0x4002728c30d105d)) (q (w 0x1aac36a50398b86 0x38ba81ecd7b2077 0x1222717cde50cde 0x35e4008903f89f2) (w 0x15dc7ee8f070d6a 0x1c326bccde51c5e 0x168c7c14e2fa076 0x1a9c74b503b8852)))) (q (q (q (w 0x10ac2ee9036a083 0x280c2528c7ca06f 0x96c3b2863d140a 0x31f609d8b6102e2) (w 0x1d2a63fc41318fd 0x1a1c7db474b8bba 0x410e10a8fd89f6f 0x1812822c79519a5)) (q (w 0x117a823c53d0b72 0x24a45655049860a 0x24a621e81471442 0x41224b7c1f312dd) (w 0x102476e4acb885e 0x3b763318a89081a 0xd8662483610af9 0x3d92624c31b056d))) (q (q (w 0x3aa40824f6583f2 0x412604784e09d53 0x412e10a839508ed 0x38fa614cc290e19) (w 0x1774494504d84f2 0x41460f988b4a09f 0x3a464c7813f1d21 0x3bfa3fec7fd0b81)) (q (w 0x19c636505380ce 0x41560338b9098db 0x23765198a0311b9 0x415e1f4830908c1) (w 0x416638a82ed0cf9 0x1c6a82dc1df08ed 0x84082505d887e 0x15fc44f817ea0bf))))) (q (q (q (q (w 0x3c360a08f0ca0c3 0x418e08080f90e79 0x2cce2048cdb1665 0x188a7d4c56f1f51) (w 0x1222832c5090a0e 0x8cc57750678016 0x322c1ed5069845a 0x138402684d8a0d7)) (q (w 0x39be1f28e6ea0db 0x41be2ee814716b1 0x1622407c125101d 0x3a4a838c139095e) (w 0x24fc6bd4e938ace 0x7840b8493f9f2a 0x110e2218b6aa0e7 0x2dae6458b750e75))) (q (q (w 0xac615a82b118fd 0x27025bad02d11bd 0x191c4e2502d990a 0xf940ff8b24a0eb) (w 0x265c6d78994a0ef 0x41e632489429b5f 0x41ee18887390f3d 0x26f283ed01f122d)) (q (w 0x41f483fc6490c96 0x4206323891ca0fb 0x27026d7d07d1b5d 0x4ec774507d8c8a) (w 0x26d46ec8d869dd3 0x116a4dac5cd0276 0x2cc46d743db87b6 0x41bc3e047638ec6)))) (q (q (q (w 0x248421589069b0f 0x3f263558fc8a0df 0x420e37484350e31 0x335431c8b29056d) (w 0x1b0c35986f10de6 0x1b0e224867f1b02 0x2b7a842c2110c1d 0xf9c59c50878bd2)) (q (w 0x30560928c14a113 0x1a6a845c0891745 0x1a0461c4c17982e 0x7ac21890889873) (w 0x274436986d4a113 0x2caa846c94d134a 0x7e4847c5bb07e6 0xc43338252a123))) (q (q (w 0x97477e50938c46 0x425632d8d689dfb 0x1cd43ee85b50209 0x1414050410590f2) (w 0x81e10386028143 0x2da621481eb16d1 0x40477e8c6906e5 0x1c0a84bc33301f2)) (q (w 0x156427b4b439686 0x67284dc6092133 0x278c4aa509d856a 0x21524f1c96d119e) (w 0x427284fc20103d6 0x1641c4509d8026 0x19ac2068710a143 0x42962f1909aa147))))))) (q (q (q (q (w 0x3cba853caad1351 0x1b744d450a98bca 0x1b7445550aba14a 0x42be36e88caa15b) (w 0x24da858c6dd1115 0x177485890091fbe 0x1c341eb90ad215e 0x1bb454c836d08aa)) (q (w 0x3f7e855821903be 0x42a47ef86dd13bd 0x11ac3864fdf8dda 0x184a7efc6ed1fbe) (w 0x222a7efcfdf2132 0x37fc7ef5009a04a 0xe2c5fc4fdf8dda 0x2a046d74bf998b6))) (q (q (w 0x426662d8bf90d1a 0x10241278f5308e5 0x19ba855ccad0716 0x42ac6ff870910da) (w 0x11b2337cfdf2132 0x42ac3598c5b0e0e 0x3fd2236c66f1512 0x1a346d78aad10da)) (q (w 0x316c337846d17f2 0x19be55688fa88db 0x1c1e5998f5b1f65 0x102438886211851) (w 0x14b469c4621995a 0x2c1c7e1854517f3 0x1b41ab4b0789d6 0x35e44e58b071332)))) (q (q (w 0x222c7ef86210d1a 0x19144cc4357955a 0x4202656c9c1160f 0x270434689cb0e0e) (w 0x232c09a8f2706ae 0x77c10d88651116 0x36be556866f08da 0x336c3778a7d08e1)) (q (w 0x2a641c590350812 0x4d479383571b5e 0x2ab4465888b10ca 0x19bc236821b03be) (w 0x6af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421964425521710937570674693505602948218884),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,693269394247027544480156811270),(18,128450877253388956818538501),(23,65893725906824593560191109),(27,69217054412140212074381445),(32,86441664369572614550798343),(34,8376949633909195151582347344945156),(40,13825794191),(48,10330568516987066195975),(57,178283314408939000453610389508),(62,1117003218775326857),(80,9887945740058032709636),(81,9887945740058838016004),(86,62871706577752443885592712),(92,389300641935207681905832873525591345864708),(94,389300641935232441916208542080267184160785),(103,58337533764408135539343493),(110,56826403581725785264809326602600103940),(113,124824616366432827151122451),(115,7342691439533838475398),(120,1491011),(130,20771337599837721755763337266649415684),(131,19949194611137382822494212),(132,1116979029519540358),(137,4685909879624235917343),(138,55617266207344130883035289),(150,1396149973036507155),(165,140203236540614),(166,869295893689606294),(167,212945636025492529259076435972),(195,63477573991950504935607605853692813374),(196,9933234309),(200,10404391531424638009371),(204,8080475631340185878675),(207,115457101809195093984813111),(208,1387141674270367764),(209,135254830145734),(211,28409064391208423985656142097124633493288001970198),(216,11806335077677747380245),(221,140201625723056),(223,9372085527155850346583),(225,8744603462786767626394),(238,389329884951174371177438964367626783047694),(259,12986944728737795022865),(274,421967749017621098016838501415330152333316),(275,16845930644),(276,565269),(277,9408979023550479835298),(288,3568538476257635046128936893837132156448686086),(297,810742502202318980),(298,1026915284316102788),(299,1026919682362613892),(300,1026919682631049348),(303,21103644608690191010825628886476464148),(307,10847144917140509089798),(317,819750800968704134),(318,1035923583082487942),(319,1035927981531652230),(321,1072075721353374567144484126761),(322,19647332235249081641074710),(323,8412530502476195242009),(325,76473081297118850762317849),(339,307041168638461097597651427356),(342,11363464594523139940357),(344,16980074677),(345,20771337592410081520240230993746149422),(347,102266259734690),(353,136345952182359),(371,869295345544487036),(377,29319919473846178935914504),(380,127008492937417),(407,2535563670948496279326200072478766),(420,4807495640199345089049615779922099),(427,9335065917328345727063),(429,139104932896936),(432,76473265985267862752174261),(439,1040455223679312073),(447,855785096552431766),(451,29319661219429147404869652),(466,101715093651496),(475,9335065917328412917917),(481,126035017979635242799349786),(483,14631420108),(484,106115020169369),(486,14430085321),(488,1108009767241474203),(489,12986944728738600427593),(493,1000352269719158944142620622877),(496,1711436584052023325),(503,11363433064927097757716),(507,51177428023221085793878941840464576518),(509,869298643609600157),(510,76473265890690621108625570),(512,1139514621721690274),(520,3579082729299630088217),(521,16980025517),(523,188022797295683),(524,864795044384989340),(539,1720444882952609823),(545,9224241334949502181530),(546,1148524020670759074),(573,11806208975237504303121),(574,14094147737),(575,8376949633909195151592244694401028),(576,3468379739159299039239),(577,314467903397401868480129982505),(578,887298196832829572),(579,896305396087570564),(580,950348591616016516),(581,124804368744580),(583,106115154485405),(589,1031448572972146821),(593,1026932878649892996),(597,15237582609869883826198),(598,262474421489161483201370275844),(600,12027664488512367419398),(601,12027736547755672788998),(610,609136323133350497794323972231),(612,963883583378350214),(613,1035941177416278150),(614,1035945575865442438),(619,8707894637619850805385),(621,8301940165559205372040),(626,1513259508011958288),(627,519972560299795235629690440237428496515116),(628,15053020595190753755202),(630,139652943757517),(631,1148544912331382946),(632,932334193106534532),(634,1148556458747240655),(635,16980336840),(636,119860593524899),(665,122607224676495),(673,24483625863555102978187268),(692,1801489334743490578),(698,13208620918393862373446),(707,12617964804669790478343),(710,122608969900183),(713,122060220711062),(716,1013428127551529110),(721,10367493555622657843225),(722,129661795582611912733114394),(725,1108007568553951367),(735,262472305979671133941301526556),(748,1540281106178498585),(763,38388006895667805359087654),(776,123709957939360),(780,15436906723),(784,1139536612759625909),(791,15237474527328594223126),(798,130857387475110),(800,1482899),(808,208915598762076),(809,215421214167891416914290016281),(810,38387453493357689371549721),(811,11806353092076257017881),(812,28412966809682179250135048),(816,1639370194458083372),(823,12953510051),(825,1135037413527748780),(830,1648378493358686254),(838,1139537711398584407),(839,1148541613930717359),(840,1144045712428351662),(852,14429692057),(865,9408947490106750984354),(875,136905708019881),(891,1144052860663316666),(899,9335079428127227977890),(901,1013420430231478408),(916,140203706269886),(917,14093884498192089202719),(919,11806353092076256960529),(920,11437553313091718209561),(921,1769950938648330244),(922,1787965337157812228),(923,4990042273254063605149242020479144),(924,1751958533056086060),(925,1823994134176776196),(926,1842008532686258180),(927,7748447747163028619411),(928,15385147558008749203476),(929,11363464595622852796441),(930,1769972931565568044),(931,3449175),(932,3547445),(933,38386604821521011883319304),(934,136905774579814),(936,3318029),(937,1720444884026400827),(939,3481873),(940,3547409),(941,549710364806472495737670254724),(942,14020088513049668321325),(943,140203236393136),(944,2629943),(945,15302459560),(948,3449113),(950,3514649),(951,3547417),(952,3219739),(954,3318043),(955,3350811),(956,3416349),(957,227799103071384259407772860436),(958,3514653),(959,3547421),(960,3383583),(962,3514655),(963,3547423),(964,103374632023873477340020758),(965,17614238560735380151456110419145769004),(966,26296534923593984560586777),(968,252559716987521837668862312452),(969,14794766178158820032578),(970,14942340130748496445506),(971,1783483730447679532),(972,124826092304153396034289690),(973,1819512527466643500),(974,1842030525603495980),(977,11252991316006586122306),(979,18135842874288826065534996),(980,3121461),(982,1000352270494106844473351045152),(983,29319845686869884097691656),(985,3137847),(987,3547447),(988,1878068121400131634),(989,14020088513049668362285),(991,756685010740740136),(997,3547457),(998,3252551),(999,135254830145559),(1000,3318109),(1002,3449161),(1003,3481929),(1004,12986944727638752878617),(1005,12950091770787864870978),(1006,14610298737421724516418),(1007,1026900988382969956),(1008,900800198816596040),(1009,864771401797632064),(1011,11437229051169768464409),(1012,1134987379439861884),(1013,15237582613719651172374),(1015,3137879),(1017,3514711),(1019,1143994578694602878),(1020,963850593599782998),(1021,1031427681043259561),(1022,307041169708493860410606764060),(1023,819735405523927094),(1025,136905707921561),(1026,1035908187637710950),(1030,3514721),(1031,6678405983749633261592),(1033,3416421),(1034,3383655),(1035,3449191),(1036,3481959),(1037,32947139744644019507281964),(1041,1008886589873487968),(1043,33551602663459632861003820),(1044,810728206269186100),(1045,69822587354720235020370070),(1046,4686022487208448499743),(1047,26296534901074886576562205),(1048,110511791440006),(1049,101167217795225),(1050,1134992872366907445),(1051,51178016225478991900676069276831260692),(1053,29319919505397767626555414),(1054,125908041670792),(1055,37783433282875301464145940),(1058,1121500773102297223),(1059,125909182521480),(1064,900803498021822473),(1070,11437553318590417354774),(1078,15101190304),(1084,548888),(1085,1466516),(1092,7932955736791659626649),(1097,136354073264332),(1099,84122639171612),(1102,11437553318590417379350),(1103,7268841412844082880644),(1110,1116993323170717828),(1112,9076653871010986516646),(1124,1112492474403037348),(1128,16980590653),(1129,3468379716618840866835),(1130,11806488200064943783967),(1132,8781690611767021191318),(1134,1022644862607760090003017424928),(1137,28412966809700322802835487),(1138,1071983720276615343),(1140,1040449724912705683),(1142,1040455772025577638),(1143,1144044063160664238),(1145,16980082861),(1147,123709689569486),(1148,118210789040263),(1150,139103322087600),(1152,123709957546129),(1158,93696436884977388666396697),(1165,40878426356972696075192227474720342164),(1171,125908041670854),(1172,572008835561480223),(1178,1108003719927357575),(1183,16980418729),(1184,130857253478605),(1191,1035941177416278183),(1195,11806353092076257116189),(1196,1148541615004549255),(1203,2039991),(1207,12986944727638753157151),(1208,17114833069),(1210,1108007568822427783),(1211,7563957791726800871560),(1212,77078282130749907755303060),(1213,113812943962248),(1214,828761848245551251),(1215,609136020754357694537387278470),(1216,77075810226508334890238102),(1217,38387195225417763256680495),(1219,136349240836228),(1220,14429888665),(1221,756688860038086696),(1222,15369691337),(1223,983027757818548728225922727940),(1235,15237474523479968129046),(1242,38387195238940657437827097),(1247,21104030009139818081447655068085469228),(1252,1387199398966370324),(1257,1026936177453236356),(1258,208924121587772),(1259,11806488200064138469401),(1261,12987079838376689066064),(1265,96723437379950970898186272),(1266,11806208974138932191261),(1267,12618036868861838114889),(1268,12618036870511105556559),(1269,139105000063037),(1270,29319919527889374464344072),(1271,1148524020133961878),(1272,1720444885033271358),(1273,14093884498192760234015),(1274,38386973832963681350492182),(1275,28412966809682178847457300),(1276,28412966809682178847457288),(1277,3579060201952221798408),(1278,12618009843414641926166),(1279,869298094323679385),(1280,1148536116574019782),(1281,3383639),(1282,3383607),(1283,11474446839726003904543),(1284,18740379584583234373206036),(1285,3416445),(1286,14056855885013754445856),(1287,37783433354953239219109968),(1288,37783433354953239219109920),(1289,37783433323428041827393568),(1290,130857387319462),(1291,140203706269907),(1292,4686035998005518393373),(1293,16020111946448387969302548),(1294,232759024547822918320613670929),(1295,115463853326531619990200342),(1296,12655038443398636167190),(1297,9150274186628532019249),(1298,1540282755446104086),(1299,2056340),(1300,16980476052),(1301,1396149973036736534),(1302,11437373172956055117855),(1303,17114833132),(1304,1148539965200285846),(1305,3383679),(1306,314474552489432276284576596023),(1307,38388006873161902521286687),(1308,16980271292),(1309,115462211281029),(1310,138002199650437),(1311,11363464594523139842073),(1312,11363568183911840456729),(1313,12618009843414641926169),(1314,101715093749800),(1315,16980566252),(1316,17114833084),(1317,14094344345),(1318,1715907196182986784),(1319,15101313225),(1320,16711688361),(1321,140204712665269),(1322,1589822351347335190),(1323,3137889),(1324,1724931989905735712),(1325,2548021),(1326,9150157071043290169397),(1327,29319919527919614859722784),(1328,29319845686888028388589600),(1329,1445708813008764960),(1330,240188780329896536974230421536),(1331,250083535267882063511752671273),(1332,1040449725517078678),(1333,101709120864280),(1334,115465033918161135642271766),(1335,14094541001),(1336,77078355922233101225754797),(1337,14093884498192558989367),(1338,16711590057),(1339,3137857),(1340,160950945671151468505186172948),(1341,1112492474403037332),(1343,13758963860),(1344,15101141152),(1345,756688860037414952),(1346,16711614647),(1347,136349710721076),(1348,16980418748),(1349,240188780588186987199350358025),(1350,262470492037476332793191841836),(1351,16711868600),(1352,103366442524819),(1353,896315842521899142),(1354,7933005284632488460420),(1355,9076626847213796114495),(1356,139104999710901),(1357,1761428),(1358,9408695262688423854230),(1359,11806488217657465503775),(1360,16980025501),(1361,945889557857517472536567668761),(1362,1148554258851373191),(1363,105015844151461),(1364,3416373),(1365,16980222140),(1366,16711688375),(1367,112713432014995),(1368,12986944728738600050713),(1369,1148522920622260386),(1370,38388006850631808615448607),(1371,19647258416744840498020384),(1372,136905707921577),(1373,124830114095222515898785879),(1374,1720444883154198590),(1375,139104194699472),(1376,7932928714642126086279),(1377,17114800312),(1378,1144045712428294318),(1379,130855844028613),(1380,1126021967331434643),(1381,11806488200064071442464),(1382,703187724824897537175839735820),(1383,7932928714643804045462),(1384,130853696282789),(1385,869295894495019144),(1386,9334921797191997825177),(1387,9335079428127295185064),(1388,1265541735216627734),(1389,14020097521897922011165),(1390,7416419867933875028113),(1391,135254830145686),(1392,314474552304843223513463930918),(1393,11437553318590417354790),(1394,1855518784765788192),(1395,38385793119740276106379296),(1396,38388006873149807692054560),(1397,7416419867934143488133),(1398,16980222153),(1399,125909249630372),(1400,9076816018191838306482),(1401,13758963848),(1402,274854729019115366590001463342),(1403,1148557009711120606),(1404,38387896201690914952200230),(1405,869298644079460514),(1406,38388006895683748747452445),(1407,1589839396126556220),(1408,37783433305410893599178784),(1409,1387141674270367780),(1410,828762948898160788),(1411,136352864460901),(1412,1396149973036736550),(1413,1139514621251829917),(1414,38387896215219308503482400),(1415,1144014365272825887),(1416,9224480046622017282231),(1417,2810167),(1418,1135026966690889852),(1419,11437553318590417379366),(1420,1711437685778513980),(1421,37782916796576829731733536),(1422,7121271975399509983389),(1423,29319919527907518889558048),(1424,869291495843684413),(1425,4612235510912603635741),(1426,19647332235247982129479712),(1427,19647332235247982129446932),(1428,1071976571437711533),(1429,37783433305411993916112928),(1430,15973613741),(1431,1544788004811014176),(1432,2040039),(1433,9334921796642577653922),(1434,1135037963283595468),(1435,1148555905367113890),(1436,37783433354935644885319712),(1437,37783433354935644281241632),(1438,139101979811997),(1439,28412966809694825110355993),(1440,846763051944345621),(1441,114856734306271119425634364),(1442,9150584977888808198276),(1443,1135037963283333292),(1444,10330613552982870114321),(1445,130855843790957),(1446,11437373174605322559519),(1447,846777897297813668),(1448,123709957578897),(1449,37782916774043986845630496),(1450,2531609),(1451,828761849185280148),(1452,15237582613718174720022),(1453,1859732),(1454,1022613434336321741398120587289),(1455,1720444882952634419),(1456,18740379517029239962648584),(1457,12987070831177568067609),(1458,1108007568822427798),(1459,1026935627428962436),(1460,26296534901072136656592904),(1461,8215069157966257656968425051930630),(1462,11437274089914821238809),(1463,1148557009711120574),(1464,100061396803607),(1465,1764750391388116592179034271719444),(1466,1139510222869782592),(1467,1396146124611698710),(1468,1720341),(1469,12101951365465422479368),(1470,99139665507487280553050120),(1471,16711606453),(1472,16711999672),(1473,125909249327237),(1474,1540278906014556182),(1475,8781681617762845589669),(1476,19647258394216945212899336),(1477,180758892994059742028757147670),(1478,10330505466592283009046),(1479,38388006873149807557795872),(1480,10330415389651463372805),(1481,10367317894894614470681),(1482,138003609215111),(1483,15790975927630359339028),(1484,15369142405),(1485,11806208974137992675337),(1486,9371909852130196578344),(1487,1126035161940942995),(1488,38387453493361538668937248),(1489,828746454143139973),(1490,16711491737),(1491,11437274089915827929119),(1492,314470321470415540720478142508),(1493,215420307399717210549720915988),(1494,14094114949),(1495,14430011540),(1496,11806479192864883712025),(1497,14093884496542821785631),(1498,15973589168),(1499,103367843513964111937658905),(1500,77076142290422957662797969),(1501,1139511872942645421),(1502,2150128559605231334346751075393563),(1503,139650863194285),(1504,117657945956485),(1505,631419243840446821342454792354),(1506,9076811512392852299974),(1507,1108009218089869510),(1508,118210789040275),(1509,135254360244374),(1510,1117010917370028164),(1511,11363649242107861958661),(1512,15975024496765919461384),(1513,8412562077158187901096),(1514,68009198625294443101831325),(1515,9076694401758298259591),(1516,828761849185247365),(1517,15053034108739421585474),(1518,9408708773487171616928),(1519,8301904128514037399709),(1520,828761849185206425),(1521,123708817088672),(1522,123709957988512),(1523,123709488226464),(1524,26296424243129542303277076),(1525,7121289990349184581792),(1526,8523251547150365376687),(1527,58337607600940520094040209),(1528,9408708773487305965734),(1529,2040023),(1530,139105000005820),(1531,1108012517093875847),(1532,1004417080006090885),(1533,118210654806169),(1534,1873567272162672702),(1535,9408911461310067622054),(1536,1022418282630906004),(1537,130856984846512),(1538,1067447680156934276),(1539,9408947485158948569250),(1540,15503483006),(1541,1013430327111630998),(1542,869295345544478880),(1543,8523224525002509566087),(1544,869295895300382880),(1545,628947895979257966596365402260),(1546,1031425481885761669),(1547,609137833626438655983547187375),(1548,117659959222405),(1549,38387453479834795660148768),(1550,122060220588185),(1551,314474552120375782775898505247),(1552,77078171616918101954863252),(1553,6936718953624775065733),(1554,38388006850641155605127193),(1555,9408947493955041632418),(1556,16980148412),(1557,123708548628616),(1558,38386973832971928358608918),(1559,125909249663177),(1560,15100272673),(1561,1139516821281816738),(1562,1135011022027219100),(1563,1148553160883159219),(1564,1108012517295775942),(1565,1720444885033402430),(1566,1040455222470705287),(1567,14093884498192089227295),(1568,9297978754048064987190),(1569,9408947485158747242658),(1570,9298194926832661831741),(1571,9298059818841827450941),(1572,837766849014022289),(1573,16711606441),(1574,11437373174605322436639),(1575,15101313231),(1576,17114603727),(1577,950367834143244420),(1578,26296534923593984560586772),(1579,1387141674538803220),(1580,9408708773486836179104),(1581,9334921796641772290208),(1582,6493974569610130817105),(1583,7047444454062500708488),(1584,846777897163571333),(1585,1148557009710866622),(1586,9335079425378516115624),(1587,1022421581367271574),(1588,14647012062339038109700),(1589,1130538760830238870),(1590,10330361346456203501573),(1591,12986944727639021322271),(1592,38388006895683750760792096),(1593,1396163717401862163),(1594,12987079838376621506589),(1595,9408979024651467980990),(1596,869298094457921700),(1597,9408956492909435797708),(1598,589329277375936477927898816520),(1599,139100369043618),(1600,14094344349),(1601,136904097587335),(1602,136354877710377),(1603,1148536116574019785),(1604,14094344325),(1605,14942159953224739758086),(1606,15385147558008279416877),(1607,62871559003799854209179781),(1608,11437260579116945760281),(1609,136347965464671),(1610,3137817),(1611,232751467765222564116929134614),(1612,115758115495227372037423126),(1613,13023973324872827199510),(1614,68916520251368112685056157),(1615,1711436584052072507),(1616,38388006895662306659917849),(1617,14429888669),(1618,262470492148165809933201719312),(1619,14094249317802137567326),(1620,940931148534558564588571697184),(1621,65803925514002631188525785215066701853),(1622,136354744303719),(1623,140203236507838),(1624,389329884951174371177438968872876080545810),(1625,9150157071043290112029),(1626,108312969494662),(1627,13154689157),(1628,11806479192865621934111),(1629,127008023060630),(1630,9297974246605583335548),(1631,968389382095954055),(1632,115461676867485035196833886),(1633,16980082836),(1634,1148557009711014095),(1635,9408978994413287415970),(1636,9150490364358582894632),(1637,65894390187793823386845316),(1638,269902968788186869195566759980),(1639,140203236565158),(1640,1589840494832894014),(1641,14905446628855839596585),(1642,127008761110703),(1643,7121289990349184696495),(1644,1445725307562344510),(1646,1139516821281841314),(1647,1724914395572043808),(1648,38387896201692564689485856),(1649,9408947493957323702462),(1650,1116978477883990077),(1651,136347965202495),(1652,314473645684265489936201023517),(1653,19647332235236435579551764),(1654,136352864444457),(1655,136354744303657),(1656,9335115446478148223133),(1657,84631005870881713032470548),(1658,869295894963937341),(1659,74961333821337757129318409),(1660,9335178503470605254818),(1661,38388006895683750760775712),(1662,136354073288905),(1663,38388006895682649101434911),(1664,9335083936125573103778),(1665,76472970819342787130368180),(1666,1130538762374013094),(1667,122408425186410819356295234),(1668,119688342092277903713206338),(1669,1761301),(1670,9076626847212990808211),(1671,29319919527907518755242016),(1672,15827450544176243048456),(1673,8449626707038980866180),(1674,77078245480477032680317118),(1675,15532302638996890222600),(1676,12987070831177568362525),(1677,106115355779234),(1678,7121289990348714778769),(1679,1540282755714834454),(1680,240188780329932567419241570324),(1681,99515802632220),(1682,869298094524858513),(1683,38385793119740276307787798),(1684,2535541380471338592508879848054809),(1685,37176867309135595300978710),(1686,118210990350469),(1687,110514207334535),(1688,126450615525406),(1689,126459138351134),(1690,1035933474190000169),(1691,1035953271506206761),(1692,114362699792517),(1693,38386973832963681350451225),(1694,115461875736723),(1695,963817602948472855),(1696,11474167580812160262173),(1697,38387896273767753061204000),(1698,136905708019893),(1699,1720444885033402462),(1700,28412155085398837223964697),(1701,1148555360443285679),(1702,17114833101),(1703,6789217068525882196125),(1704,2089209),(1705,1035945568818085929),(1706,1139547607807819828),(1707,1121521665902821417),(1708,139102180974737),(1709,1067478469435760772),(1710,86441664383096057816621070),(1711,10330505479785952755729),(1712,3456759802610970293228846808983953707041439748),(1713,11806208974138261053457),(1714,12986944721041146249247),(1715,140202431144134),(1716,14020088513050138124341),(1717,905331838540906661),(1718,12986944728737324990481),(1719,12986944728737324933137),(1720,106389051217826614702506001),(1721,828750302635163781),(1722,8449559153044570308740),(1723,1035950524204638342),(1724,9335083945472294289560),(1725,16980590821),(1726,9334921797192467628192),(1727,8781614059370522738822),(1728,1148544911525945506),(1729,115759333124481663594061846),(1730,125908041703600),(1731,11843381700307326525471),(1732,29319919527919614859411478),(1733,37782510954696409440813088),(1734,6789217058628868120709),(1735,63778253305456582278062212),(1736,1035950523265114246),(1737,74357424376962982666748038),(1738,136901345706137),(1739,828750302635262087),(1740,37178048044889095121666070),(1741,309514329740872988338164072470),(1742,125909249466541),(1743,12986944724889504325663),(1744,129757876101284),(1745,12618036868861838041110),(1746,129757876101316),(1747,815243901531111464),(1748,609136019573626447386241253544),(1749,140204712665245),(1750,96718677692073663508422681),(1752,1761476),(1753,15369650377),(1754,129757473218736),(1755,11437445226701466705942),(1756,29319919527921814218211350),(1757,4612122917624860639254),(1758,114859759342597481028755488),(1759,2251609936497299083896645445173292),(1760,11806208975238779346969),(1761,9224480049372071608498),(1762,1720453),(1763,123709957873817),(1764,12986944727638283100185),(1765,123708548612232),(1766,8301904127413720400020),(1767,10330568523584068886553),(1768,10330613566177009647636),(1769,125907571515539),(1770,7932955736241568268438),(1771,17114833125),(1772,103670074941846170930438166),(1773,140202632265903),(1774,29319845718422569682706454),(1775,29319845718422571293335581),(1776,11437553313092724842521),(1777,13490167941),(1778,125908712800453),(1779,9408708772936409096342),(1780,5903665252851260727429),(1781,1108012517094449353),(1782,140204511650014),(1783,11806488200064943775769),(1784,1148548761964372158),(1785,140202833731774),(1786,16711606425),(1787,139101979844796),(1788,1040449725517054102),(1789,1013429776953188485),(1790,139104060186781),(1791,139104999710877),(1792,125908175888532),(1793,1139548160517480621),(1794,2547999),(1795,11806208974138932191257),(1796,1761413),(1797,16711688373),(1798,16711688345),(1799,1108003719927685270),(1800,314466089898014497342797111321),(1801,16711139395),(1802,139103590695076),(1803,38388006882169101775986713),(1804,2040019),(1805,2039956),(1806,1035911483957256216),(1807,1139541011276013700),(1808,15369576596),(1809,10330505461644010897425),(1810,140202833797328),(1811,1212563),(1812,9335083931727190958242),(1813,887310291930628229),(1814,140201759989950),(1815,16980582588),(1816,16980254925),(1817,1144037465621381325),(1818,7121298999746992775313),(1819,9076820502547864535190),(1820,58035265456512438152527895),(1821,103374594981762691779313686),(1822,9408979001009820156061),(1823,8523251547150365376678),(1824,8818579612809165349060),(1825,1148548762367180998),(1826,71939609680760917881831558),(1827,15237433991081509568534),(1828,140203236311206),(1829,15369781381),(1830,8377207150223629689048501349703702),(1831,1139546510780170408),(1832,215421213909605466986906886161),(1833,10330469431197724491796),(1834,1121496924677243037),(1835,1013429776953188487),(1836,15237433991081979469849),(1837,1139548157497426082),(1838,12986944728737324982289),(1839,1540300897656692758),(1840,1026926275069550656),(1841,136904097587350),(1842,37783433305411992103944221),(1843,31133418915280303409061913),(1844,12987079838376688615455),(1845,9076766473646994022553),(1846,114859316620739711664037924),(1847,11806208975238309601309),(1848,28412966787175725985407001),(1849,139103724937380),(1850,950360688592978068),(1851,123708548317329),(1852,125908242997412),(1853,140204712976574),(1854,4686022490505305563183),(1855,11474446838077608960055),(1856,8301904132363334844569),(1857,74357461319992925010313350),(1858,16711590041),(1859,12618036865012607426579),(1860,14093884498193632993367),(1861,9408974511706863960236),(1862,828750302635261975),(1863,30527775260712291088408584),(1864,983027757818548728225922801668),(1865,1540282755445891091),(1866,123708548587677),(1867,12618036865013211799574),(1868,945865335302799494),(1869,8301904129062719258757),(1870,85771571437601),(1871,123709957972128),(1872,139652338819167),(1873,1143967638042107934),(1874,139101174210708),(1875,11437553330685045162015),(1876,6936816843472422781061918690951172),(1877,10330469432297236119560),(1878,10330568530181138620424),(1879,1585320401457225760),(1880,136900472651816),(1881,136905774383158),(1882,8276094660117651752209828521984032),(1883,2515281262251981717995589676318748),(1884,262463237744553761983627837444),(1885,144294679032498808326202026140991415001134),(1886,122060220588179),(1887,11363649242107862130708),(1888,71637267356225689452093606),(1889,1067448230181314708),(1890,19647258425752038611853334),(1891,13490135173),(1892,11437373172956055117849),(1893,8486466154740724072582),(1894,15237433991081509568537),(1895,74356870835014338048475289),(1896,828750302635253896),(1897,11437445230550093045801),(1898,103367843486942513972305945),(1899,10330316306611169271816),(1900,1148555360645005502),(1901,123709018349713),(1902,139103590424744),(1903,15385134050510213890067),(1904,11364311342172256772116),(1905,968375085223272584),(1906,7932928714642595979400),(1907,6789122479188201316487),(1908,38386973832966430800666649),(1909,100617461989529),(1910,11363649245956354228265),(1911,15089914069593136472110),(1912,124826276812127629019258942),(1913,810742502202318997),(1914,17614096554156082120614521895129235460),(1915,1387177408666705956),(1916,14093884496543895789647),(1917,12130544221903226470881691335905116169),(1918,2150098843603716459575852614696964),(1919,15089828501747556081668),(1920,1711436585125765173),(1921,11363433067675876753413),(1922,14905541226988472623148),(1923,15369216133),(1924,1071986468787191953),(1925,15237447501881062907935),(1926,14647106643980540108804),(1927,869283245211238428),(1928,55617340012335922936791142),(1929,93091014645392451370721300),(1930,9408708772937214402710),(1931,9076838540037124972679),(1932,74356059178275094828253334),(1933,140203236565190),(1934,123708548292761),(1935,77075773310498890396647488),(1936,7121267459154894831764),(1937,14610298723676822274079),(1938,11364333886018043682836),(1940,1107989974287311011),(1941,15089733919010300411908),(1942,140204511649982),(1943,1148555358832697527),(1944,123708951240857),(1945,1144036915261587604),(1946,125909249400996),(1947,981897982156013608),(1948,9408979025749368823970),(1949,14905446628856040955950),(1950,6198808639032118452264),(1951,101167217795220),(1952,725163654659670032),(1953,6936696433976968118419),(1954,10330320810210796642311),(1955,102266461036706),(1956,77078245480481431196590214),(1957,1148554255159525448),(1958,76471679389622843269824674),(1959,9076838540037863366854),(1960,1013398437112283152),(1961,869299743725289634),(1962,314470018906806646047871598609),(1963,55617081744409742328144007),(1964,11363685274753373192237),(1966,76775866172376166591283348),(1967,123709957988553),(1968,1108012517094187174),(1969,1117016417277452433),(1970,84628386433217747979804692),(1971,15100805265),(1972,1148555359436939483),(1973,1116984526607818884),(1974,58337681405931764137042065),(1975,1148554259522642124),(1976,77077433585028865186873501),(1977,77077839584549018143350918),(1978,1391629878721429524),(1979,1035927981732978822),(1980,77077507466587350813245574),(1981,2150098845719631791801134055735300),(1982,7121271971552091701391),(1983,15101173920),(1984,11363464594523139973161),(1985,10330568530181138620436),(1986,58337459990954185596313753),(1987,101166882300067),(1988,1117024113858846924),(1989,314465182133603519358027694100),(1990,16980418724),(1991,76473302716614328085455010),(1992,232759023551541112353339916308),(1993,1139548156356477085),(1994,16980418723),(1995,16980385952),(1996,11363649245956488470569),(1997,1121502422502916148),(1998,76471679362596846855012512),(1999,1148557008704118946),(2000,1391626030229389320),(2001,127007486189744),(2002,136345280765975),(2003,136354743263273),(2004,1253523),(2005,1117022463114641508),(2006,136345280520215),(2007,981897982156275784),(2008,18135842811238431282331656),(2009,139101174349986),(2010,1794244),(2011,140201692618897),(2012,124825391327875843876003871),(2013,9408978992213727133853),(2014,702645111263600673),(2015,38386863053418398359117856),(2016,38386863053417298511839264),(2018,63473212966837899587181743815665393708),(2019,314467903397401870129397424169),(2020,9335183031809378451618),(2021,1144040757645844521),(2022,38385793119740276307787796),(2023,8301904129064732737693),(2024,139100570427549),(2025,139099899183261),(2026,14130597807717649653791),(2027,1130507972356915350),(2028,9334921796641302511769),(2029,1148557008704413871),(2030,1286291),(2031,1139534415481282743),(2032,127007553093807),(2033,1107986675685154966),(2034,1117003214949195801),(2035,846764701413154949),(2036,756652568838610967),(2037,1071986468653228208),(2038,1116979029250982020),(2039,860289795288826018),(2040,18135916674775919785852948),(2041,96725429056282854917668884),(2042,1139548711078707401),(2043,314465182133594508309072961556),(2044,96723437632088224171286553),(2045,869299194304995481),(2046,1400689311288639550),(2047,29319661129369800717606937),(2048,232759023736076107084845989908),(2049,136352864460841),(2050,136354743509033),(2051,232759023736076107085114449942),(2052,1139547060267655192),(2053,4685864846376405737503),(2054,84628386433217748785111057),(2055,1117002668414541833),(2056,139650796011693),(2057,28412155085388391460806675),(2058,15200572009439448866836),(2059,83568722632727),(2060,139104798671048),(2061,1139547610291798184),(2062,19647000085756718019190792),(2063,1026913080930017320),(2064,16711442534),(2065,84628017435291377369079833),(2066,139103321989273),(2067,693321382779718539340622848025),(2068,62870636662084321626095751),(2069,26296350433634148407255060),(2070,136354878750761),(2071,232759023736076107085248667668),(2072,125358420099272),(2073,6641530511650326749316),(2075,38386604798997516188327944),(2076,552147553871704218008820039700),(2077,28412966787176825497002004),(2078,16980582629),(2079,65894242622850078675615876),(2080,12618036865012607639574),(2081,9334921796641302454417),(2082,2150158270771006118245676664365097),(2083,12986944719391476154397),(2084,936859236566245521),(2085,7121298996998213673105),(2086,8523251547150365376647),(2087,69824827285535),(2088,756658068074594337),(2089,123615875086324775648419849),(2090,10330415394599735599109),(2091,11806208965891655467037),(2092,945896811412547758550583722047),(2093,869299194036617249),(2094,14093884489946221633567),(2095,1365185175439622160390),(2096,55617339940271181939146884),(2097,15089733919008555704326),(2098,125909249695949),(2099,65894242622850079749456006),(2100,15369576611),(2101,2150098845719558013830939430526982),(2102,114362699776135),(2103,9371765736939972976680),(2104,12618036868861837647879),(2105,10330316308810393894920),(2106,1144039658134233129),(2107,29318849481636657039179805),(2108,900819987944882217),(2109,32038674262801896899411984),(2110,136354743509065),(2111,126459138613289),(2113,1720444882952609847),(2114,1013431975908974737),(2115,1148553160010948758),(2116,314474553411841525468658655257),(2117,905324690440110213),(2118,7181353014),(2119,37783433305411991298637853),(2120,37783433305411991298613273),(2121,69219341984063331256017045),(2122,14020592917858610585653),(2123,540419908405385789073630399235132445892629),(2125,139103322226907),(2126,10940022939),(2127,79169199546393),(2128,74356280566225577106915463),(2129,16980123821),(2130,139103322202327),(2131,117660697682006),(2132,9408965501208470495415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b61c5862115ad 0x36c43888cbb1ab5 0xe14154840d04fa 0x1c369815b1e32) (w 0xd5c8538345001a 0x1bbe25a85908c43 0x15ac70481270af1 0x2ab41db89a914fb)) (q (w 0xede23683570c42 0x84c6fb886d09f1 0x23ac6d88a7d081e 0x2f2424246218026) (w 0x340c1e68cbf1996 0x3f7c2b58db11c12 0x18841db83971352 0x3b747ef835708da))) (q (q (w 0x1c1a236c93f076f 0x11b41ab83b711d6 0x1be41738b3288db 0x11946fb801485cf) (w 0x56c75e83830bce 0x2f7c62d8a7d068a 0x1b4c6d882e70c42 0xe4c1ab8fdf08da)) (q (w 0x14bc34d4357876e 0x11962f386ee876f 0x39aa236c06b1dad 0x59480446218da6) (w 0x132a1abc3571bea 0x31aa377c5250022 0xfcc7ff47078d56 0x1a2c2608e4294fb)))) (q (q (q (w 0x5740ad848495af 0x1d0e1f987429667 0x6e0b8801b02d9 0xfc6ae8e051899) (w 0x5c40838bdf8076 0x40ec3b290130036 0x316e09d85cf1e16 0x31ae2ae832501b1)) (q (w 0x215266dc21b01ad 0x340e0c188bf011e 0x36be78d8059199d 0x3f3a6fbcde50aed) (w 0xfc47c04e05872a 0x37675480dc9c87 0x39ae1288c011705 0x3292754c5b109d1))) (q (q (w 0x56c0794307860e 0x44a75ec573068a 0x38dc5fb4f2787ca 0x38de1f3811297ef) (w 0x7942e785bb163d 0x3d6e1a18d1a963f 0x18aa6d4cda908ee 0xd3c11a86a3212a)) (q (w 0x2eaa7c0c3e706aa 0x290474b4bab8666 0x1d9c3b28aa91406 0x3e1a7e1c0ff1ca6) (w 0x191c3ef4f878652 0x2f861d48be09fbf 0x1b1c1ce84511e51 0x3c00480130ffe))))) (q (q (q (q (w 0x1efa157c2b5055e 0x4c36e83b10c8e 0x2f821cec00f0012 0x23ea228c22d0462) (w 0x23ec1ce88f51662 0x3b4c1328240873b 0x1edc3a48b1718e6 0xccc37f88430f96)) (q (w 0x240c157842b0dc2 0x2cc440286d50d82 0x196c33188ff07ce 0x8b41ce88f10c4a) (w 0x23ac3f188e10466 0x23ec228882917e6 0x9060098009001e 0x10a445942af90de))) (q (q (w 0x8bc0078e82873b 0x1f6c2f044518466 0x8cc11686248bc3 0x30746c885968467) (w 0x1efe2b586d302b2 0x35b23edc6eb17e9 0x383447d482983fa 0x166a459c2af10de)) (q (w 0x1ad434288e18996 0x23c636587270e52 0x20ca58bc5250995 0x17ea419c8d70742) (w 0x341c7824be18ba6 0x235c691836897eb 0x77c1ce845e91af 0xf9c1f688d6873b)))) (q (q (q (w 0x8b4007823107ae 0x235e2f1860c8463 0x31ce19983e70509 0x16aa683c5e70b55) (w 0x7bc55a4d238bc6 0x35b682789de956b 0x2d226c8c55f1db5 0x46c2bd4e838266)) (q (w 0x27bc02a8bf08af7 0xd9276dc33d0716 0x3e43994f29823a 0x402670090748e67) (w 0x39b65548a0b1cd9 0x267281ac6af0db5 0x40d42bc50818c92 0x277c53a893aa06b))) (q (q (w 0x14f42db8604a12b 0xbce03882f2a133 0x23ba853c4c11871 0xb2e15482cb05aa) (w 0x1d32477c74d0db5 0x1b5449086af2012 0x1d32804c6dd06be 0x40244ce86d50c92)) (q (w 0x277c49d90951242 0x40760fb901ca013 0x15fc710803504ad 0x125c6ba8db2a12b) (w 0x95e84a803104ae 0x2dca5bbc26116ed 0xd465b4b738666 0x8141f38fb0996f)))))) (q (q (q (q (q (w 0x94c59882caa12b 0x42ae4ef834b196e 0x2022856c649139d 0x199431150af9cda) (w 0x2c961f38b24a163 0x2c92859cdf512a9 0x42d64aa8b0f0666 0x42de8558ba513bd)) (q (w 0x2fcc4d6813b1435 0x286e44782350666 0x42e62e585391075 0x18c1328ad902e1) (w 0x42ee1d68a8495b3 0x194c85ec3d71c5d 0x26b46258955161e 0x194e44781eb17e6))) (q (q (w 0x25b46ff86ab0dad 0x42dc85589df0ca6 0x10e43c84653919e 0x8d462590b48f23) (w 0x25b4467888f03d6 0x277c32989e114a2 0x278a329d0b72156 0x1f0c62588cf03c2)) (q (w 0x11541f283551552 0x25b24f1c0ff046a 0x25524f1c9e32176 0x78407f89e31436) (w 0x194c457888f119e 0x277c80490ab216e 0x3c641a182b68ca7 0x1b3c2608bc493c7)))) (q (q (q (w 0x2c3e3398db49437 0xd525e2c61711d9 0x34f2804c0ff07e6 0x3d141884d3d8ade) (w 0x1d1439d87a10272 0x118422d82e10f36 0x42ae75085fe9e8b 0x7ec23050b5901a)) (q (w 0x178c5b250b787da 0x15ee24c857aa177 0x15fa85fc117115d 0x3fc59350c1822e) (w 0x1c5a861c33303ee 0x28cc0828a730a42 0x1f0401080fb0086 0x2c9459382850b7a))) (q (q (w 0xccc5738b8f08b6 0xfb421590c30dc2 0x15e40158c52964b 0x8348608d970306) (w 0x7be0f7847a8057 0x33ea23dc1530b2d 0x12d40054c538b9a 0x12742bf44b59996)) (q (w 0x33ee3d98ea69997 0x2fcc49d892d187e 0x241413088b71aa2 0x24cc6fa8923174a) (w 0x249670689251662 0x2e94492901b1271 0x431618080c6924b 0x24cc863c6470749))))) (q (q (q (q (w 0x249649289311662 0x1b72863d0c71261 0x10c45744925924a 0x114e1e2845295d3) (w 0x2ce2864c3ed15d1 0x85c7b34d2b9a56 0x2ad61868ab4a197 0x1f6672c88070fb1)) (q (w 0xeca866c2ff056d 0x406c86350cf92ce 0x2cc486789391266 0x431e82788b6a037) (w 0x406c7cd8bf3125a 0x24c280dcd511276 0x406c36e49318c8e 0x312c4948922a037))) (q (q (w 0x2fcc49685dd2036 0x24a645b8d511276 0x349280dc005024d 0x3e6c5424d25841e) (w 0x2cb477950cf9246 0x1c7433a8aef1c02 0x177439887b7109e 0x1b842ac88b7087a)) (q (w 0x433c49288731252 0x98436a86af0d5a 0x241486786491256 0x29445f9892d1266) (w 0x24cc52889051262 0x1a7416c90cc8e63 0x96245bc3c50d3e 0x131c47c4931863a)))) (q (q (q (w 0x2bfe57f85fa91f3 0x11d2779cd51126d 0xce477e50cd87f6 0x3d6e7ad84709dfb) (w 0x31661058c591f09 0x212c3db87471c75 0x1a7433a8e89109e 0x2d2442b832d0aba)) (q (w 0x24cc1308ecd0eca 0xeb448289291662 0x4ec779893b0b9a 0x24dc1d788731f36) (w 0x1924598893290af 0xeb448288571256 0x2fcc4964857926e 0x1b7449b88571257))) (q (q (w 0x360c4f84857926e 0x24ce2e6813b125b 0x215c4978b310e61 0x1cc6779893b126e) (w 0xf4435f85ad0ded 0x1bde2a88d848b5b 0x215e18c8c331c51 0x225a1a3c34701e5)) (q (w 0x169c35f4897834a 0x3a607280e90b2a 0x185c367856b0af2 0x360e36790a6925f) (w 0x36166f286651b49 0x132e6b389750995 0x1cd229ac5352189 0x13224bac06900c6))))))) (q (q (q (q (q (q (w 0x28026d2cf1b1b5e 0x28062948525142e 0x68a50bc42b0e2d 0x27a45464e298d8a) (w 0x17540f686029c77 0x3e1625a85929de7 0x38ca6c7c0891b1d 0x1b2c57b4e3389d6)) (q (w 0x38d61968e349f37 0x3e6e34285ef1f35 0x17ea82cd0590e31 0xa62853c5d10a72) (w 0x301a498c29b1262 0x131c6fc50c58d96 0xd140ad83849bf3 0xcb478450cf8da6))) (q (q (w 0x62608d81889e13 0x362868c5c91519 0x121a869c215065a 0x38a46418e6301ca) (w 0x2ac62ea8ab09907 0x406a714c2e90f35 0x39c2d74e63801a 0x80c71140e78aee)) (q (w 0x406e6848caa9c47 0xaca86ac4a1175d 0x32e432b8461085a 0xbfc57b4657840a) (w 0x2bde37587271cb6 0x15ac6e28c831535 0x359629c8d649907 0x423a397c42b0e5d)))) (q (q (q (w 0x2ccc65d508f8dc2 0xec444650d78932 0x40439950d9923e 0x23762e688dc8e67) (w 0xb361e282cd1fdd 0x3452732c1ff1cc9 0x3dea68ac4c90a5a 0x1cd27f7c12b0262)) (q (w 0x1ce286dc12b0262 0x39da86ec42d0846 0x12fc78b4e778422 0xdec39f50df8da2) (w 0xe221bdc33d06ca 0x1b4413b88e505fe 0x5461784c885ff 0x18ec1c4852f02b6))) (q (q (w 0xf3c37a800d11da 0x185c19e856f0d7e 0x4441bd473f8da2 0x1afc1e883cb0e7e) (w 0xcf430b86d10ade 0xf2e088836886f7 0xadc127862505b2 0x4c19e861704ee)) (q (w 0xd7c79a43d186f6 0x39417f8385056e 0xf441bd8013067a 0xda239fc6d10c2e) (w 0x93e127862505b2 0xadc17f80ef1d31 0xf44476873f049e 0x185c006801306f6))))) (q (q (q (q (w 0x41a4228424f867a 0x3794858801085ff 0xe241e786bf0ada 0xcf431b84c900ae) (w 0x185c66a8d9d056e 0xdee34086d105fe 0xe2613c8251130d 0xf3e3138b830909)) (q (w 0x9e41e78b7f0711 0x185c127837b0c7e 0xf3a1bdc6d105fe 0x18e413c848704a2) (w 0xbfc12786170c76 0x1a4c26c43898da2 0x126c24b84870c46 0xbfc1c4837b21be))) (q (q (w 0xbfe12786170da2 0xf3c1288b7f130d 0x23ea127c617049e 0x3c5a127c24f16fe) (w 0x93c128c6d1098e 0x303a127c61705fe 0x57460742ff82aa 0x2d5c4c08c1286f7)) (q (w 0x37943114389867a 0xf4635e8576879f 0x1146086811b09e1 0x203a278c343154d) (w 0xc3485b46378222 0xb8427f8a8c8c73 0x327c230845b0e0a 0x18439a46939b7a)))) (q (q (q (w 0x1b2c843473f98da 0x180c2d8878a901f 0xdca3c5ceaf0bfe 0x1bfa133c37104ce) (w 0x23961f584590582 0x23b64f882ed1a8d 0x426a050c2c90141 0x47431b4aa78bca)) (q (w 0x33e15580ce8c6f 0x42a2607c1251cd5 0x15c46914c138de2 0x11ee2b9847a993f) (w 0x3e72500c5ef1401 0x1b343614d23845e 0xde09080368d87 0x209a45bc2cd116d))) (q (q (w 0x129c85c48278c9e 0xe2679f83889cd7 0xe1a4c7c417131d 0x105c748438783da) (w 0xd861b08710882f 0x3ada748c13b1f21 0xfb458f44fd89fa 0xa961528306963f)) (q (w 0x246a183c5cf0fb1 0xcc01747d99c1e 0xce09b8ad8805f 0x1a4a09bc2a51d75) (w 0x15643af42a58ca2 0xfec0cd84428ca3 0x1bc47b4419b8dea 0x6661a281988887)))))) (q (q (q (q (q (w 0x22c2349cab31885 0xfac6b146f59566 0x1a4e36686929163 0x1d7a48dcac71669) (w 0xbc431d4ac79b02 0xbc636486b3166e 0x121c24486210ffd 0x26bc32389b08c43)) (q (w 0x1b8c2cf870095b3 0x30fc53b8dee966f 0x4ec55689489887 0x340ad88e09d33) (w 0x3d4c1c048e18da6 0xfcc51f4eb78716 0x3aee3248992947f 0x3c5e36585e90b55))) (q (q (w 0x7dc2158cdf142d 0x3cfe1cb8b1c9e6b 0x23562188cd911a9 0x233266cc5e7189d) (w 0x170c3c44f699bc2 0x1a423c4c7b50fe6 0x36d429886730552 0x30ac4938291166a)) (q (w 0x1abc53785591662 0x10ac3c449278daa 0x223449c8f690276 0x20d410880d08f13) (w 0x174036834f10ce 0x141c07a899b02d2 0x15dc2bc8a6f0a1e 0x1e146ae80b70ad6)))) (q (q (q (w 0x7ac0998aa90eda 0x233458a87b10f6a 0x170c2f185e71ed2 0x34443d540b78666) (w 0x20d61998b2681a3 0x24e405b88ff1905 0x35444f090d9074e 0xe6c4a983ad12d6)) (q (w 0x233205bc91f0dba 0x293c4cd4867976e 0x24343da87f310ce 0x2cc44f089cd0f12) (w 0xeb44b583b11aa2 0x2dc4d583a71272 0x1b741cd895321b2 0x2cc44e640b7923e))) (q (q (w 0x19244e647898c92 0x1e263c480b690cf 0x2cd249cc6491335 0x36cc4e14b158cea) (w 0x1b544e686af0c8e 0x2dc3c4899b1662 0x1e266a28928816f 0x36ca494c3910711)) (q (w 0x18cc5364d118ada 0x1dbc40888dc9abb 0xc040694f698eca 0x3e7674289dc9f23) (w 0x2772843c56d1495 0x2b3a854c9b9016e 0x10f450f4acf867a 0x29c62068a70943f))))) (q (q (q (q (w 0x5ca4f6c07113d9 0x2d4a829c16d20a6 0x2d4e18483eb0cbe 0x19ca858c1170305) (w 0x23b2288c2db0a22 0x85456e50b78b9a 0x42e62e68e1695bb 0x59414083b30db9)) (q (w 0xce414247318e62 0x2e141b850d987ba 0x15fa5c2ca051406 0x431c49d50df893e) (w 0x248e6258d511246 0x1cc2192c3251891 0x2414492887312ce 0x14bc59a47319246))) (q (q (w 0x1cc6398892a8a5f 0x3ca270c08b09c1 0x175458640f3830a 0x1cba439c43103e6) (w 0x39e2397c84f0f96 0x1eea12bc57704ae 0x1eee1f58309149a 0x2372482ca771595)) (q (w 0x248e3e087c9101a 0x7fc1f685bb14c1 0x1cbe397819e924b 0x24ae2e78a5512dd) (w 0x297a49dc42b12ad 0x37224b7c5c50aca 0x1cc449b4a4d8b76 0x24de29c86028e63)))) (q (q (q (w 0x12b252ac4a51255 0x31262c48a618036 0x372600284991d95 0x16dc2fd84ff0df9) (w 0x4d47498a6089ff 0x17ee2e781ed1486 0x3012530c1350b11 0x12c13f4c0585b6)) (q (w 0x3b2e72089409cf3 0x2d2863c4f90969 0xc5c62f80d70a16 0x2f4c68d43178552) (w 0x2f4e194840910ae 0x2f9262fca8918c9 0xe845ee4be58bd6 0x17946e34c658e62))) (q (q (w 0x2bee57d8730a1c3 0x1cc2563c559158d 0x44465e50e38812 0x1b1c1c586da997b) (w 0x327c6838010a1cb 0x439e30b8d9c9a0f 0x43a60f685cf05e5 0x43ae357838f0711)) (q (w 0x37642e68a250509 0x14846664dd9840a 0x28a876c9f10e2e 0x7e16381af003e) (w 0x37e2051c5ef18f5 0x25e439841af82ae 0xcee19d8efc858f 0x11e24bcce850e61)))))))) (q (q (q (q (q (q (q (w 0x3b525e9c40917a6 0x382c39846338c66 0x194c577907498f7 0x329a6fcc9cf1242) (w 0x1734430832d0aba 0x344c01384dc90c3 0x3afa653c4971c02 0x1a84653886116f2)) (q (w 0x2d2476a8585094a 0x2aa43b687f3109e 0xd2c3d887b50f6e 0x173436a86af0d5a) (w 0x2bba430c13b0666 0x2bbe24b8e012126 0x3a6419988611b6d 0x2bbc5988949137a))) (q (q (w 0xd2c36a86ad0d5e 0x1ab46fc86471693 0xe5c5988d510daa 0x329e63d8a510dba) (w 0x2184689cde1118d 0x1ab46fc8ca71d66 0x29445988d510daa 0x413c45a486198f6)) (q (w 0x21846dbc907194f 0xe5c5988d511bf2 0x294436a86ad0dba 0x26846a9891090c3) (w 0x1ab43578aef10c2 0x29441a58b310daa 0x2e4c741486198f6 0x21865f988609727)))) (q (q (q (w 0x112445f8a191339 0x228461a899b1b52 0x2fac6258d7d1702 0xd2c1cb86c71e7e) (w 0x2fcc4c84d5391ce 0x98465088be9b53 0x31ec6a98943132e 0x32865988861121e)) (q (w 0x3b6471686f11f5d 0x1a745da8667088a 0x1b044738c270d2e 0x1db47b28da8984f) (w 0x228407f8a3f0f56 0x380619988e707f6 0xcb442f8b93117d 0x2e4e487833308ea))) (q (q (w 0x3d4705c0ab038d 0x28fc0b688511142 0x4cc554876d16c2 0x22fc3d887b503da) (w 0x2e4c20f84451da6 0x98461386871c02 0x239c4ca8b31132e 0x243c6a989430666)) (q (w 0x2cc44cb48e7933a 0x243c65088e70c8e 0x294463d88611c1a 0x26447ff88a091cf) (w 0x11e436283d7081e 0x1b661d683290db2 0x34225b0cedd0ec5 0x1b645b04b9398d2))))) (q (q (q (q (w 0x354c4a188e71336 0x387236ccc7b10c2 0x218652888711662 0x1b5435686af15dd) (w 0x31ec1a5888311cf 0x383436c887d14a2 0x1b6670686d910c2 0x1ab43578aef1105)) (q (w 0x29441a586d510c2 0x239c4d7486190fa 0x2bbe489834b0c8e 0x2bbe5778b311361) (w 0x31ec36c8a511502 0x5a40f488be984f 0x15e442f885101ea 0xdcc3da876d1b22))) (q (q (w 0x2cc4357899704c2 0x243c199813b0daa 0x2184613899314a2 0x36a463d8e0d0db2) (w 0x8ec80446d9984e 0x1b6455689429943 0x1aac6ff46d9984e 0x22841078850984f)) (q (w 0x2aa43b68a3f02e2 0x9841b987b10f6a 0x34260ef83330276 0x265c6848a851285) (w 0x243c5478b811322 0x2e0670686d914a2 0x37824cac6471329 0x4cc0684a07940e)))) (q (q (q (w 0x22fc42880ff147e 0x77c109821b1142 0x3dd451f48518666 0x4cc684c33301fe) (w 0x36a68068da89aa7 0x2cc44cb82610fcd 0x217c6d48765140a 0x77c6a988a1041e)) (q (w 0x21444c988bf0666 0x243c5c083971286 0x1f9e70686d914a2 0x1f9c4cd8a5116c1) (w 0x2146323894a8fcf 0x1b5423586ab0e19 0x2eaa4c9c6dd10bf 0xd2c4734b61887a))) (q (q (w 0x413c42848e78fce 0x1b741cb8b311692 0xe5c5988b491a62 0x1b741cb8db70dba) (w 0x225432388a89703 0x355c4884d31914e 0x84c5778b811aa7 0x35446fc83f31a62)) (q (w 0x36a65f98b310c32 0x247c4e186471399 0x1e945028d129b6f 0x344e19986471dda) (w 0x1ec44538aa9147d 0x98457783730426 0x268474c89bd1692 0x35446fc83331a26)))))) (q (q (q (q (q (w 0xe5c5f98b310c32 0x2522453cda90dba 0xe5c59888a710a2 0x84c57748518dba) (w 0x35446fc8d311702 0x2fcc4888b310c32 0x10f445a48a790a2 0x244445380ff1756)) (q (w 0x36dc6d48851120e 0x2fcc1cb86191bf2 0x239c36e8b311aa2 0x29443f386d91326) (w 0x2c321cbce0d10c2 0x1b662e68d890d42 0x2a521cbc39718f5 0x1f9e37885ed1592))) (q (q (w 0x2d9206ec02101b9 0x29fa428c6cb0bda 0x12e426c4861823a 0x6e60dc83d4914f) (w 0x3b7a1eac38b0e61 0x17a434948e7866e 0x1cde7ad87369327 0x22624a80891b95)) (q (w 0x9e2bf80271b95 0x1cc224ac48709b1 0x1241bf4ac9981a 0x2ccc24a4aef8096) (w 0x12d224ac15d02b6 0x1b4c0ad8bc92176 0x2e061968cda9693 0x3c82606c40b038d)))) (q (q (q (w 0x1cc266dc151021a 0x33e4398448f891e 0xb9c2048c5e99f3 0xb141aa42e78716) (w 0x10262e484e88717 0x122262fc43f1519 0x344e2bc8641196e 0x362a698cf9d1119)) (q (w 0x1ff26c5cddd03ce 0x16dc4df4da99d5e 0x1d143de8440937f 0x1ef60808ef48883) (w 0x35a26dbd0af0bfd 0x2dc4dc4d698d46 0x2cbe59785889373 0x22e26eece930e7d))) (q (q (w 0x45c0154df98b9e 0x38061f5879c8057 0x24826b4cd69069d 0x36647324e839aa2) (w 0x39940834d998b76 0x362400d816d0d42 0x280c74988110ede 0x362610285ff100e)) (q (w 0x1e2a5f6c44717d9 0x32e42308309060a 0x1f72742c5cf03e6 0x3e40b389751cd6) (w 0x17545318a9e82cf 0x29c62248a7094c7 0x43a2143c2870e61 0xf9c6214a9f826a))))) (q (q (q (q (w 0x3b4e0f58ff69d33 0x2262568cad1168d 0x17544f64ed99cca 0x1a04260863c9dbf) (w 0x3bf617688269deb 0x27c2790ce371169 0x3cfe6d68a7794ee 0x3d6e4d58e371181)) (q (w 0xe5a24ac49514d1 0xb643394a69899e 0xf2e1a083ca9eeb 0x12227fbc3c11519) (w 0x1d60bd8de900ea 0x2a68fc5c51a3d 0xf9c0d04de9a1be 0x282c3e48ca8a0eb))) (q (q (w 0xfae1f587670eda 0x2bfa654c42121b1 0xa1257fc5b10dc6 0x42be0a390938852) (w 0x3c41b8833b06e9 0x1a2c6f8433b86da 0xa0e19982828d17 0xa7c1828a670cc1)) (q (w 0x14843ca8af5103a 0x29cc38b859f0a06 0x213c58c89d50dfe 0x3c437082831086) (w 0xa0e1f3833306da 0x175421e81e71619 0x20762b685788cc3 0xa0a586d04f10d5)))) (q (q (q (w 0x1b8443942838856 0x47608e87309be3 0x1c3a141c6f90505 0x1bb42b68dc306b2) (w 0x298e0f98a6286b3 0x34fa6e1cdfb1a71 0x395c8334d3f8276 0x40fa2a2c54f0a8a)) (q (w 0x3ba4604400b8016 0x121c3f188230ff2 0x3cf448f4487894a 0x1f8e2928f4e8a9f) (w 0x32240928cb71ce9 0x153e2a789089913 0x37ee4ae83ed1145 0x3aaa72bcb850ec9))) (q (q (w 0x12945ff4eab8266 0x3ba6091873097ff 0x36e2005c0110015 0x2c8a6dcc5c50b66) (w 0x17fa79ec6e10856 0xf948614cd199a2 0x2e445aa8bce9e9f 0x19ec5d04b5580d2)) (q (w 0x2d560808b548cf7 0x175421e8c9b1de5 0x296c75f4bcf8266 0x39fc44e503f9bc2) (w 0xe5c4ad4e7f8dc2 0x5c407c8974a0cf 0x43662148c72a187 0x1ea637f87a90341))))))) (q (q (q (q (q (q (w 0x642874c97502e1 0x263c2b380e3039a 0x1dd45b98239044a 0x3c43cb879b212e) (w 0x9747648a0306da 0xccc09d8a0506e6 0x3fc7d08a3e81c7 0xfc47ac86fe8323)) (q (w 0x28fc72180e2839b 0xe9c39840e38666 0x1b6c3578a4a844b 0x2c640d6834e84bb) (w 0x6b61f68333164a 0x8725b9cc4b10e9 0x398c6bb8c2b0122 0x15e43868a81037a))) (q (q (w 0x2fcc36a86ab0d5e 0x29d653a8ba51662 0x2c3a59dc6e11675 0x372a17ac2f50552) (w 0x156434e891b0522 0xa4417a86908523 0x14b4537807f108e 0x2fcc49386af1aee)) (q (w 0x2cc436e8a750daa 0x4062148c3971aa2 0x213c53989b9127e 0x4ec398889d0f6e) (w 0x1b744c88943074e 0x17d436a8bf31896 0x21f46a8899d0b86 0xe5c148895b174a)))) (q (q (q (w 0x1abc5bc8baa8523 0xf9c5f986d51322 0x256c21583a70e62 0x26741cd8943075a) (w 0x15247d742f59aa2 0x26e484d86091c62 0x1b7414885f505ea 0xbd45d2887c85eb)) (q (w 0xbd41488a4e85eb 0xe9c088897c8523 0xe9e2158c7285eb 0x211e199842b164d) (w 0x30fc05b835b0ec5 0x245c5db87f3109a 0x1cc244ec90f1662 0xe8c3984407880e))) (q (q (w 0x241c6538eb08747 0x249e6a88921155a 0x34e24becb670aed 0x7846844a759e92) (w 0x2a0c7b28870961f 0x45c53f4c7381ea 0x83c19680ac994f 0x34262e788b4815b)) (q (w 0x5ba630cc610e61 0x11ca69cc0690202 0x1d0a239c47719ba 0x370a3a1cc9114b6) (w 0x2cdc152436f86de 0x2cde0f28b2494b7 0x3ba2651cca30e61 0x242437c854f07ce))))) (q (q (q (q (w 0x33762a986088a9f 0x33ca6bbcf211241 0x249c48487c50ed2 0x172c5b14cf39222) (w 0x1dbc1f58a8d1022 0x4ec2108c731b72 0x107c1708845120e 0x16ec679845b08c2)) (q (w 0x369c43888951f7a 0x3d42a78a830246 0x249c48489191216 0x22d2091c7311222) (w 0x2424102890b18b6 0x2dfc4834845924e 0x24443988b63108a 0x241c3638928908b))) (q (q (w 0x24a649381290276 0x1dbc5018e931891 0x24644228811100e 0x13ec09189291b76) (w 0x81459889170e62 0x342448889271212 0x21165f98911123e 0x21c42bc86af1005)) (q (w 0x2fcc0918731108a 0x407a091c91f09f6 0x158c2be8803893a 0x3e02624ce97108b) (w 0x8fc5548915093a 0x4045c88fb10ece 0x13a43ee8eff12ea 0xf9c27d89191216)))) (q (q (q (w 0x31cc42289e898e7 0x249c48482051892 0x245c53f890f1d0e 0x16c44b748459662) (w 0x27a64ba8b9092df 0x312627487dd1dfe 0x43a249bc5cb126d 0x203449b87dd1892)) (q (w 0x211442188410ede 0x13ec48c890b1d0e 0x29fc48784a912de 0x245c4938909040a) (w 0x59c0b848459662 0x4bc639416782da 0x282c403893702ce 0x1fd43f68a030ede))) (q (q (w 0x243c254896f108a 0x13ec48c890b14fe 0x24241028b31122e 0xb8471d4167924e) (w 0x36b423086a7066a 0x1f241a78ff30b62 0x1db455487411406 0x8141f387670eca)) (q (w 0x21147f4816c908b 0x242c102816701ea 0x13ec59889171232 0x3fda0b3c9271212) (w 0xb842e285cb057e 0x118468c8acd0366 0x1f0c404877d08b6 0xf9c2dd8741172e)))))) (q (q (q (q (q (w 0x15fc401890e857f 0x225408b82e194fe 0x13ec48c890b057e 0x249c4848b31122e) (w 0xb820b3c16710e2 0x59c598891701ea 0x247c09190511222 0x48e5f989271212)) (q (w 0x1df43028501036d 0xafc3a08b971012 0x45c44a85bb03fe 0x24644858a830a9e) (w 0x3d44938909123e 0x3cdc2f68d7682cf 0x262c2d581571c1e 0x24443628a830ad6))) (q (q (w 0x249c484891f02ce 0x175453b41238246 0x242445a8def0862 0x21c474189270a9e) (w 0x1d02091c91f0246 0x59e3b388450b6e 0xafe27985ed0995 0x1cc2170c1231535)) (q (w 0xe9412e43418682 0x16c4595425d8e62 0x12bc6c444cb8dc6 0x14062e781f3165e) (w 0x316c48383912069 0x21c449485010b76 0x245c485873104ba 0x249c48481f31662)))) (q (q (q (w 0x140471b8e828a03 0x24444938909116a 0x48e48f812305c2 0xb8632e853f1635) (w 0x2c8c0ff86a3164d 0x46c86f450187ca 0xe861d087308a7f 0x153e0fb80ff1fe5)) (q (w 0x1cc22e5c1571975 0xea439842438486 0xd8e1b187308753 0x1cc21b3c3670e61) (w 0xe44398436586ca 0xfe61fc87308723 0x1cc2202c4050e61 0xdac398436986d2))) (q (q (w 0x49e1a5812686d7 0x1cc208fc11f0e61 0x444398410b8216 0x46608c87308223) (w 0x1cc21aec35d0e61 0xd7c3984125824a 0xe7e1cf873086bf 0x1cc2124c2490e61)) (q (w 0xe3c398438d871a 0xcf619e8730871f 0x1cc220ec34b0839 0xffc398433f867e) (w 0x92e125873087ff 0xef232eca3d0e61 0xd2c1dc43bd8696 0xece1a583b28773))))) (q (q (q (q (w 0x94a1dac34b0769 0xd2c12c42538696 0x105620a873084b3 0x1cc2401ca4b0e61) (w 0x2d3c39848459572 0x24a65bf8730921f 0x1cc24b7cc110e61 0x2fec398498b93de)) (q (w 0x28f65dd873093df 0x1cc2525cb570e61 0x300439844018802 0x2a0e1a58c3494ef) (w 0x1cc255ccc810e61 0x32743984acd98f2 0x19063208730969f 0x1cc251dca3b0e61))) (q (q (w 0x353c3984a5394a6 0x2dfe5ee873096af 0x1cc25ddccc70e61 0x2a643984bdd9b9a) (w 0x26264c487309533 0x35d25eccbd90e61 0x34b43984bfb8696 0x2c1658287309803)) (q (w 0x1cc2608ce550e61 0x365439844138826 0xf261e48730986b 0x1cc2624cd8d0e61) (w 0x2a4c3984aa19542 0x232646487309527 0x1cc220cc34b0831 0x1fec3984c5b9eba)))) (q (q (q (w 0x29ee53d87308ff7 0x1cc208ac1150e61 0x30843984c739fa2 0x31e61a58e4e9843) (w 0x1cc224dc49b0e61 0xd2c14549ff93fe 0xd261a583488517 0x3b020dfc34b037d)) (q (w 0xd843984c818696 0x32761a58d7886c3 0x1cc25bacb750e61 0x31fc39842b18562) (w 0x303e607873098ff 0x40ca346c34b0d19 0x3ca43984cc78696 0x342669e873099e7))) (q (q (w 0x1cc2548ca910e61 0x93c3984d2d9db6 0xe261c48730849f 0x24c269ecd450e61) (w 0x367439849318696 0x18de31b87309a8b 0x1cc26a7c34b1cc5 0x421c3984c15982a)) (q (w 0x35de75b87309aeb 0x1cc2567cacf0e61 0xd2c12b4d799f3a 0xd2e73a873084af) (w 0x1cc26c4ceeb0e61 0x2f4c3984d319a62 0x3636875873097a7 0x1cc21e5c3cb0e61))))))))) (q (q (q (q (q (q (q (q (w 0x344c3984cbd997a 0xb9e17387309a27 0x1cc2430c8610e61 0x439c3984d95a1ca) (w 0xd661ac87309b3b 0x1cc2644cc890e61 0x51c86c42f585ea 0x369e10c8a808e63)) (q (w 0x26426e1c23706a9 0x19241cb4dcd8c92 0x268c1d689111c77 0x38ec4d14e4f9662) (w 0x39564888e3b9662 0x1b52731c1011e05 0x77c4234e75a032 0x3ac66a8888a9d0f))) (q (q (w 0x3ade379833f0d7d 0xffe19f83ff06d1 0x25a2760c56b1bed 0xf747004edb9f06) (w 0x16ec5068ada9c03 0x3bae6f18fec941b 0x37725ccc11b1731 0x1f043e28a030ed2)) (q (w 0x255c82b8f049bbb 0x7fc3ca87dd1bba 0x16ce2dc85b30b9a 0x18439a8c8b11a5) (w 0x31b42128f050f2e 0x3da44ab90571596 0x17340ff85b31246 0x31d475784e68b67)))) (q (q (q (w 0x1dbc7b48a331022 0x139e56590570eca 0x272a2dcc0f711a5 0x255c20f86471cf6) (w 0x375c52489c107ae 0x20444ef8d1913ba 0x377439f876f09ce 0x139e2dc898513a2)) (q (w 0x3d3a636c6a11cc9 0x282c6b44c8b8852 0x12642704d699552 0x9e24c802689c3) (w 0x277c4658ed31115 0x4c1e68b489bbb 0x3c0e5f989869693 0x2d242b58cbf004e))) (q (q (w 0x2d266e28cc6804f 0x164c00980e70029 0x371466381270b32 0x39e1e6856b0d56) (w 0x57c85d90c70b2d 0x16ba232c4651a0e 0x166484e84f90bc6 0x1194355815f090a)) (q (w 0x1664605801082bf 0x163c52744f9897a 0x37142bb815f09f2 0xf34013856b08ca) (w 0x178c0738b6482bf 0x19040728599002a 0x560af83cd001a 0x15dc242815709f1))))) (q (q (q (q (w 0x594763810d1166 0x30aa072c3cd0ad6 0xf3425e84f90092 0x43c6f186c5130e) (w 0x43c23280e5002a 0x9c2b580e5002a 0x562b58579079a 0x232c4ee843d0e85)) (q (w 0x3961948db4804f 0x39e2de859f0bc1 0x31920afcc790da9 0x17b43914465842a) (w 0x164225ec6cb0de2 0x387c6d844d789ae 0x13e600a87111c12 0x2c222c7c1e71cd1))) (q (q (w 0x166619983730392 0xa1619983e50509 0x35444d681131181 0x17866a889ac8b3f) (w 0x11c22fbc2610bed 0x2e946a947438632 0x38344d448c19352 0x27943b08ba69613)) (q (w 0x2b9c6188af896cb 0xf9c2f0842b0dc2 0xea4199815f1356 0x37d44a282610dba) (w 0x25744888b311346 0x2e944d488c11612 0x2e944d4415f9352 0x2c266a889a89183)))) (q (q (q (w 0x1b544d68c791eb5 0x268c32389a11612 0x57c4cf89a91662 0x26a44bc88c11222) (w 0x25744608e5482bf 0x1cda0afc9a902be 0x26a2460c3951ff6 0x3b824d6c9111c76)) (q (w 0x363c41e4b09872a 0x1d0241ecdd320d2 0x2a5d2c3f30b76 0x188c26e85090a4a) (w 0x363c2b686b9092e 0x36cc41e8dd320d2 0x14260e4816889bb 0x1ae42b78e4b024d))) (q (q (w 0x137424b85770afe 0x1fc4bd8010907b 0x15b45fd8489185e 0x15dc7838fdd0d72) (w 0x20f641e849720d2 0x229e0088547114d 0x342483484890aed 0x41b24bdc497107a)) (q (w 0x28ea2a8c8a70aa2 0x25ea24dc49b0d72 0x20f424d84970aa2 0x2dc469f89448937) (w 0x125c7da849a8aa3 0x15bc2b6800a8937 0x20f602b90a08017 0x3b3476a8d5d0089)))))) (q (q (q (q (q (w 0x28cc50185cd0276 0x229e3568ce2808b 0x232a4bdc13708c1 0x1848314ba7a09e) (w 0x17642fd4bfba0a6 0x280c2e68a6c8bf7 0x1bac79c4a6d9466 0x30ae36686d49817)) (q (w 0x16fe2ed85df0b7d 0x1e6a103c541040d 0x10da2edc73b2106 0x2fcc48e44378baa) (w 0x293c44e8e82985f 0x30bc48889271212 0xa1244ec8b5123a 0x241a632c429028e))) (q (q (w 0x83444a8c651bea 0x77c44e887104ba 0x30bc48889271212 0x97630688b5123a) (w 0x227661f843119bd 0x241a45acd511239 0x2cc448b89b512ce 0x249c4848c2f1222)) (q (w 0x37d44384cdf923a 0x974489891d19be 0x176a671c8b51242 0x41dc5198103047a) (w 0x5244c187c1108e 0xccc48a89570282 0x25e463c83e5050a 0x338c483906f0daa)))) (q (q (q (w 0x24845ce8cdf10e2 0x242c48c81ff116a 0x30bc48889271212 0x244c0918b31122e) (w 0xeca2edc91d04ba 0x1b5436e86af08fa 0x176c44a88b59542 0x249c12e89130246)) (q (w 0x1b5448e4123923a 0x48e48e81230d8e 0x976386835d0af1 0x1b541d986ab0d5e) (w 0x176e48e89270dba 0x1e5a5cec35b1239 0x8f45198f0d2106 0xa1459387c10042))) (q (q (w 0xf940ff895720ee 0x5dc2bc40218666 0x260c01089131f2e 0x176c44a89790666) (w 0x24848378907116a 0x354436e86af0d8e 0x24645ce89150daa 0x244449389091216)) (q (w 0x24745988917185e 0x372010c1230b86 0x28b40d0834d035a 0x1edc3a48a0b0e8e) (w 0x213c424884b04ca 0x41bc37089f115f2 0x30bc48889191242 0x2cc448b81230b86))))) (q (q (q (q (w 0x2474493890907ce 0x241c1998021123e 0x5946fa89791aa2 0x385c49040dd923a) (w 0x48c2e189271212 0x30bc4888907123a 0x8448f80dd10e2 0x24744b3891d1aa2)) (q (w 0x206c29087528043 0x4dc32b40dd999a 0x14641f38a5a8247 0x271424b8256826f) (w 0x249c63d89cf0c8e 0x133c4ef8b310522 0x15bc53a848884af 0x29fc5378d4f0d5e))) (q (q (w 0x2a9c34788931c62 0x36ac5298f9f1866 0x29a437588fb1492 0x95e00a825702ca) (w 0x8647a583af1585 0xebe26785f51d62 0x95c1d79025111d 0x40941cb888a84af)) (q (w 0x1ac5e843af899e 0x86c38c8865109e 0x4ec43685dd087a 0x26a444988cb1fca) (w 0x541d782570bea 0x30a424886ed0dbe 0x1be4355878921c6 0x2a6435a857901ea)))) (q (q (q (w 0x14c400844898042 0xca42428a4f1806 0x1974248848916ea 0x190454c8c290dda) (w 0x300a244c45521c6 0x3d7c29884978652 0x176e6888c9c8a33 0x11ac61982fb1901)) (q (w 0x15e4093870d0026 0x17cc00584e10dda 0x2bb40728329092e 0x293c2ac8e951502) (w 0x95c38985190bb6 0x122400a83af02ca 0x26b4145902c81cb 0xebc0b284cf072e))) (q (q (w 0x3940108489002a 0x37fc5fc812681cb 0x1ad42b785451ebe 0x36cc6888e210bb6) (w 0x59424480e520d2 0xf5c7f840e5875e 0x95e1b6855103be 0x313c43685e71512)) (q (w 0x95c386428b81ea 0xa2c81886b50ad6 0x21b427580e501ea 0xa2e0ef8ff084af) (w 0x1b7414580ff1155 0x1c342a883d708d6 0x95c2bc86b50ad6 0x95e1b6886d0426))))))) (q (q (q (q (q (q (w 0xa2e4cc8da31351 0x222c36e885f10d9 0x8212bcf3104ae 0x24fc76e42fb8756) (w 0x294427b88928757 0x39412b832911fa 0x95e07283ab0ec6 0x40c21d5c5e31125)) (q (w 0x1c4407286691512 0x95c54c86b521c6 0xebe09d89f681cb 0x224a235c4cf1ce9) (w 0x277a244cd4d18a2 0x13dc2448497974e 0x26a2235c46b099e 0x11ae267846b1cea))) (q (q (w 0x32dc2bf889f1b19 0x12266c4811d1006 0x28b2270c1e518c9 0x23c3b145198866) (w 0x10f45044545811a 0x822edc1ed0266 0x1fec01045f396e6 0x1e2c6b290d08caf)) (q (w 0x18ec7b9863e8cbb 0x7f60fe8b1a8d1f 0xd6e140835b1aad 0x84148893f08d5) (w 0x259c4a2435b86b6 0x1b1c1d9435b86b6 0xa043a9c6d50dba 0x1e260af84550ec7)))) (q (q (q (w 0x57c43f849b050d 0x37343c4835b133e 0x406a3c4cb311346 0x5b4823806918d2) (w 0x1e2e3b6880d02e6 0x1fee01082250db9 0xd4113485f8f12 0x292416582590062)) (q (w 0x2cc41eb8a890e1a 0x167c4cf422790be 0x89e42f822706b6 0x2f6414a826b0ff1) (w 0xac463f86b11e8e 0x23ac112884505ea 0x1c341eb859e8563 0xac41ad899f0d56))) (q (q (w 0x1b543c48021044e 0x257472786dc844f 0x1f2c6e04227844e 0xbd664c87188563) (w 0x821adc98902bd 0x101c1b5429d853a 0x190c18080c48b3f 0x8202dc05b098a)) (q (w 0xc6423c40c58496 0xc061a083668497 0x2a542cb410b8216 0x261c0ab88fb1332) (w 0x54c0ab8986898b 0x1ac610a8ee68c87 0x2e23c4c3131ead 0x1af440148458f0e))))) (q (q (q (q (w 0x16ec330485f93fe 0x1b844a888cb1156 0x58c07785788cc3 0x5f46cb835b0b02) (w 0x1582077c2190742 0x2ed434e8e2d0936 0x11142328687168e 0x217c871840515f6)) (q (w 0x5944598d1b01de 0xd2a0b1c85f07f2 0xd2e2bf85791ad6 0x277a1fcc4dd135d) (w 0x35e420389b70cc2 0x58c077885f21c6 0x16ec6c540ef92f2 0x4a44fe88ca82c7))) (q (q (w 0xe841ad8a851316 0x16ec81a88aa88cb 0x277c610907c90e3 0x217c8718d790dc2) (w 0x163c465489581de 0x280c40684650ca6 0x225438088391082 0x3bc6c483d71156)) (q (w 0x101c8718d7910e2 0xd6c25483a110be 0x11966ca80ee86b7 0x10141e4834b1331) (w 0xd2e23283a110be 0x2fb4232835b1395 0xe8442f883315f6 0x26dc1a580ef067a)))) (q (q (q (w 0x20cc564434b88ca 0x3be1a580ef0432 0x3ba03dc07b0041 0x16640d940ef823a) (w 0x14ac063434b8efa 0xaa419080cf01b2 0x682040c081042a 0x250a067caa916f2)) (q (w 0x1c12190c94909ba 0x277a1adc3f30b76 0x379c4a843a19c1a 0x55c70686cb126a) (w 0xf260b288b30c42 0x28342238e5b13b9 0x21944db854106fe 0x169c45584c512a2))) (q (q (w 0x24d470785c30be2 0xe8470680ef0b56 0x8640a686b10792 0x18840ab818103be) (w 0xe8677181651166 0x3bc15482590f11 0xe8436989508793 0x24c401043a19c1a)) (q (w 0x272c07789c10c8e 0x28141a544479c1a 0x111a1a5c7a50f56 0x28344ef88511bee) (w 0x53445581df01de 0x26dc4cc8541035e 0x383443281810432 0x14b42e181570d62)))))) (q (q (q (q (q (w 0x1434517444780b2 0x15dc27b85f10022 0x864296844713ba 0x4670681570302) (w 0x111e2bb8d7b0945 0x38cc4ef8a0d13ba 0x445e587070d96 0x22ac0ef80ef0b86)) (q (w 0x26dc4cc8541029a 0x383443281810432 0x82008c1570d62 0x143422342998532) (w 0x2bf44ee85770e12 0x2e544ef843d0baa 0x232c4db80111462 0xe8470680ef1156))) (q (q (w 0x55c0c08219029a 0x111e56980208023 0x277426e83c91f65 0x26dc465843d15fa) (w 0x53445581810432 0x277c2c985c301de 0x3b8c54a8bcb0d96 0x55e7068157001e)) (q (w 0x27040ab86470041 0x6bc00884dd1396 0x1a72008c3a11c1a 0x19fc6d28d810a4a) (w 0x1acc6f641579e36 0x391a1d0c5ef15ae 0x129472443c9828e 0x131606787b088cb)))) (q (q (q (w 0x1e72295c3951111 0x116c23084250612 0x11d2296cacb1dde 0x3fd4386458f888a) (w 0x16663358e028b27 0x3e3c7a98bed0e6d 0x2e2a2d3d0a31f66 0x3ff45154621840a)) (q (w 0x1ac659889a28ca7 0x55400b889f2181 0x7ac445401782a2 0x7dc44541eb9196) (w 0x312c01047079156 0x1cde87090108e13 0x192447a8b31130d 0x1e2624280210fc2))) (q (q (w 0x184434e83030739 0x29cc38b85c30cea 0x28143db87c1109e 0x1fdc370842b06ea) (w 0x201446f82611aa2 0x156447d8b31072e 0x1fe409d8789099e 0x1ffa1cec4850042)) (q (w 0x1a5238bc35701ca 0x191481046918d22 0x121424e87df130e 0x236a34ac4910fc2) (w 0x1fa4242839d0cde 0x261a337cf030e2e 0x12143378f87075a 0x23ea337c4851166))))) (q (q (q (q (w 0x3c0c1ce88db12ce 0x1c5e242866f055e 0x133c38b8291130d 0x97238bc6950946) (w 0xa4435586af0ea6 0x23fc47d86d50dba 0x1a5425184cf0e2e 0x121433782af02ca)) (q (w 0xe743d4822484bb 0x1ffc11886e101ea 0x1b1c3f4865b0af2 0x1b5470a82330d5e) (w 0x3c0c65a848b0dba 0x121433788df055e 0x97624288fb04ba 0x9744818d51130d))) (q (q (w 0x2fcc47d425d890a 0x261a148c7f9090a 0x121443782af1c1a 0x1ffc4da88de873b) (w 0x240c6a888fa8947 0x8462584a28cdf 0x20143228647072e 0x1f7c12e88231662)) (q (w 0x1214337839d0522 0xeb47c34291930e 0x1b842158b38873b 0x312c46d44a3840a) (w 0xe7446f82310946 0x22cc40286490042 0x1f8432d88fb1662 0x208c24290690466)))) (q (q (q (w 0xa4470a87e904ba 0x1214337848b196a 0x8ce36b80208463 0x66a12ecf951a01) (w 0x3bc6c6419b856a 0xad60908de88523 0x36121cec55f1701 0x1b2c15f448589d6)) (q (w 0x2b62ab80ac857f 0x352a251c44b0e85 0xcf46bb466f8896 0x15ce2b988e08d2b) (w 0x278a36bc22d1a25 0x193440d47179fc6 0x20600280808e87 0x2bd2074c0eb01d1))) (q (q (w 0x193466640eb8c9e 0x1d4e2158dd88c9f 0x35a218bc2fd062d 0x3bc244478987ce) (w 0x1a3e364868e8913 0x4222003c007005d 0x82403a402f8dc2 0x1ea67068b0880eb)) (q (w 0x821a4c6bd0691 0x1f7e36e83b18762 0x8218ec31d0041 0x914010431f863e) (w 0x90e1218020848b 0x82189c3130041 0xca40104327864e 0xe6e1cd80208653)))))))) (q (q (q (q (q (q (q (w 0x821d6c3ad0041 0xe7c01043938726 0xcae1958020873f 0x8218ac3150041) (w 0x234010428d851a 0x2460488020811b 0x82049c0930041 0x20c0104087810e)) (q (w 0x1de03b80208107 0x8203fc07f0041 0xe6401042498492 0xe361c680208733) (w 0x82134c2690041 0x9b4010426b84d6 0x9ce139802084db 0x82138c2710041))) (q (q (w 0x9340104247848e 0x22e0458020849b 0x82144c2890041 0x9bc010428f851e) (w 0x896112802084df 0x8214ac2950041 0xa6c01042938526 0x8614b80208537)) (q (w 0x9f213dc28104f5 0xa0412a427d8502 0x94e140825284ab 0x25a14bc2810775) (w 0xa041de40978502 0xee614083b88777 0xed21d9c2810765 0x81427342818502)))) (q (q (q (w 0x59e1f38166876b 0x31ba1dec64d21d9 0x31431344e78b62 0x189c16a82528c9b) (w 0x9c431f46238c46 0x258426e895a8c4f 0x90417d82948c7f 0x2302116c22d045e)) (q (w 0x30dc1c0422f8892 0xbec62c42418d9a 0xfcc2dd81fc8fc3 0xabc194822c83fb) (w 0xbdc13d422d82ca 0xabe368862684f7 0x3f7a17bc7df130d 0x122c11883a90c46))) (q (q (w 0xbdc4c38b31100a 0x122e1f68a3485ef 0xbde4c382f70db9 0x15da311c3e7171d) (w 0x8c64c382311c32 0x1eb2313c39308ed 0xe5a3d6c2011162 0x741a847e98c8a)) (q (w 0x8c200ec10102de 0xa3e014828f219e 0x111a3fbc6671b41 0x24c14c44478726) (w 0x9147a947f98732 0x1ffe1c982991c7e 0x201636983991d9d 0x384240dc39f08e1))))) (q (q (q (q (w 0x38344b148238baa 0xada419cb31110a 0x266242fc31f062a 0x13cc27588fb1f0a) (w 0x21be138829a89d7 0x2982438c09309bd 0x22264cc89a90952 0x22564ee83e71bb9)) (q (w 0x3baa1d5c5e70755 0x227e2b58579197e 0x213c3db8de112a2 0x15f2458cf271156) (w 0x127e2b5849f0242 0x15f6138839317e1 0x22ce332849d0c55 0x22d62e18fad13f1))) (q (q (w 0x11e06c804701a9 0x144c169802d04a5 0x3ba42cf402d8c52 0x154c332802c8a27) (w 0x167e0438e9a805b 0x3b440c081550461 0x107c35d81868c53 0x3934094837f070a)) (q (w 0x28cc50186d104e2 0x18a403d8230830f 0x237e122829291b7 0x42470c0871745) (w 0x5741bf48eb80f6 0x2340c048f584de 0x23f6086823091f7 0x1a8c0e481cb0e31)))) (q (q (q (w 0x189a38cc34f0366 0x1f9c6b346278892 0x54411847e79bc6 0xe5458e415582aa) (w 0x65e0cb834691ff 0x1b6a1a3c4291069 0x20d636083b18762 0x34a481c2491b11)) (q (w 0x9345c149078aae 0x2b0400849098c2e 0x242e2b58395000a 0x16ae2b58a470b55) (w 0x17c4298c5311fd5 0x16ae33188570b56 0x142b582fb11d5 0xadc1a187fe8be3))) (q (q (w 0xa6418e831304b2 0x217a18ec2710536 0xe64402829b0686 0x201625089ee8fff) (w 0xa6a314cd730c51 0x9241b548eb8606 0x8d401041198232 0x34c16982589223)) (q (w 0xcac02980590042 0x166002855d1a5e 0x2f2a489c56b1b25 0x316a48ac049009a) (w 0x413c461438f871e 0x37d44a388351376 0xa747bb8298906b 0xe14278829a922f)))))) (q (q (q (q (q (w 0x9a415b44f186fe 0x2604559834306fe 0x246618f829c8687 0x2cc44d8864707f1) (w 0x26c441a8ebb106a 0x25c0bf43f99662 0x8c466d8151042a 0x3145824097872a)) (q (w 0xfe61fc89b6906b 0x3c52040c0a70101 0xf7c62b40a7868a 0x29e0a880a6923b) (w 0x1d0a37ac6cd0de9 0x444118491f8a06 0x13c627882989243 0xa52493c26f00fe))) (q (q (w 0x30ea498c381059a 0xd5249ac42f0cf2 0xd641e743559f42 0x198c73986171b06) (w 0x14941db43598d9e 0xca417d8ad48a4b 0x1c5c02a827c927f 0xca468d83230dea)) (q (w 0x1bd622484710946 0x101457d82690d29 0x260e1c986f48d2b 0x26b6224839311e9) (w 0x278e03f826f088d 0x12c15b82430539 0x173c1e449fd84d6 0x1c9433f827c8793)))) (q (q (q (w 0x56478a86b70cde 0x9f636584490a56 0x14ae3428a010d39 0x90634382690481) (w 0x1a6a251ca830945 0x142e33682dd0a16 0x1036206901108e1 0x33e413589150525)) (q (w 0x49435b833f0462 0xf2c464836b06c6 0x19be19490e3073e 0x1e9a464c5270b35) (w 0x9b47b049ff8252 0x23ce47986929403 0x2836333831f0d3d 0x1b2c2f48f1712fd))) (q (q (w 0x1d7c59682f092ff 0x86423c4a2b8cfe 0xbec7404a3185f6 0x29461098e9e946b) (w 0x107439b8be5078d 0x28c451a8f7f078a 0xbec10c822d18b2 0x4332116c32901de)) (q (w 0x1b476b47378426 0x265c44288c710c6 0x29a6135809494b7 0x38a4fec9fd0529) (w 0x15241e340e38a32 0xca43af8bb514eb 0x15da541c67f0886 0x346c2a9869b0a1a))))) (q (q (q (q (w 0x1ad437983c71812 0x110c3898f2d0d16 0x3c1184a858cfe 0x19b434f40098012) (w 0x17a42b980091326 0x11246f983c70aa6 0x1274016400f9826 0x3dfc1e3402d8d66)) (q (w 0xe542cf88da8ae7 0x15ca336c21919b6 0x3d4a2b9cbe711ae 0x1a5440d8acd0486) (w 0x185c5a348db8652 0x11e457d86831402 0x25be1cf832912de 0x391431e804d0535))) (q (q (w 0x22dc356868304da 0x11dc23c896f15f6 0xf1a4b7c39f0652 0x2f8c30885eb0bca) (w 0x19c412386248c23 0x2a9e04382308ce3 0xb5414e4ac180f6 0xd1456042cf859e)) (q (w 0x9bc0ae8ace85ab 0xfe44cf415d871a 0x2b366a683c687f3 0xc544fe8aa70539) (w 0x42c44b811507fe 0x2f8208ac0c5074a 0xe647724aa78a72 0x2b4e66e83c6959f)))) (q (q (q (w 0x63c37283390785 0xc443d087710e8a 0x2960528c5c831f 0x11244c1824107f5) (w 0xf1c2f688f28483 0xce67cd8e3d1f76 0xa4a1e1c2431231 0x3db23b8c37d059a)) (q (w 0x135c14e4327864e 0x15c486282470cce 0x6ec37b83c70bda 0x1a7a26bc6cb0652) (w 0x157404880d30a22 0x6ec26b80c7043e 0x157410f44d78652 0x2bec343869d1806))) (q (q (w 0x15c620380ef16fe 0x21ba37bc3f91101 0x5442268ac110be 0x28541cc88d91c7e) (w 0x23da0a8c67f04e2 0x37b43598a2b15ae 0xaba440c4430bd2 0x1a3a157c57d0d76)) (q (w 0x11241bf82af00ae 0x15f435d839304e2 0x12f41d083c680af 0x12f41e342af8cfe) (w 0xd8a1d0cf9b1a9a 0x9b414d44bd867e 0x2ed4157457d862a 0x2b32347c3290cfe))))))) (q (q (q (q (q (q (w 0x161c7bd48d9998a 0x23ce75b82b68b0f 0x47e08f8c2306d1 0xcec21984390f2d) (w 0x1bc450d83c68677 0xcfc57844338d6a 0x2466224904a91ef 0x9ee6678daf04f5)) (q (w 0x2b4a4c1c3331c85 0x17a43658cc52136 0x1c9c37883c6959b 0x2b4e2f486cb1be6) (w 0x1f6c1d086870801 0x1976211865c95ab 0x19fc2218941078d 0x264c191800e9283))) (q (q (w 0x264e0368efa801f 0x166a56bc6cb15ed 0x824a7c94f00aa 0x1540248af1818a) (w 0x2202ac4c30b36 0x93401b40098026 0x2a5455784b48027 0xde0048de30fce)) (q (w 0x185c6ce826d11e5 0x4352126c009199e 0x193c78041218242 0x217c29542a18542) (w 0x25fc34287230de6 0x2436580150ad6 0x14ae00488808987 0x130a391c08301a5)))) (q (q (q (w 0x4cc83944c38a56 0xbde08d82f69103 0x2bca479cde5175d 0x9c47244af58126) (w 0x764070819295f7 0x433c560419383b6 0x30ca57ec2710ffe 0xbec2374b0584d2)) (q (w 0x14b427442fb8416 0x14b62e3853d0bf2 0x17e65d4905d1519 0xd42176c2ed0881) (w 0x3fca153c34f054e 0x64a1a8c7cb0e92 0x306c42782e30f0e 0x64e14f86790bf2))) (q (q (w 0x2e8214fc00915f9 0xb8e2e885390cee 0x1c3c67886b30ce1 0x2458589c10cc6) (w 0x1a2483283c68883 0x19c634f86970d66 0x1b2c57b8d4d0145 0x35244654afd8012)) (q (w 0x2c2619985c70b42 0xf8c7778f050cf5 0xf6483d467b94ba 0x116c22f820707c6) (w 0x213c42687cb101a 0x209a52ec5c7157a 0xf8c1ec8b0b85ca 0x10c40898a631742))))) (q (q (q (q (w 0x164a58dc8cb0baa 0x211c26f83d70a8e 0x3d46648a9512a2 0x2a6c6f1889f1fba) (w 0x2d1e0048afd13be 0x14e440087d10cf5 0x27443fe85c10ba2 0x1b7c4f5467b930a)) (q (w 0x198c4658113105a 0x2bf44ef86451382 0x277c271853d1636 0x81457e8b471332) (w 0x2972400c6a91116 0x191422082df19ce 0x2d1c4cc89df13a2 0x1aa4445820515fa))) (q (q (w 0x3f245df8fd68883 0x277c22a811313d6 0x127c5e688cb0012 0x9c477a88930cd2) (w 0x2c244a884411396 0x2664400867b0b3a 0x1be457e89df168e 0x1aa44458205034a)) (q (w 0x1e2c3e4444197e6 0x277a24fc1ff1276 0x22ac33dcafd1966 0x4340d782308f17) (w 0x11043c548018ad6 0x20b61f288468f17 0x26341e3861901d1 0x49c4898e0f079a)))) (q (q (q (w 0x3a62b58cc71a9e 0x15ac54d8dc50762 0x11043c58b310d8a 0xec623e888a824f) (w 0x424a1e6c56b1156 0x254419988cb0266 0x16ec1e6820507ce 0x33aa220c12713ba)) (q (w 0x27a486d478ba186 0x35943ee878b0256 0x1f143e48769101a 0x1e2e10283e71b5a) (w 0x20f41e8849d20f9 0xad45e68bcb1226 0x272c36580a30bde 0x2d1215ac2bf1332))) (q (q (w 0x1e2c20f82b51b8a 0x27444cc84411196 0x22ac2d885b7130a 0x16ec4ef83cd0ad6) (w 0x224a15ac12713ba 0x321c3f38eeb14fe 0xf46004856b154a 0x2854453858d1ba9)) (q (w 0x25441388e490c76 0x27443c5841f0852 0x19fc4cc86cb130a 0xf341e882b51196) (w 0x22ac2d885b713be 0xad609389dd0b76 0xe9c79f81011725 0x8141f3842b108e)))))) (q (q (q (q (q (w 0x110671b88ca879b 0x49e09389dd056a 0x2f3407a834712a1 0x1f9c4498bcb14fe) (w 0x277c3658c87006e 0x242b5811303e6 0x49e5f98126806f 0x1dbc17990551fdd)) (q (w 0x2a3440885390ba6 0x108c21682050cba 0xcc44c042b58f16 0x8dc3108ab70252) (w 0x254415a82b90612 0x27441f3878b0852 0x5941dd8205130a 0x224a179c00908aa))) (q (q (w 0x272a1ddcd83090a 0xbcc46544238c92 0xbcc22089de85e7 0xbce2b583b11332) (w 0xbcc6f180371195 0xad201bc3e71156 0x1c484a82371c26 0x37944ca42f39c6e)) (q (w 0x265c4ce82bf0bde 0x38dc1a3908d05e6 0x81459883e70b02 0x8ec327878885e7) (w 0x3ec429c8767046e 0x22f40388d2102e6 0x170c07a82f3117e 0xf9c6418db11536)))) (q (q (q (w 0x16c401b8009040a 0x8de09385bb0b6e 0x25540878cbf0461 0xf9c71b8347115e) (w 0x354469980f50ad6 0x15ac54d8dc5131a 0xdc10282371662 0x49c2dd85b70b62)) (q (w 0xbce85f888e846f 0x38dc43581171121 0x8dc54d8d5105e6 0x16ec2db85b1006e) (w 0x334c5314037824e 0x1ff42e085390fa2 0x2e845858a62846f 0xbce21884e30a7a))) (q (q (w 0x16744e583bb19dd 0xf8c1ec82f3046e 0x8144c289d10226 0x27742e18afd13be) (w 0xec60938999006e 0x110632583bb1381 0x40521d8c3b11195 0x2544094833316b2)) (q (w 0x227c65d89c101ea 0x277c1d8849b1536 0x277409385c315fa 0xec64e588ab006e) (w 0xdc242cafd13b9 0x8dc2ce844089c7 0x44c1f183d905e6 0xdc27189df0baa))))) (q (q (q (w 0x2664102898513a2 0x49c4e583b105f2 0x400c09342379196 0x126c80242f3846e) (w 0x49c11b82f305f3 0x8d473989c0846f 0x26640388fb11d1e 0xbce07f83e5040a)) (q (w 0xbcc54d8b491975 0xbce0d2856b02ca 0xec64e582f92005 0x2774093823705e6) (w 0x20041d84037806e 0x49c2b585791b8a 0xde5f980371116 0xf1a093c49b1271))) (q (w 0x15ca11bc54b0aaa 0x6f654d84f9037a 0xbc67085030b7d 0x274446581eb0862) (w 0x1b841f3888b130a 0x2fcc0de89b6805f 0x2f3806e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421964425521710937570674693505602948218884),(3,981893031400808581),(4,163),(5,14161658060),(7,631418941572174998429398130850),(8,532377692619515245143386022020),(9,8449315930624192716840),(10,15101255881),(11,6752237998240103956508),(13,1261025489527685125),(14,93097618525725993520513029),(15,1207024627612819469),(16,792724804889280552),(17,693269394247027544480156811270),(18,128450877253388956818538501),(19,76171476792769590746914841),(21,1013411082101039257),(22,9261296973025678630953),(23,5030413953865563911922087218290716),(25,31132533327436932286980103),(27,968327252440260661),(32,86441664369572614550798343),(34,1022576859423557065249462099972),(35,7674638256168252833927),(40,13825794191),(42,40878406091895764278397132244477444136),(43,77077544360074948073938984),(44,68916187962248216017543208),(45,4990044759108075236537775745466503),(48,10330568516987066195975),(57,178283314408939000453610389508),(58,522459663867091640850098307217),(59,79723788034088),(61,84121834545192),(62,1117003218775326857),(63,110510113611816),(64,869289846107152517),(65,79723788017704),(67,84121834528808),(68,1013422629590343813),(69,110510113595432),(70,84122371432488),(72,110510650499112),(73,110511187370024),(75,495234353137145978910866964521),(80,1207024624592855044),(81,1148554259388358860),(82,53198639728292135961665617),(83,1148524020133732499),(86,923344037020311688),(91,138555177050236),(92,389300641935207681905832873525591345864708),(94,389300641935232441916208542080267184160785),(98,125905154768936),(103,1878116497361395765),(104,11400231966485950660616),(110,4259615214474626482376950595803867541219426348),(113,4605525884809369043811123131964265614845141017),(114,139103321989175),(115,20771337607270500553677534112361201693),(116,609136020495837533237775728693),(117,33551455035463848864268334),(119,12953264180),(120,1491011),(121,7748434234164989026331),(130,20771337599837721755763337266649415684),(131,19949194611137382822494212),(132,1116979029519540358),(133,828752501658509364),(136,10000425012),(137,4685909879624235917343),(138,8449338455220539523112),(140,6936804518167793008680),(142,10268876852),(143,6936777500419930759220),(144,125908511072389),(145,239463847423908321833486560805025994892155657390383129),(146,10000310324),(147,1135033008501088297),(150,1396149973036507155),(155,63144820480370397701593152072028954656),(165,140203236540614),(166,869295893689606294),(167,212945636025492529259076435972),(168,9408879909721980739624),(170,100615582834820),(171,77077544427636639535734946),(174,968374534258720808),(175,14362550358),(177,309514329740850455494674063382),(179,382498151756759435198178190410558245904404),(195,1022608294705032899583736995880),(196,10268778629),(199,2556296107952543758779650910271776721382900004244473135120),(200,37780887443024900887068680),(201,14161920102095138001024206787878018213646294650811763153690652),(203,7748474770410060284051),(204,8080498149338322731155),(205,8080543201829485658269),(207,115457101809195093984813111),(208,1387141674270367764),(209,135254830145734),(211,28409064391208423985656142097124633493288001970198),(214,7708078258839841491549495354630173),(215,1040449725516685447),(216,11806335077677747380245),(220,619027450555939875047811031189),(221,140201625723056),(222,139103322169501),(223,9372085527150213128245),(225,8744603462786767626394),(230,114859316620756203868667949),(238,389329884951174371177438964367626783047694),(245,136349642924065),(247,11806208975237504294929),(254,37782916796570230849773585),(259,12986944728737325260817),(274,136901613223976),(275,139104932773974),(276,565269),(277,9408979023550479835298),(278,77078319172861790747041832),(279,631423777459821811893649293465),(280,9798992004),(281,136905708019752),(283,123709689569425),(288,5172623584950860265018376502616104),(289,95118829191208),(290,95118829854760),(291,125905692565544),(292,90718635196456),(293,869298094524981408),(294,77078097838974297084166184),(295,127008962437172),(296,1040455773166428295),(297,774709854475821097),(298,1026915284114505769),(299,1139534413735321653),(300,1026915284114505781),(302,1139536613296578748),(303,21103644608690191010825628886476464148),(307,767611684168060962188527058950),(308,100617059360808),(309,96218475716648),(310,127005338427432),(311,100616522227752),(312,127005875298344),(313,127004801294376),(317,9408879935012694573097),(318,77076953969679648659914793),(319,1035927981531652230),(320,9150449853405432553513),(321,38388006918185803495940137),(322,19647332212729982784610326),(323,8412152194057900466201),(324,91820295004200),(325,103372308125991632708026390),(326,97317853143080),(327,64986515060305552884154408),(328,7785350241959946649652),(329,6789194543930004275240),(330,828759099600830504),(331,9150449853405433364521),(332,828753601908244520),(333,828759099600601128),(334,828759099466383400),(335,8523364137141049434152),(336,7707625164623922361790234163109941),(338,517282369375186869726752533728843304239136),(339,51177793118972747380072065183894437908),(342,11363464594523139940357),(343,140203236450508),(344,15975173135897138012185),(345,20771337592410081520240230993746149422),(346,11419163613187714893413382348960883793238262276121),(347,102266259734690),(351,1148544363515273416),(353,136345952182359),(355,77078282130749906077515828),(357,139653413183653),(358,105016045478050),(359,1067454278367510568),(362,824257148368265256),(368,309515538777373061912037949457),(369,38387195238936259928244256),(371,139101174423604),(374,274854727617041208801543684126),(376,77078282337941328869294242),(377,9335020861534822211637),(378,314473645684251962642765398038),(379,84122639941766),(380,136352931569705),(381,58337681405927364815429672),(383,8523224525002509590663),(384,828752501322965044),(387,29319845718411576177057817),(393,106114751782952),(394,11879702568),(395,477902587829124472164515381380),(398,4685801177438910023809953220173864),(399,11879686184),(400,819739251532431414),(402,102266460979345),(403,58337681405931762861875240),(404,12953460776),(405,11879456808),(407,2535563670948496279326200072478766),(412,9408979006507378294941),(413,8032601757908981983470255819898884),(414,12282388532),(415,12550823988),(416,12013690932),(417,77075810226505035684167720),(419,19647258425753687946420244),(420,586852494772523684896695541813),(421,51343297467445340944379911182812946452),(424,15975173130948329078804),(426,18135842811234582790307848),(427,139103321989303),(428,1139537714687434804),(429,14020088505352818434077),(430,103916265185332),(431,101715899752500),(432,9335115476717268402228),(433,846777896962129972),(434,846777896961998900),(435,828760198978109492),(436,846774597487591476),(437,846777896022474804),(439,8523409190180961697925),(445,8523364137141049639047),(447,855785096552431766),(451,3579060207449779937300),(452,74356022284786945529905204),(453,11363685274753373151252),(454,101717106917416),(455,76775866167856072209104948),(456,136901614297140),(457,106115288719400),(459,16711688264),(460,101717107744808),(461,136901614297128),(462,1013416028762390664),(463,106115287646248),(464,140204713033943),(465,136902151184436),(466,101715093651496),(467,38388006751547119590703126),(468,136901614051380),(469,1117016417613045964),(470,136902151184424),(471,28412966809694823700963348),(473,7084382990301290471465),(474,8052730660229118212312928069328921),(475,1062963875161890992),(476,9150418326556760252457),(477,1117019716550607063),(478,519972560685230348484481522552444830597164),(481,828757448319205416),(483,14631420108),(484,15237447501880391680031),(485,103365100068916),(486,21104029996758603524979576041539805209),(487,1062975421309206734),(488,1148554258851373213),(489,12986944728738600427593),(490,106115288719412),(493,1000352269719158944142620622877),(496,1711436584052023325),(501,10367633169960086642720),(503,11363433064927097757716),(507,51177428023221085793878941840464576518),(508,123159664861280),(509,869298643609600157),(510,76473265890690621108625570),(511,842263300809064500),(512,1139514621251829812),(514,106115557072948),(515,106115556941876),(516,1010191112170186327141122588703),(518,76776124467326144994476205),(520,3579082729299630088217),(521,16979959860),(522,139100905775156),(523,119998505593084561550729220),(524,864795044049289269),(526,9298010295745312423989),(529,136354877481001),(537,9408970008107035582668),(539,1720444883153936415),(544,9150625511935056617513),(545,140203236532443),(546,1148524020670759074),(547,869295344537632808),(552,932334193576419462),(553,1144019321397625006),(562,140203236048967),(565,9335079445721493610551),(566,10330361345906179227665),(569,9334921800491069620384),(573,1108003719121936531),(574,14094147737),(575,8376949633909195151592244694401028),(576,3468379739159299039239),(577,314467903397401868480129982505),(578,140204377301116),(579,38386002167939151762148302034351611929),(580,100616186830900),(581,314474552489432276284576555037),(583,106115154288692),(586,571993285661219343515241431172),(587,139654620438583),(589,1876169),(591,172881056634355380324332343279085395582996),(593,77078319028741654399123509),(597,15237582609869883826198),(598,262474421489161483201370275844),(600,12027664488512367419398),(601,12027736547755672788998),(602,8043748802220925706402),(606,846779546632224820),(609,1148541614937530408),(610,1400734936860123189),(612,963883583378350214),(613,4612122919274396745760),(614,1035945575865442438),(619,190836674918686785193384953490176927946242878109433896),(621,8301940165559205372040),(622,15369576601),(624,3210026233041367851037),(626,1513259508011958288),(627,12987070831177366765599),(628,15053020595190753755202),(629,9150584977888606601288),(630,139652943757517),(631,1148544912331382946),(632,74355727132368820700774440),(634,1148556458747240655),(635,16980336840),(636,139103322169532),(638,307041169708493862060008423452),(639,114860939934234693262360653),(640,37782510824075525559132180),(644,693265463762203131503955836936),(645,8781573520375263109284),(648,138554371768461),(649,869295894159401012),(652,11437373171306787676191),(658,129756265242800),(661,140203236532439),(662,3568292112821534112499934936021202642653323305),(663,9298185948227756982471),(664,129757339050160),(665,122607224676495),(666,16040190086),(671,13758570629),(673,24483625863555102978187268),(674,125354594410633),(679,96725429056282854917644313),(680,117659958190103),(692,1801489334743490578),(696,631410175679274069262924529716),(697,15101255840),(698,13208620918393862373446),(701,115462211051653),(702,1040432680737505320),(707,3813571723129328827618771260309728409155682308),(710,122608969900183),(711,77076142290418560287391904),(713,1139547058992652476),(716,139104999710893),(719,8301904129062719234088),(721,10367493555622657843225),(722,129661795582611912733114394),(723,5132058767859177126511032730534050),(725,5152358506206670986287172134649991),(726,76776087812551869449257115),(729,172881056634404904272801227475779668123673),(732,3468379716619109343251),(741,1040449724912705671),(748,1540281106178498585),(749,38386973688841894594027540),(752,136903559987286),(760,968380033025499176),(761,1121479873723170840),(763,314474552710815711071929016361),(764,4259615213976105121872004117032728697103548447),(765,6937277362911205783907758458003481),(776,140202833682592),(780,15436906723),(784,240182432915918712263783161878),(785,38388006873149807222235168),(787,9408708772937080242216),(788,828762947488784520),(791,15237474527328594223126),(793,6936898554770341732061924385153049),(795,81922609283096),(796,11806479192864413949969),(798,130857387475110),(799,864775247806136384),(800,1204276),(801,1117010915356762244),(806,1031448572635545640),(807,32946918338680239438708780),(808,1148544913673625776),(809,38387896201690914952224790),(810,38387453493357689371549721),(811,1031427681042202664),(812,28412966809682179250135048),(816,9150404801462549848161),(822,1013416031312617512),(823,76472491059861889315405864),(824,9261328500422966902959),(825,1135037413527748780),(829,76473708644013105798881309),(830,1648378493358686254),(837,1148544913673674942),(838,1139537709519003701),(839,1148544913002471464),(840,9372008965414309183662),(841,1148539963052490914),(842,74356059200793091890380840),(852,14429692057),(856,136903559790678),(865,1148544911525994658),(875,90719642501172),(876,38386973855493774584840214),(887,8486484173537817460935),(890,631423777459821811893716574370),(891,123159664394264),(899,1116978479695929377),(900,16711606312),(901,1013420430231478408),(907,74356059178275094559817878),(908,4259861607985565560403589389124378991668682772),(913,62870636526974683537514536),(916,140203706269886),(917,14093884498192089202719),(919,314474552489409746191140593681),(920,37782141889190203077427231),(921,14499438108649850052614),(922,1787965337157812228),(923,68009198652316040866054301),(924,1751958533056086060),(925,1823994134176776196),(926,1842008532686258180),(927,8052809885368284702762095335383058),(928,15385147558008749203476),(929,4021840609816753848364),(930,1769972931565568044),(931,3449175),(932,3547445),(933,38386604821521011883319304),(934,136905774579814),(936,3318029),(937,314466089639638480372145266710),(939,3481873),(940,3547409),(941,549710364806472495737670254724),(942,14020088513049668321325),(943,140203236393136),(944,2629943),(945,1121501870532501545),(948,3449113),(950,3514649),(951,3547417),(952,3874408231249658874001166062125096),(954,3318043),(955,3350811),(956,3416349),(957,227799103071384259407772860436),(958,3514653),(959,3547421),(960,3383583),(962,3514655),(963,3547423),(964,15385147566805177770004),(965,1393940870750453478199875775019644083323002905),(966,26296534923593984560586777),(968,16948995741288587545664319651470950404),(969,14794766178158820032578),(970,14942340130748496445506),(971,1783483730447679532),(972,124826092304153396034289690),(973,1819512527466643500),(974,1842030525603495980),(977,11252991316006586122306),(979,18135842874288826065534996),(980,93094409386788946069331988),(982,8194885799888424430850827299790865),(983,29319845686869884097691656),(985,3137847),(987,3547447),(988,1878068121400131634),(989,37783433323410446352719904),(990,2150158270771006118239077379776518),(991,8486470657789723353222),(997,3547457),(998,3252551),(999,135254830145559),(1002,3449161),(1003,3481929),(1004,4990042279903893536822650238845076),(1005,140204712960188),(1006,14610298737421724516418),(1007,16711360552),(1008,77076142236367667170844712),(1009,1108012517094465743),(1012,136902150512741),(1013,15237582613719651172374),(1015,3137879),(1017,3514711),(1019,127008962355364),(1020,7416415367633520762920),(1021,16710533160),(1022,307041169708493860410606764060),(1023,64986515060303904690470952),(1024,1040449721691447428),(1025,14094114868),(1026,1031442522436575284),(1030,3514721),(1031,140202833797270),(1033,3416421),(1034,3383655),(1035,3449191),(1036,3481959),(1037,7121298999746991915048),(1038,1794196),(1041,38386973855481679487164441),(1043,4095636594410358423596),(1044,12986944728737324965905),(1045,69822587354720235020370070),(1046,38385793097221177249865748),(1047,26296534901074886576562205),(1048,110511791440006),(1049,136896043286552),(1050,8449437548705657290792),(1051,51178016225478991900676069276831260692),(1053,29319919505397767626555414),(1054,9076694405056833142919),(1055,37783433282875301464145940),(1058,589386673684719498422297142695471054200836),(1064,140202431144086),(1067,1139536612759576738),(1070,11437553318590417354774),(1071,102266460979240),(1072,112713431982132),(1075,1135033558256656425),(1078,15101190304),(1079,8523224525002375233576),(1080,936859236700463144),(1081,4686022487209253806111),(1084,548888),(1085,1466516),(1088,10330424396301230874632),(1092,846825948168123455144152260633),(1097,136354073264332),(1098,628949711433878560671468527636),(1099,86321931657268),(1102,38388006850631809420754975),(1103,1117010918578249885),(1110,1116993323170717828),(1112,63641820868159523130593934875658805273),(1113,15369609380),(1114,74961628455815535927697416),(1115,114362028630178),(1120,609136019684333936175377301657),(1124,74356870952122223957688470),(1128,16980590653),(1129,3468379716618840866835),(1130,38387896201692564555038751),(1131,123709756727456),(1132,1148557009711014106),(1133,9076667379609367904296),(1134,124834577955048838641868832),(1135,55617081735400891926749224),(1136,828746454143115304),(1137,28412966809700322802835487),(1138,114859759342613973703311405),(1139,15385134050510213914643),(1140,1040449724912705683),(1141,828753600028483624),(1142,1720444885033271343),(1143,136901546721382),(1144,631418941461494533986939224198),(1145,1031444175865364628),(1146,7932955736791659372584),(1147,9076816018191838306356),(1148,127008022913159),(1149,6789122479188201316392),(1150,84122639843460),(1151,7121267460254876278937),(1152,123709957546129),(1153,824242853374230568),(1154,14130777953351474946080),(1155,7563957783479456989320),(1156,127008962027560),(1157,968380035038912647),(1158,93696436884977388666396697),(1159,846777897297674292),(1160,792724803009445925),(1161,9076834030390317596806),(1162,135254359744647),(1163,69520023849405603923410984),(1164,9408708772937080184977),(1165,1135037963283595461),(1166,1387177408666705940),(1167,4021840619162602684460),(1168,81922609938484),(1169,11843381705806361255968),(1170,4612122911576070422557),(1171,74356354326180272301727784),(1172,16711606324),(1173,29319845718415974894657558),(1174,38388006882169101574660118),(1175,1040457422702567571),(1176,4989940759450500810370859561926696),(1177,38388006895679900456771609),(1178,14093884498193162969135),(1179,12986944724889437282336),(1181,96718751479049958212427805),(1183,1139516819134160936),(1184,1148544913942257870),(1191,4990042282019698233650276585496711),(1195,11806353092076257116189),(1196,1148541615004549255),(1203,2039991),(1207,623991602645481316667080736808),(1208,17114833069),(1210,14647043593583743614985),(1211,7563957791726800871560),(1212,16711360564),(1213,3568263526443932201454041125649878832506159136),(1214,1026936177788780676),(1215,77077507516134644034158792),(1217,11363757329598632009769),(1219,136349240836228),(1220,14429659188),(1221,1148524020133707828),(1223,119998505593084561550655492),(1225,1480779323962796200058800211902473),(1235,15237474523479968129046),(1238,9408807857626910089256),(1242,38387195238940657437827097),(1244,138555176222816),(1247,2576175538225075449395465035399212),(1252,1387199398966370324),(1257,1026936177453236356),(1258,208924121587772),(1259,11806488200064138469401),(1261,12987079838376689066064),(1265,905329640255578152),(1266,11806208974138932191261),(1267,12618036868861838114889),(1270,240188780772654411993527296020),(1271,118210654576692),(1272,1720444885033271358),(1273,14093884498192760234015),(1274,38386973832963681350492182),(1275,28412966809682178847457300),(1276,28412966809682178847457288),(1277,3579060201952221798408),(1278,460569311695856328558663598120),(1279,45639163538459366680371220),(1280,1108012517094187048),(1281,3383639),(1282,3383607),(1283,38388006895662307666550809),(1284,18740379584583234373206036),(1285,3416445),(1286,125908041441320),(1287,37783433354953239219109968),(1288,37783433354953239219109920),(1289,37783433323428041827393568),(1291,14093884496544365289527),(1292,4686035998005518393373),(1293,1040455223410835663),(1294,232759024547822918320613670929),(1295,115463853326531619520241686),(1296,12655038443398636167190),(1297,9150274186628532019249),(1298,1540282755446104086),(1299,2056340),(1300,16980476052),(1301,1148555909192614050),(1302,11437373172956055117855),(1303,17114833132),(1304,8301904131263286157352),(1305,3383679),(1306,8301904132362797785128),(1307,38388006873161902521286687),(1308,16980271292),(1309,115462210887732),(1310,1139511872674177076),(1311,11363757328498918924313),(1312,11363568183911840456729),(1313,12618009843414641926169),(1314,101715093749800),(1315,16980566252),(1316,17114833084),(1317,828760199582089268),(1318,12987070831176628543513),(1319,15101313225),(1320,1013431975707943069),(1321,140204712665140),(1322,60147638608557099930869782),(1323,3137889),(1324,1724931989905735712),(1325,84633293776101446645497878),(1327,29319919527919614859722784),(1328,12617996332615759814681),(1330,240188780329896536974230421536),(1331,250083535267882063511752671273),(1332,495228912380657396922425835560),(1333,101709120864280),(1334,15237582622516415488022),(1335,14094541001),(1336,9408978994412817670317),(1337,14093884498192558989367),(1338,123709689569484),(1339,1022418281489924148),(1340,160950945671151468505186172948),(1341,1112492474402766900),(1342,37782510923150869070585881),(1343,13758963860),(1344,15101141152),(1345,1148544913673560104),(1346,1148544913673560254),(1347,136349710721076),(1348,16980418748),(1349,240188780588186987199350358025),(1350,262470492037476332793191841836),(1351,16711868600),(1352,103366442246196),(1353,896305396288897076),(1354,7933005284632488460420),(1355,9076626847213796114495),(1356,139104999710772),(1357,1761428),(1358,9408695262688423854230),(1359,29319661219451688064376857),(1360,16979828788),(1361,945889557857517472536567668761),(1362,1148554258851373191),(1363,12986944727638216351775),(1364,3416373),(1365,16980222140),(1366,16711688375),(1367,112713432014995),(1368,12987079838376688607257),(1369,1148522920622260386),(1370,38388006850631808145678353),(1372,14094147636),(1373,124830114095222515898785879),(1374,1720444883154198590),(1375,139104194699472),(1376,84122438541352),(1377,17114800312),(1378,1144045712428294318),(1379,9408879932814342496418),(1380,869295344269393972),(1381,11806488200064071442464),(1382,140204712927447),(1383,7932924198398114988072),(1384,1135037963283333285),(1385,1148541614467678398),(1386,9408979014206107172916),(1387,1148557008100319394),(1388,1035953273653952553),(1389,14020097521897922011165),(1390,7416460413524660895889),(1391,135254830145686),(1392,314474552304843223513463930918),(1393,11437553318590417354790),(1394,1855518784765788192),(1395,38385793119740276106379296),(1396,38388006873149807557607455),(1397,7416419867934143488133),(1398,16980222153),(1399,855785096552194183),(1400,8449401510561984184360),(1401,13758963848),(1402,112713431982120),(1403,1148557009710989474),(1404,38387896201690914952200230),(1405,1148544911861538856),(1406,140204713115863),(1407,4612122919274396909628),(1408,37783433305410893599178784),(1409,1387141674270367780),(1410,76471679385118693282562088),(1411,136352864460901),(1413,4095636594410358448172),(1414,684616968187600920),(1415,37780961243513094387474454),(1416,9224480046622017282231),(1417,2810167),(1418,1135032464383246447),(1419,1035942826683719814),(1420,1711437685778513980),(1422,7121271975399509983389),(1423,37782510923156367232720925),(1424,869291495843684413),(1425,4612235510912603635741),(1426,314474552821352054828417941533),(1427,19647332235247982129446932),(1428,1071976571437711533),(1429,37783433305411993916112928),(1430,15973613741),(1431,29319919527919614054105110),(1432,2040039),(1433,7932987261437885997188),(1434,1135037963283595468),(1435,314474552821352054828417933341),(1436,37783433354935644885319712),(1437,38388006945207401125904416),(1438,139101979811997),(1439,28412966809694825110355993),(1440,846763051944345621),(1441,114856734306271119425634364),(1442,9150584977888808198276),(1444,7748335156072899846197),(1445,130855843790957),(1446,11437373174605322559519),(1447,68916520251368111275745332),(1448,123709957578897),(1449,37782658519626953905217568),(1450,30528070408622418444886021),(1451,6789203555527171481652),(1452,15237582613718174720022),(1453,1859732),(1454,1022613434336321741398120587289),(1455,1720444882952634419),(1456,314463066328920223972717699092),(1457,12987070831177568067609),(1458,19647258425753688349073437),(1459,1026935627428962436),(1460,26296534901072136656592904),(1461,8215069157966257656968425051930630),(1462,11437274089914821238809),(1463,1148557009711120574),(1464,100061396803607),(1467,11437445226701668032534),(1468,1720341),(1469,12101951365465422479368),(1470,99139665507487280553050120),(1474,15237402456538739040278),(1475,8781681617762845589669),(1476,19647258394216945212899336),(1478,10330505466592283009046),(1479,38388006873149807557795872),(1480,10330415389651463372805),(1483,15790975927630359339028),(1484,15369183365),(1485,11806208974137992675337),(1487,1126035161940942995),(1488,38387453493361538668937248),(1490,15385147560757058314260),(1491,136347965382711),(1492,314470321470415540720478142508),(1493,26296424243129542303227924),(1494,14094114949),(1495,14430011540),(1496,11806479192864883712025),(1497,14093884496542821785631),(1498,15973589168),(1499,103367843513964111937658905),(1500,77076142290422957662797969),(1501,9408978994413287260212),(1502,2150128559605231334346751075393563),(1503,139650863194285),(1504,117657945956485),(1505,631419243840446821342454792354),(1506,1040457421293019302),(1507,1108009218089869510),(1508,118210789040275),(1509,135254360244374),(1510,1117010917370028164),(1511,4685909887870237401113),(1513,9334921797191058325556),(1514,68009198625294443101831325),(1515,9076694401758298259591),(1517,15053034108739421585474),(1518,8301904114219379490868),(1519,232759023920552554471440326663),(1522,140202833731744),(1524,26296424243129542303277076),(1525,7121289990349184581792),(1526,8523265057949247488175),(1527,58337607600940520094040209),(1528,9408708773487305965734),(1529,2040023),(1530,2576128492272046993798201755557932),(1531,609136321583715909211664752775),(1533,1012719580152844824450391343129),(1534,1873567272162672702),(1535,9408911461309530554439),(1536,118210989957172),(1538,130302598029444),(1539,9408947485158948569250),(1541,1148557006019682466),(1542,7121222423158889545868),(1543,125906430500916),(1544,1121496923536334900),(1545,1148541614736023735),(1546,1031425481684066356),(1547,609137833626438655983547187375),(1548,117659959222405),(1550,122060220588185),(1551,314474552120375782775898505247),(1554,38388006850641155605127193),(1555,139104798384285),(1557,17114800311),(1558,38386973832971928358608918),(1560,15100272673),(1561,1139516821281816738),(1562,136900204765236),(1564,1108012517295775942),(1566,1040455222470705287),(1567,14093884498192089227295),(1568,9297978754048064987190),(1569,38388006850631809420746777),(1570,9298194926832661831741),(1571,9298059818841827450941),(1572,6789122479187865673780),(1574,11437373174605322436639),(1576,17114603727),(1577,38388006895682650913603616),(1578,26296534923593984560586772),(1580,77076142272404161106780313),(1581,76775866172376164510892084),(1583,21103644591356310488466181659103166495),(1584,846777896961876020),(1585,1148557009710866622),(1587,1022421581367271574),(1588,14647012062339038109700),(1589,7416370328337436999816),(1590,4612122919273859915805),(1592,38388006895683750760792096),(1593,139100570230836),(1594,12987079838376621506589),(1595,9408979024651467980990),(1598,589329277375936477927898816520),(1599,139099899183156),(1602,136354877710377),(1604,12349120564),(1605,2398324456700885835801),(1606,15385147558008279416877),(1607,62871559003799854209179781),(1608,11437260579116945760281),(1609,136347965464671),(1610,3137817),(1611,232751467765222564116929134614),(1613,13023973324872827199510),(1615,1108009218089869447),(1616,93091900251237576014536729),(1617,14429691956),(1618,262470492148165809933201719312),(1619,112713432015001),(1620,4611978784842451255318),(1621,65803925514002631188525785215066701853),(1622,136354744303719),(1623,140203236507838),(1624,389329884951174371177438968872876080545810),(1625,9150157071043290112029),(1628,11806479192865621934111),(1630,1134989028707237940),(1631,968389382095954055),(1632,115461676867485035196833886),(1633,16980082836),(1636,9150490364358582894632),(1637,15369609364),(1640,38387453493361539474243616),(1641,14905446628855839596585),(1642,127008761110703),(1643,7121289990349184696495),(1644,15101255887),(1645,869295344135118995),(1646,15101313229),(1648,38387896201692564689485856),(1650,1116978477883990077),(1651,136347965202495),(1652,314473645684265489936201023517),(1654,136352864444457),(1657,846777896962039860),(1658,869295894963937341),(1659,74961333821337757129318409),(1661,14130777965446639697951),(1662,136354073288905),(1663,38388006895682649101434911),(1665,55616491349508640773226512),(1666,1130538762374013094),(1668,13154541620),(1669,1761301),(1670,9076626847212990808211),(1671,29319919527907518755242016),(1674,631424986976031819071848169606),(1675,15532302638996890222600),(1676,12987070831177568362525),(1677,106115355779234),(1678,7121289990348714778769),(1679,1540284404982276118),(1681,9334921797191997907104),(1682,869298094524833937),(1683,38385793119740276307787798),(1684,2535541380471338592508879848054809),(1685,309517653216830649460676886550),(1686,1148524020133584948),(1688,138546787024920),(1690,1035933474190000169),(1691,1035953271506206761),(1692,10330505473188882989061),(1693,38386973832963681350451225),(1694,136905708019764),(1696,11474167580812160262173),(1697,38387896273767753061204000),(1698,125909249400884),(1699,1720444885033402462),(1702,17114833101),(1703,702645114753835061),(1704,2089209),(1706,1139547607807819828),(1708,139102180974737),(1709,1067478469435760772),(1711,10330505479785952755729),(1712,3456759802610970293228846808983953707041439748),(1713,11806208974138261053457),(1714,12986944720490987782175),(1718,1144050650632871967),(1719,12986944728737324933137),(1720,106389051217826614702506001),(1722,14698094644),(1724,138548733771828),(1725,16980590821),(1726,9334921797192467628192),(1727,8781614059370522738822),(1728,1148544911525945506),(1729,127008962699471),(1731,11843381700307326525471),(1736,15101075601),(1739,828750302635262087),(1740,309514329740850458243520241686),(1741,309514329740872988338164072470),(1742,127008962355252),(1743,12986944724889504325663),(1744,129757876101284),(1746,9408879935014238273736),(1747,123708548587673),(1748,479138177808791629520348145693450481958940),(1749,140204712665245),(1750,96718677692073663508422681),(1751,140203236565127),(1752,1761476),(1754,129757473218736),(1755,309514329740872973494287368224),(1756,3579078225696647258134),(1757,4612122917624860639254),(1758,114859759342597481028755488),(1759,2251609936497299083896645445173292),(1760,11806208975238779346969),(1761,11363464594522804396052),(1762,1720453),(1763,123709957873817),(1764,1035945575529382021),(1765,123708548612232),(1767,10330568523584068886553),(1768,10330613566177009647636),(1771,17114833125),(1773,140202632265903),(1775,29319845718422571293335581),(1776,11437553313092724842521),(1777,13490167941),(1778,125908712800453),(1781,1108012517094449353),(1782,140204511650014),(1783,11806488200064943775769),(1784,4686035998008135917599),(1785,140202833731774),(1786,16711606425),(1787,125908712833230),(1788,819708464871432246),(1789,7896071240446439505981),(1790,139104060186781),(1791,139104999710877),(1792,15089999660526313381934),(1794,8301904128513567596697),(1795,11806208974138932191257),(1796,1761413),(1797,6936754982421794029713),(1798,16711688345),(1799,1108003719927685270),(1802,139103590695076),(1803,38388006882169101775986713),(1805,2039956),(1806,1035911483957256216),(1809,10330613570575056158737),(1810,140202833797328),(1811,1212563),(1812,14905469169393964777511),(1813,887310291930628229),(1815,16980582588),(1816,16980254925),(1817,139653010940109),(1818,869299194304897169),(1819,4686035998006323879967),(1820,58035265456512438152527895),(1823,8523251547150365376678),(1824,8818579612809165349060),(1825,11363757328498919055401),(1827,15237433991081509568534),(1828,140203236311206),(1829,15369781381),(1832,215421213909605466986906886161),(1833,10330469431197724491796),(1835,10367462021079417413654),(1836,15237433991081979469849),(1838,12986944728737324982289),(1839,1540300897656692758),(1840,1026926275069550656),(1841,11363433067675876794373),(1842,4612235510914549817373),(1843,31133418915280303409061913),(1845,3579060206902842753046),(1846,15385147558008749203492),(1847,11806208975238309601309),(1848,28412966787175725985407001),(1850,139104932888776),(1851,123708548292753),(1852,1035927981531652233),(1853,140204712976574),(1854,4686022490505305563183),(1855,38388006954214600514904086),(1858,3925366737142386083887481578132847604015636511),(1859,48663950005250511327371284),(1860,14093884498193632993367),(1861,9408974511706863960236),(1862,828750302635261975),(1863,30527775260712291088408584),(1864,28412966742131483441569812),(1865,1540282755445891091),(1866,123708548587677),(1867,12618036865013211799574),(1868,38388006850631808950984729),(1870,85771571437601),(1871,123709957972128),(1872,139652338819167),(1873,1143967638042107934),(1874,139101174210708),(1875,11437553330685045162015),(1876,1010196854899879905402200621122),(1877,10330469445491778330632),(1878,10330568530181138620424),(1879,1585320401457225760),(1881,136905774383158),(1882,8276094660117651752209828521984032),(1884,262463237744553761983627837444),(1886,968374535534575763),(1887,11363649242107862130708),(1888,125908712874190),(1889,1067448230181314708),(1890,19647258425752038611853334),(1891,13490135173),(1892,11437373172956055117849),(1893,569521637376446581826372837572),(1894,15237433991081509568537),(1897,314465182133594508309005803540),(1898,103367843486942513972305945),(1900,450657327019078901515644575798),(1901,84633957822823561458556948),(1903,2576106207839370768051042945015828),(1905,968375085223272584),(1908,10537312308),(1909,1117003219043786886),(1910,11363649245956354228265),(1912,124826276812127629019258942),(1913,12987079838375883300889),(1915,1387177408666705956),(1916,14093884496543895789647),(1918,4095636594410694066220),(1919,15089828501747556081668),(1922,14905541226988472623148),(1924,1071986468787331217),(1925,15237447501881062907935),(1927,869283245211238428),(1928,55617340012335922936791142),(1929,93091014645392451370721300),(1930,9408708772937214402710),(1931,1148541614467727495),(1932,74356059178275094828253334),(1933,140203236565190),(1934,123708548292761),(1935,77075773310498890396647488),(1937,14610298723676822274079),(1938,11364333886018043682836),(1939,4685909879623765975069),(1941,15089733919010300411908),(1942,140204511649982),(1943,1148555358832697527),(1944,123708951240857),(1945,1144036915261587604),(1946,314473646274561299195126587417),(1949,14905446628856040955950),(1950,4686035998006323896349),(1951,314474552489441271389002047513),(1952,725163654659670032),(1953,6936696433976968118419),(1954,239478005721006349672821270983615739864671376789094404),(1958,76471679389622843269824674),(1960,1013398437112283152),(1961,869299743725289634),(1962,314470018906806646047871598609),(1969,1117016417277452433),(1971,15100805265),(1972,10367642179909597126688),(1973,1116984526607818884),(1975,1148554259522642124),(1976,77077433585028865186873501),(1978,1135037413527748797),(1980,77077507466587350813245574),(1982,7121271971552091701391),(1983,15101173920),(1985,10330568530181138620436),(1988,1117024113858846924),(1989,314465182133603519358027694100),(1990,16980418724),(1992,72240992360238507778736264),(1993,1139548156356477085),(1995,16980385952),(1996,11363649245956488470569),(1999,1148557008704118946),(2001,127007486189744),(2002,136345280765975),(2003,136354743263273),(2004,1253523),(2005,1117022463114641508),(2006,136345280520215),(2009,139101174349986),(2011,140201692618897),(2012,124825391327875843876003871),(2013,9408978992213727133853),(2014,702645111263600673),(2015,38386863053418398359117856),(2016,38386863053417298511839264),(2017,255041944922882352690147565590),(2018,63473212966837899587181743815665393708),(2019,314467903397401870129397424169),(2021,1144040757645844521),(2022,38385793119740276307787796),(2023,8301904129064732737693),(2025,139099899183261),(2026,14130597807717649653791),(2028,9334921796641302511769),(2029,1148557008704413871),(2030,1286291),(2032,127007553093807),(2035,846764701413154949),(2039,2150098845719631791801134525636612),(2040,18135916674775919785852948),(2041,96725429056282854917668884),(2044,96723437632088224171286553),(2047,29319661129369800717606937),(2048,232759023736076107084845989908),(2049,136352864460841),(2050,136354743509033),(2051,232759023736076107085114449942),(2052,11363757328497979400217),(2053,4685864846376405737503),(2054,84628386433217748785111057),(2055,1117002668414541833),(2056,139650796011693),(2057,28412155085388391460806675),(2059,83568722632727),(2062,2398315440155648008200),(2065,84628017435291377369079833),(2067,693321382779718539340622848025),(2068,62870636662084321626095751),(2069,26296350433634148407255060),(2071,232759023736076107085248667668),(2072,125358420099272),(2075,38386604798997516188327944),(2076,552147553871704218008820039700),(2077,28412966787176825497002004),(2078,16980582629),(2079,2576116100176383390432318338572308),(2080,12618036865012607639574),(2081,9334921796641302454417),(2082,2150158270771006118245676664365097),(2083,12986944719391476154397),(2084,936859236566245521),(2086,8523251547150365376647),(2087,69824827285535),(2091,11806208965891655467037),(2092,115465919361883271307444302),(2093,869299194036617249),(2095,1365185175439622160390),(2096,55617339940271181939146884),(2097,15089733919008555704326),(2099,136902620020800),(2101,2150098845719558013830939430526982),(2102,114362699776135),(2104,12618036868861837647879),(2106,11363757335096324431892),(2107,29318849481636657039179805),(2108,900819987944882217),(2110,136354743509065),(2111,126459138613289),(2112,1144024264971444265),(2113,1720444882952609847),(2114,1013431975908974737),(2117,905324690440110213),(2119,38388006895683748143300637),(2120,37783433305411991298613273),(2124,12987070831176427577376),(2127,79169199546393),(2129,16980123821),(2130,139103322202327),(2131,12987079838376689000521),(2132,16912449632),(2133,12987651859851130929184),(2134,1144040757645615145),(2135,26296534923593984359268383),(2136,828750302903738504),(2137,1144051204818452534),(2138,15828450447202401878048),(2139,14093884498192760496175),(2140,38388006895679900658098201),(2142,16980582461),(2144,13154623641),(2146,9408839394919600980130),(2148,38388006873149805678551069),(2149,15100747921),(2151,968375087236694163),(2153,7674714813513627435144),(2154,125908510998661),(2155,8523364146487838040226),(2157,14647012049144898576388),(2158,14352044306644888551455),(2161,139101174472756),(2164,983009018693486852242999001106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27745f98037005d 0xbe5f981a505e6 0x25fc2a984331bd9 0x17a4179cc511c4a) (w 0x542b5802f13be 0xbe01b8bf3136e 0xec64ef85e90985 0xeaa219c01519d9)) (q (w 0x138e309860d0aa6 0x232a017c6a9005d 0x17a4281c9df1da6 0x222c07f83e50b86) (w 0x33641e3454b9156 0x345a2aaccdd214a 0x37bc2ca87c50252 0x2c944a888cb0da6))) (q (q (w 0x3fc38383e513a2 0xdc4db854b1116 0x2fcc01788ab0ad6 0x16fc17989de8b7f) (w 0x15ac00a899900e2 0x152c445855513ba 0x2fcc01b89b7005e 0x2c9c79584e885e7)) (q (w 0x232c44a84310bbe 0x277c2df806900c6 0x16f400a84c31332 0x27442aa89dd0b6a) (w 0x3fc38383e5130a 0xbc2a588ab1116 0xbcc5f98037136e 0x130e5a4857885e7)))) (q (q (q (w 0x2a6c70488010d21 0x19a427186070bce 0x2aac20c85550756 0x106622a85550756) (w 0x85c47d44e38e26 0xbcc01784e28b7f 0x138e01b8bf3136e 0x10438d85230209)) (q (w 0x1f043c08a3303b2 0x39bc07d81030352 0x232c0f284311f16 0x5941f289d10b86) (w 0x138c4ee85bd05e6 0x1065f9802f1156 0x7ec305855f10c9 0x30744a88b2503be))) (q (q (w 0x26dc17989d10082 0x22ac27189dd006e 0xafa017cbf3005e 0x15642a983c70886) (w 0x277c020ce2518a2 0x2fcc4db802f020b 0x281c45d402f806e 0x6a61d686dc806f)) (q (w 0xafe6bd86630ce1 0x370a153c749054d 0x103c54442f387e2 0x227c4cc8fa712d2) (w 0x23241fe44e3805e 0x12846f28b330a4a 0x215c6bd8f250dda 0x1b4c2b58a890cc6))))) (q (q (q (q (w 0x5cc3b38aa90012 0x25a424d899900e2 0x435c07443fd805e 0x3a654d85771b8a) (w 0x3fc1fe89c119da 0x1b4c27188ab03f2 0x2fcc2b5888b136e 0x10f432943fd8012)) (q (w 0x1b7c46585d50266 0x176c46544a19bfe 0x1284271c8ab01fe 0x25a44db83fd12a2) (w 0xff65f9888b005e 0x24369856b01d1 0xc4c1c98cd681d3 0x148e5e788ca8627))) (q (q (w 0x37f420783930b4d 0x246ff86b70d56 0x149425089508a4b 0x12864db802f12d2) (w 0xafe6bd86ed057d 0x169e0048fb30652 0x325c55481ab069d 0x3784099843d0f62)) (q (w 0x232c2ea80ff0666 0xcc44ff41ab83f2 0x9a41eb838106fe 0x1b4c1c98f530626) (w 0x26dc0fc81ab12a2 0xff425088ab01fe 0x25a47d990a31116 0x6ae004802f17e6)))) (q (q (q (w 0x2fcc0d58afd13bd 0x433c0458cc88357 0xc760048271063a 0xff629c8a591df1) (w 0x12864ba8c6902e1 0x111a2e0ca071195 0x1a62026c26f009a 0x9c424e8ac50dde)) (q (w 0x16b4134861f0332 0xd148678ebd175e 0x15ac0268231021e 0x4841c986d30652) (w 0xa541238f528ba7 0x241c9826f11ea 0x14c630f85308bd3 0x6645d785ad1126))) (q (q (w 0x8c408783451d7a 0x174c2cd8e330bd2 0x15ac24d8121179a 0x111a2e9c3290da6) (w 0x3f9c04183fb04d2 0xa522f4c009041e 0x272c138886f0052 0x181e1c983290c8a)) (q (w 0x2f34118804d0b35 0x1b4c2b589990c0e 0x1642026c5c112a2 0x15ac0268de3152a) (w 0x242e089510da6 0x266430389d2809b 0x27042e089510ad6 0x378c4f182308b23)))))) (q (q (q (q (q (w 0x1c4c0268e330b22 0x27044db85c112a2 0x12c45d48634809b 0x1f343dc8645066a) (w 0x14743c987dd0ad2 0x205c40681d91de6 0x212c42681310f0e 0x27c417a884f1092)) (q (w 0xae420f89cb0c2a 0xe0c12d8271030a 0xd148678ebd1e32 0x13406d810f02b6) (w 0x232c0f685d31382 0x17044a886d30726 0x1c4c4c289d10b02 0x324c4ee89b70dc2))) (q (q (w 0x16c42db802f12d2 0x26dc4ee85bb1156 0x4c66f18998809b 0x7664cc84c70845) (w 0x23cc30f8b17076d 0x2ebc2d68d1b0776 0xd1475e81970332 0x166c0ec8231021e)) (q (w 0x15ac24d8121179a 0x4c20ecc0090da6 0x27742dd88ab1f4e 0xedc5e68ade876f) (w 0x22ac017896903b2 0x1b4c02687130b76 0x222c4658a0712a2 0x2fcc0d589dd136e)))) (q (q (q (w 0x247417985f883b3 0x1d9c3b28aa91466 0xff4274906302e6 0xede03881ed0dc2) (w 0xedc4e5861704a1 0x25444c289d10072 0x14c447943b7940e 0x6645d785ad1a36)) (q (w 0x43c1a28ebd032e 0x26645e683b70462 0x1c4c2b5849b0242 0x277450389510da6) (w 0x192c09841218012 0x65e0cc84b48263 0x165c65f8eeb152a 0x4c45e6864b1332))) (q (q (w 0x76471981211382 0x232c50389510da6 0x16c42db802f12d2 0x1c4c2b585bb1156) (w 0x6ac4ee804d1926 0x245f989b71116 0x14a40558560809b 0x283434b82dd1166)) (q (w 0xca42058667048e 0xadc0dc858e8243 0x1a1c38f86bb07f6 0x19945da88f3079e) (w 0x111405185ed0bde 0xca41e88121218a 0x10e454641218012 0x418c7f88a0907be))))) (q (q (q (q (w 0x3fc2098c13309d2 0x13a4098906307e2 0x2b480741318266 0x48483e41b980ba) (w 0x16ec45583d11332 0x272c4db81ab13ba 0x25a402689df0d1e 0x2ed2090cbf3005e)) (q (w 0x272c33f82af1b02 0x4841e889990c92 0x16ec455804d13be 0x26dc4b481ab13ba) (w 0x136004802f17e6 0x396072835712a1 0x4862f185e71d81 0x1d6a0d5c5df1519))) (q (q (w 0x37142bc84c31a9e 0x33640ecc0090ad6 0xe4c7e742af809a 0x84c2b943578012) (w 0x25a402682af076f 0x36c2157c4cf005e 0x25a4194869f0a1a 0xabc1d58553005e)) (q (w 0x48480242af809a 0xf3e66c89cb03b2 0xf3c0ec85e30881 0x544cc82af19b2) (w 0xbc4b483b7009a 0x23f2026cbf3009a 0x15ac2bc8dc50be2 0x37943218e0e83b3)))) (q (q (q (w 0x1ad43768dc50aee 0xabe3318d7b148e 0x15e46e288011909 0x224a1e7c04d0ad6) (w 0x110670785950b52 0x76415783cf1381 0xbc4b4804d13ba 0x5f40a98ac0855f)) (q (w 0x1340178a450306 0x16ec35488aa82a7 0xabe02689b7055e 0x54c2f8859f11f9) (w 0x1341578219148a 0x108a017c02f12d2 0x2664017811b1002 0x15e4157804d002a))) (q (q (w 0x24f2017cbf30ad6 0x8ac524404d9bea 0x2427189df0d96 0xabe09988ca82a7) (w 0x54c4ee83f30f4e 0xccc45580ff03f2 0xdfc582847082a7 0x3d4a1e7c0090726)) (q (w 0xca41e784b1a146 0xd45d744b58012 0x30cc13482930062 0x2f3404183930652) (w 0x237a261c009096a 0x130c2388f5306fa 0xca425a8bcd0106 0x35f410f80090726))))))) (q (q (q (q (q (q (w 0x3d3225ac0090726 0x111c6ac82691ea6 0xe4c194855d0122 0x31c39144478012) (w 0x28c2f782310aae 0xd0c478834505ae 0x34a063c009153a 0x28c29985570152)) (q (w 0x14d448388928153 0x1ca437882d70d0a 0x20c0548f2f218a 0x135c10f80c7179a) (w 0x1bd44d684490946 0x232c50c89df0c4e 0x27741c986d30652 0x26dc0a98951096a))) (q (q (w 0x20e004888b1156 0xa5410f8077051d 0xe4c138886f1afa 0x2542054c0090652) (w 0x26dc46580a90bb6 0x277c44588ab01fe 0xdea054c0830d1e 0x8d414783530662)) (q (w 0xe4c138886f052a 0x210c3a481a112a2 0x2a44ee83f315b6 0x3fc041868f13be) (w 0xca44db888b1156 0x277c20f8c768107 0x4cc0f685db1412 0x20c6858b3d1196)))) (q (q (q (w 0x11c2054c88b136e 0x2a44a883930962 0x240418329081e 0x403c2a087ae8153) (w 0x1e5a063c99910ca 0x17f20a9c3df07e2 0x403c2a080cd03a6 0x33643281ed1332)) (q (w 0x1ce43cf830f07a2 0x10e43ab88111c6a 0xfc43b5876f083e 0x5b450483d707be) (w 0x11544e8802f1fe2 0x281c4ef813303da 0xaec0a98b0283a7 0x32440668439061e))) (q (q (w 0x2aa450287571022 0x1d9c3b2876b0ede 0x4cc4e888651c46 0x2ed405140cd9332) (w 0x38d41fd8ddb0d0e 0x3032147c0090652 0x83c14784450156 0x1ccc39a87a1019a)) (q (w 0x3e41e889990066 0xbc0e980f50202 0x7b41998455130a 0x281c4ef868f1396) (w 0x26dc44580091196 0xce05489dd0106 0x8c4058824505b9 0xe0c13483450e2e))))) (q (q (q (q (w 0xe4c36988f506fe 0x33620f8c708163 0x1dbc0b581290162 0x180c1eb865b1022) (w 0x17543708cff141e 0x2c646581ed0652 0xe4c369868f0481 0x150405841d38012)) (q (w 0x74c4ef8865201e 0x33419340b19332 0x277c46585d50726 0x33f434c40cd83a6) (w 0x350c2fc86750b3a 0xc7450989cb1df2 0xca44c289d11382 0x33fc1f883df0726))) (q (q (w 0xbc3708a110cb6 0x2c4120c49b0baa 0x33455888071466 0x74c4ef8cff07ae) (w 0x2c601788cb03da 0x54c00f80bb0195 0x150471190db0e9e 0x26144e88999201e)) (q (w 0x904080886503da 0x1d6451980cd0162 0xf5c40888070ede 0xbc67f8ab11422) (w 0x1b8446585d503da 0x2d1200fc1d313be 0x2c62b58e331bc6 0x2774019801f12a1)))) (q (q (q (w 0x26dc44580830152 0x25a464588ca803f 0x20e44588ab0067 0x255c2ff904717e9) (w 0x2aa43e488110a9e 0x8143b3876d0ede 0x3843bd40a987ca 0xf4034814f066e)) (q (w 0x3c9c0548e5302e6 0x2a607f83e5040a 0x27742ff85c315ad 0x1d9c3b78ba51022) (w 0x102205dc009005e 0x3362ff9047154e 0x1f2c1a88fef12ad 0x4ac39e80cd1022))) (q (q (w 0x5cc01e80691196 0x2a44ef80bb1ca6 0x26144e8802f0b02 0x25a407f83e5040a) (w 0x222c00f88ab0106 0x232a01ec999136e 0x1812041c02f1046 0x1f2440885ff026e)) (q (w 0x1d9c3b6876f1416 0x10a42e4878a8153 0xbc2ff90991196 0x2774102898513a2) (w 0x381c46540cd95fa 0xf9c06688110f96 0x20c4ef8afd13ba 0x3364cc89b712d2)))))) (q (q (q (q (q (w 0x5cc172812b1325 0x1f2c3b7845f02da 0x2ac41f18cd11022 0x81408984310baa) (w 0x26644c2802f1196 0x1e5c86d817081c3 0x1dbc4eb82e51326 0xf6466888110f96)) (q (w 0x10c42ea8ab107c6 0x3e446582050226 0x274401780e10202 0x26644db8969130a) (w 0x17fc0e888ca81c3 0x5b43e188091b5a 0x81405483e70e82 0x43a2095c02f130a))) (q (q (w 0x139c3c587dd03a2 0x2a42ff9099154e 0x3fbc0b84137840a 0x11846de842d1326) (w 0x20243e58a0b1b5a 0x3e446581371022 0xf9c054812b0202 0x3844ef833913ba)) (q (w 0x8144c289d1005e 0x25444cc89b712d2 0x7c01e8009019a 0x2bcc051403d9116) (w 0x5cc094805d15be 0x32cc4ef80bb1ca6 0x1b4c07f8969040a 0x25a2019c03312a2)))) (q (q (q (w 0x2abc0cb40838106 0x2f341188597021e 0x20c4a886d3197e 0x15ac1e889df1bc6) (w 0xf400480331156 0x7e00f89b71116 0x20444ef8ab11195 0x1c40b9876f0176)) (q (w 0x7e400f802f1332 0xce44580ff136e 0x254201ec647104d 0x20e445813301d2) (w 0x1c5421f851b0079 0x1804351833516be 0x28cc40883ef1d7e 0x1d9c3b2876f1552))) (q (q (w 0x175424d89c1005e 0x5a201ecafd13be 0x232c041803d19ee 0x3fc4db81f9003e) (w 0xcc24d89c11116 0x14ec300403d9156 0x5a486d81cb0fba 0x20e0fc806b0136)) (q (w 0x21942ae832d0d3d 0x27444b488cb0106 0x14240ca4083930a 0x1dd4050800100ce) (w 0x18e45d88cd30ea2 0x196c37180830a02 0xf841ad87010a0a 0x1df442181b3036e))))) (q (q (q (q (w 0x1f0c3b388090e92 0xfcc5d29009172e 0x270411d803d13ba 0x7e407f80330936) (w 0x222c4e8802f1156 0x3b7a000c01f136e 0x2bf446589df03da 0x4264325864e8067)) (q (w 0x282c40882f30dfa 0x17443b3876f1552 0x1c44f681730b8e 0x11241dc403d8dc2) (w 0x431420584791c6a 0xcb410785c313be 0x7b406389ed007a 0x266401989dd1196))) (q (q (w 0x26dc4458985005e 0xce0048001003e 0x164c18c8fa31395 0x25a42078fd30c8e) (w 0xf6004849b1382 0x378c7758ebd0461 0x32fc05886d30882 0x378c5e640838ad6)) (q (w 0x277450389510106 0xf444ef88cb007a 0x26dc44589690066 0x277a019c001003e) (w 0x181457e85390a5a 0x2a43e4881113ba 0x27b40b9876d0ede 0x2744017899900e2)))) (q (q (q (w 0x254201ec205130a 0x22c444f8b5f207e 0x277c46584310baa 0xf424d83d11382) (w 0x7c4db888b0066 0x62b58b790002 0x86c46b8f630c25 0x3fc06881a0803f)) (q (w 0x24222403387e6 0x20e00482b6807b 0x2b22050c00907f5 0x2455940a98012) (w 0x2ee0048bea8163 0x1002063c0091865 0x245f740cd8012 0x3860048bb881a3))) (q (q (w 0x13ba074c0091061 0x24603412b8012 0x53e0048b56826f 0x2eea0cac0091a35) (w 0x246c041978012 0x7460048d7c8397 0x2f0a0e9c0091639 0x2454942418012)) (q (w 0xade0048bd4851f 0x3f3a15dc0091ea5 0x247b842dd8012 0xc760048fd8861f) (w 0x3f4a193c0091f3d 0x247dd43378012 0x8ae004822a8673 0x3e4a1adc0091f65)))))))) (q (q (q (q (q (q (q (w 0x24821437b8012 0xf46004882a8707 0x31fa1f0c00920c1 0x2470243ef8012) (w 0x100600486c287f7 0x22da204c00918b1 0x2457b44418012 0x12c60048856888b)) (q (w 0xb32228c00908a1 0x2434942cd8012 0xbc600482f0896b 0x2f4a192c0090649) (w 0x2403a44c38012 0x1256004849480eb 0x11ca263c009158d 0x2401544738012))) (q (q (w 0x135e00488c08057 0x163a271c0091815 0x240ab44ef8012 0x5e004801682af) (w 0x8ba244c0090911 0x2408a422f8012 0x5460048150822b 0x15c2282c0090de9)) (q (w 0x2439b45098012 0x14b600487e08a53 0x23fa298c00912dd 0x243ff45338012) (w 0x158600487708a9f 0x27f22b4c00910bd 0x2451545718012 0x1646004866e8b1f)))) (q (q (q (w 0x236a2cac0090b55 0x2434a45978012 0x167600489308b37 0x2b521a1c0090685) (w 0x24007459f8012 0x3e09980328013 0x44b480e5004d 0x9e00083b11116)) (q (w 0x25a401383b71155 0x7c80740278002 0x232c0f0871902d2 0x1d243b7888b01fe) (w 0x20e451988430efe 0xfcc01786e10e02 0x44b480e513ba 0x9c4a883571156))) (q (q (w 0x3c22013c00112d2 0xb6402380d50a6a 0x34423b82bb05ae 0xec2019c55f0436) (w 0x400a8001004e 0x84c00788aa804f 0x222c2b988cb03be 0x44b480e513ba)) (q (w 0x222c013807112a2 0x10fc2ef80b8801f 0x26c04f87430c9e 0xbcc48e87030316) (w 0x282c3c081b3036e 0x1d9c3b287791552 0x1b841f980ff02d2 0x4a40908ade808f))))) (q (q (q (q (w 0x2744017861b008e 0x1c407289dd130a 0x3c369888b004e 0x7c43281df1196) (w 0x25a42b982131156 0x1004004401f8002 0x192c4e0801f13be 0x3c013800112d2)) (q (w 0x2600080151332 0x232a007c1210aa9 0xf94383802f15d2 0x200fc0091156) (w 0x37bc4654027837a 0x277c58c88430f96 0x222c000802f0082 0x1064ee800907ce))) (q (q (w 0x4004854b0aa9 0x277400f81048013 0x10401380010012 0x2625d836e8003) (w 0x190a00fc92f0461 0x1b2c2b58913175a 0x10608d90d4804f 0x17c4771857b0461)) (q (w 0x13aa023c0930ad6 0x169c83e409b8bde 0x270204fc9691332 0x3463238577093a) (w 0x165433184511451 0x34444986471382 0x272c4b484f7013e 0x27e000856b0e26)))) (q (q (q (w 0x20e451989f31195 0x22ac04f89dd15b6 0xc5a04fc951136e 0x5e414980c70062) (w 0x234691847308f2 0x9a018c329042a 0x277c00089690be2 0xd2c3d440d1813e)) (q (w 0x15e448a801101ea 0x1b2c0178041004e 0x2bf44ee83f30ad6 0x26dc00088cb03ce) (w 0x34413090051156 0x277c4a889cb12d2 0x7640004011813e 0x10400f402792d2))) (q (q (w 0x7e2b581af0776 0x9c00080419f4e 0x1efa008c9990022 0x2d7a013c0011216) (w 0x5fa04fc331152e 0xd4c07a80970312 0x20e43a48a33013e 0x26dc4ef8adb1086)) (q (w 0x564369890b072a 0xfcc0008c1d0b86 0x8ec85189dd04fa 0x22ac485801f1382) (w 0xe5401383d1053e 0x25a4008800102b2 0x4410c85728023 0x20b2008c00112d2)))))) (q (q (q (q (q (w 0x40c001401f83fe 0x7c001c33301f6 0x2b9c3e08265140a 0x277c793842b1276) (w 0x5944c2858115fa 0x7fc19983e50002 0x323475c401f9156 0x98c3e181030dca)) (q (w 0xd1c5918143027a 0x10a47628b6513ca 0x26144e8802f1196 0x9e0ff833307ca) (w 0x22ac013801f13b9 0x1062013c011003f 0x27e0008097959a 0x1edc3a4800320e9))) (q (q (w 0x2b840f2884304ca 0xf942158b251632 0x31444bf40038666 0x27c4ee800313be) (w 0x274401785810ad6 0x444558165130a 0x44e58027136e 0x22ac33d80108007)) (q (w 0x34665988aa804f 0x2bc48340d58022 0x2b3c1a18223063e 0x2ef2057c1590732) (w 0x6cc30090570a72 0x1df440687c3085a 0xf945cb8ba50a02 0x1c84596410583fe)))) (q (q (q (w 0x88c41e85570162 0x41407a87d910f6 0x28c46584fb015e 0x9c4ee80d513be) (w 0x2f2c48a80530b86 0xbc2b587bf183a 0x2664455898513a2 0x564369801108aa)) (q (w 0x26dc000800312a2 0x9c04f8010804f 0x232c57489de80a7 0x40ac802f101e) (w 0x21940fd805313ba 0x441f283990b7e 0xc4a881591156 0xd1a029c001004e))) (q (q (w 0xf942b588cb16f2 0x4445589b703fe 0x4161cc829e81ab 0x9c00080d512a2) (w 0x9c020899881ab 0x232a013c00101aa 0x274404f89dd166e 0x4144a880111156)) (q (w 0x14c29589df0002 0x7945744041804e 0x27c46589df13ba 0x22ac1f2802f101e) (w 0x40ac8011004e 0xe001805392a2 0x401380970021 0x1041418052812f))))) (q (q (q (q (w 0x2774001862d0022 0x14ac4ef4011812e 0xe01380030022 0x5945358001008e) (w 0xa008c9690002 0x4600889cb05f2 0x277a013c49b1381 0x2bc449404181a2)) (q (w 0x153c04d885100a2 0x24c00f895102b2 0x272c0008003099e 0x26dc008804108aa) (w 0x277411d8db6808f 0x307457e89c10b86 0xc000802f0936 0x254445581ff07ca))) (q (q (w 0x440208047003e 0x261a008c9b71396 0x23a42e5856b0af6 0x5400080030022) (w 0x1aa400040038006 0x108c4cc40018006 0x461eb87a68007 0x1c2a00fc3e51275)) (q (w 0xdc4b6402f8122 0x201bc3ad14d6 0x8cc4b1400197e6 0x33d463840419662) (w 0x11e0f685d519fe 0x14614a8e790539 0x273a029c6451291 0x19244634097a102)))) (q (q (q (w 0xde01b893c8137 0x22a204fc2831399 0x5aa057c8c71e4e 0x346432900f03ea) (w 0x7e43d383d71491 0x39445589b701fe 0xccc4b489dd1b56 0x35600089a90276)) (q (w 0x4002082c3f32001 0x120473584e920c6 0x4860b3816c8237 0x4f610283e5200d) (w 0x1e9c3b286a7134d 0x4d41f384551db6 0x35820a1c0011352 0x73400e863111ce))) (q (q (w 0x1b8419983732106 0x68200ecd471416 0x1d945548b851642 0xf3a0c5c16f0ece) (w 0x66c04141a18652 0x277c0ab89c0836f 0x1ed43f9907083b3 0x7343cd8d610e76)) (q (w 0x3e402288390f4a 0x173437083330202 0x11649984350876 0x14a20fac41f1265) (w 0x12a4545427d9fc2 0x7b409a80ff02d6 0x26a446585cf1116 0x244458142838002))))))) (q (q (q (q (q (q (w 0x36ac6b089dd07e2 0x96c131805d01f2 0x27ec0b68d3913be 0xccc8058519167e) (w 0x7b409a89d1130a 0x12a446585cf1116 0x25a419480011352 0x5ac11484d4853f)) (q (w 0x2664432900f0a82 0xfc45a586fe8453 0x10dc33a89bf0a6e 0x42ac6a3883b0dc2) (w 0x2774107862713be 0x22ac14f89510a4a 0x25a44c283290506 0x173c44581ed026a))) (q (q (w 0x44d484a91196 0x201c42682291cce 0x1dbc3a48a0b0fae 0x1fc450187f30f6e) (w 0x12a444487f50fda 0x222c0f681351396 0x26644d488cb0b9e 0x234c3c842298002)) (q (w 0x7b409a8a091d22 0x16dc09842838b9e 0x290c2ec85fd094e 0x99c3da87f3101a) (w 0x2d5414187330f1e 0x55c3af89c10a6e 0xccc503848113be 0x4d44e8898512a2)))) (q (q (q (w 0x232c2e7888b03da 0x1a344ee862d1332 0x25a419480011352 0x1fbc82c41318452) (w 0x1f740808825131e 0x201c27f816b0f2a 0x39ac6dd88390eca 0x277c02e86e11576)) (q (w 0xe4c138805710de 0x27444c283290262 0x222c0f6813512d2 0x18b44cc88cb0b9e) (w 0x26a4114868d13ba 0x281407140578002 0x4c60ab8fa681c7 0x2894731847f13be))) (q (q (w 0x1d9c3b28aa91406 0x8a43168057171a 0x4d44b489851332 0x232c2e7888b03da) (w 0x35b202bc0011352 0x35600089a901aa 0x173c09a862f0ec9 0x4d42e7862e8453)) (q (w 0x16dc6b8807284cf 0x5c42e785fb20e2 0xa0e0f681350036 0x35841f8823d1605) (w 0x1edc28c8ec90872 0x1e9440382830fea 0x5b400d80f904ce 0x126c4e080d50452))))) (q (q (q (q (w 0x4d44e889850666 0x133c465888b03da 0x44d489cb00ae 0x744223821e81ab) (w 0x25a41c989dd0a4a 0x11c422489de83a3 0x19d41a98e8907ae 0x14dc256869d047e)) (q (w 0x26a44e886031d5e 0x44d485cf0002 0x3a4c75784ad0202 0x20445218a250bb2) (w 0x1dbc5548a031466 0x4d44e887670eca 0x232c2e7888b03da 0xe4c4d489cb0652))) (q (q (w 0x3544a881d112d2 0x270400085f500ae 0x222c84888aa8453 0x7444d488cb0b9e) (w 0x99e02b80010bea 0x96410782d318d5 0x174032829d10ca 0x12b400c810102d6)) (q (w 0x161435082671426 0x274452185d91d26 0x173c44581ed026a 0x26a44e583291196) (w 0x25440e889690726 0x270400085f501aa 0x8a602b849b0452 0x173c4458b631155)))) (q (q (q (w 0x15c0e889a91196 0x1d72133c0010bea 0x3a2421b8ba907e2 0xc3c28242838dc2) (w 0x3abc14189df0d9a 0x201c42682671b76 0x1fb450187f31416 0x261424d89c10452)) (q (w 0x173c44581ed026a 0x26a44e583291196 0x25440e889690726 0x42fa805701aa) (w 0x16a45a08a0881ab 0x1bc47968ded083e 0xc3c449869705b6 0x4ac33f81bb1d16))) (q (q (w 0x29f44ef88ab0936 0x7b409a8951140e 0xca402b88cb1116 0x35434689dd12d2) (w 0x7120e8c0011352 0x28415d80ed05a6 0x2fb471f8385021e 0x332450c83451156)) (q (w 0x21bc14a89df0116 0xe4c36882710802 0x35434689dd03a2 0x44d489690652) (w 0x272a06ac0571196 0x35402b80ed85f2 0x107c0358c7c821f 0xc3c692847110ca)))))) (q (q (q (q (q (w 0x22ac24d81cb0cfe 0xee45038a7d13be 0x222c0f6896912a2 0x277402b80d51196) (w 0x44d4810f0d1a 0x29b485b80ea80d7 0x7163b28f691466 0x144434c8683036d)) (q (w 0x145406c88930156 0x1574196820f015a 0x2fec02e886509d2 0x284c0e2817108da) (w 0x36ec455849b1382 0x10044ef86e11432 0x18b434689dd00d6 0x173c02b80d5021e))) (q (q (w 0x25a44e8898503da 0x44d488cb026a 0x1f5c5be40579116 0x5c40c5876b01ea) (w 0x2d440058537201e 0x277c5f28a510c1e 0x84c4cc84a92016 0x26a409a8b0f1156)) (q (w 0x3944ee88cb0002 0x15c4db89691116 0x3dbc0dc88b480d7 0x12a480589df00d6) (w 0x4d458788ab1332 0x277446580011352 0x25a402b89b701ca 0x36444b4406b9116)))) (q (q (q (w 0x222c03581e910ca 0x1ae02b89b71196 0x1adc33a857517e1 0x170c2248f2f0e52) (w 0x3a5c14589df0d4a 0x1d945018815176e 0xcc45580ff01a2 0x1ac4a8839306ae)) (q (w 0x232c09a89cb0952 0x26dc44580011352 0x25a4194899900ae 0xa8c17781dc80d7) (w 0x105c3b988210cfa 0x34e42ec8e930e3a 0x1d943c287f3109e 0x129c72c87b50f6e))) (q (q (w 0x402c587843d1bc2 0x2b62ee86e1026a 0xa404a804917ed 0x9c44378033052a) (w 0x2b44a883930da2 0x1ac3168a8313be 0x222c00089a90652 0x26dc07289dd1196)) (q (w 0xa64cc896900ae 0x2a140e5844b056d 0x2b44e588ab13be 0x25441dc8649161e) (w 0x44d488cb026a 0x26dc07289dd1116 0xa44cc896900ae 0x256001802880d7))))) (q (q (q (q (w 0x400411d85dd03b1 0x3fc0f083f306aa 0x44d488cb026a 0x15c4db80e513ba) (w 0x2664014807112d2 0x14a2068c0951116 0x185c5e28cd506f2 0x27e42528fa705ba)) (q (w 0x25a402b89b7026a 0x222c4cc802900e2 0x344455809500d6 0x26a446589df0bba) (w 0x199c15d40d58002 0x157c7d3827d0d3e 0x232c06a81e910ca 0xa44b48057136e))) (q (q (w 0x254035888b1332 0x90206ac0d11156 0x102c13b8f1f0b1a 0x14a435986b70de6) (w 0x11243928caf08ea 0x25436880d50cfe 0x344455821300d6 0x35602b89b712d2)) (q (w 0x27042b18c391bed 0x27e43258a1d094a 0x277c0cd81e90bba 0x6540e5831910ca) (w 0x34445580d5065a 0x1c403580950da2 0x232c09a89990052 0x25a444580011352)))) (q (q (q (w 0x1ae74a88aa8053 0x26a44658135161e 0x3944ee888b0002 0xa44b48057136e) (w 0x5ac64a871c812b 0xb3c238805d083e 0x390424886731eea 0x4d437085dd0936)) (q (w 0x44d480e513ba 0x1a7433a8db50726 0x3fc19480290ab2 0x25441ab88ab03c2) (w 0x15c4db8969012a 0x1362068c88b1196 0x6ec26688930a1a 0x36d406889df1826))) (q (q (w 0x25a4000832913c6 0x15c4db80290ab2 0x270204ac09512a2 0x1d9c24d8aa91942) (w 0x222c00089a91b9e 0x26dc07289dd1196 0x254014896900ae 0x25a402b89b700d6)) (q (w 0x78408240958052 0x222c068c13501fe 0x277c2ee80e513ba 0x44d488cb098e) (w 0x15c4db8029012a 0x26dc4b4806b12d2 0x3e22014c02900ae 0x13dc34b869f1c62))))))))) (q (q (q (q (q (q (q (q (w 0x280c52089e680af 0x1ae3b387651552 0x201c1a88f051de1 0x2dac4ba8cab1022) (w 0x8142e6806b02e6 0x3f0c097813901fe 0x1a40b38b9080d7 0x13a408d8eff20c6)) (q (w 0x314c1fe84810b6e 0xf9c10286e10b9a 0x3561028120812b 0x7540eb82eb0181) (w 0x24ac75787fd0b42 0x173c4e889851cd6 0x36ec757811a8183 0x201c3aa80c107ce))) (q (q (w 0x280c03687330f0e 0x27ec24089f70fea 0x4d42e78e711486 0x26144e584a91196) (w 0x44cc89a913a2 0x222c01489b7040a 0x366c2db811a8183 0x27444c289510276)) (q (w 0x81426589991352 0x222c000802907ce 0x16dc52a8e4881b3 0x3644ef811b04e2) (w 0x4d42e7889d0996 0x1a344ee83e71196 0x26a44e889850182 0x26dc10280011332)))) (q (q (q (w 0x2922060c88b0052 0x1a3421140d98672 0x44cc89a913ba 0xc2415a41058182) (w 0x2a7c31084cb0a7a 0xf9c46581350b9e 0x26dc10280c1020a 0xa44d489d1130a)) (q (w 0x30644580011332 0x375c19c846b12a1 0x3f0c4ef88ab1492 0x222c46581350bba) (w 0x272c06089990052 0x44d489dd0d1a 0x3dbc79d8ff8820b 0xcac4bb873b05be))) (q (q (w 0xcdc3e58b510422 0x174807806901f2 0x27e44fb88ab0fea 0x4d473888890902) (w 0x27444c288cb03d6 0x12a4060888b0052 0x26a44ee868d1396 0x43e08289990002)) (q (w 0x1c446581eb0cb1 0x272c2548105021e 0xa44d489dd0d1a 0x41644580011332) (w 0x1b246f682711a09 0x50c4ef89cb0cfe 0x40ac4a888cb113a 0x26a4455870701fe))))) (q (q (q (q (w 0xf9c44580011332 0x43e2e18029020a 0x282c07c81cd031d 0x1ec45d582e51552) (w 0x24342158d271cfe 0x1b841f383330276 0x280c820834e8237 0x5bc3b387651552)) (q (w 0x18ac29b8b7a8243 0x27045068667048e 0x3922097c4a90c8a 0x9c433f84431652) (w 0x12d418f812f1396 0x28143eb8b4d12a2 0x266475687650ed6 0xf9c445889d13be))) (q (q (w 0x41400089a90052 0x2d44807412f8182 0x43c46581eb025e 0x170c01480c11116) (w 0x8d43fb89ca821f 0x3a3c80e8fc31382 0x254425a813500e2 0x1d943b38aa901c6)) (q (w 0x27444cc810f2046 0x232c44e89df0b86 0xa41f381eb1116 0x4be08280011352) (w 0xb40a1c6f11125 0x107c4e08df30e4e 0x219418684570c96 0x1b3409788ab16a2)))) (q (q (q (w 0x2aa43e480e312a2 0x277c3b387650eda 0x232c0f5889d2046 0x26a44e885c3021e) (w 0x30444580011332 0xb6014810507ce 0x1f247f983f7123d 0x1db455487410f12)) (q (w 0x43e1f381730ece 0x272c5a68afb12a1 0x1d9425284a9140a 0x227475689f913be) (w 0x26a446581eb026a 0xf9c44580011332 0x4be0168029020a 0x26a40b3cc431195))) (q (q (w 0x4141f3888b0002 0x3c6c4e0416b8052 0x129425489cb0c96 0x232c0f5813513f2) (w 0x26a4097816b13be 0x222c00089990052 0x344465412f805a 0x44d488ab01a3)) (q (w 0xb6445802d020a 0x8444bb8f6f0c1d 0xcac0b589df005a 0x17480780710abe) (w 0x222c4cc80c1025e 0x293c16189b6805b 0x170c01680011352 0x13a42db82e08183)))))) (q (q (q (q (q (w 0x26a2082c05f20c6 0x25ea097c0010586 0x180c75788dd18ea 0x1eac554880d0f86) (w 0x10bc21283f70f4a 0x4f20b5c3e51f16 0xa445580c11f5a 0x5be44580011352)) (q (w 0x293c5768f6f0a05 0xa41f280c1005a 0x26dc44588ab01fe 0x3444d4416f82de) (w 0x22ac060888b0002 0x397a068c16f13ba 0x1d947b484fd1406 0xe1c2188f830db2))) (q (q (w 0x3d520b7c205026a 0x1cec3cb8f050cf2 0x232a0c5c0650e6a 0x26144e881a502de) (w 0xa400089a901a2 0x4ec4a8416f9116 0x29241eb83392002 0xa4102816f13be)) (q (w 0x27744d480c11116 0x5a20b7c0d10002 0x21243b788e70316 0x1c3436f8bb3109e) (w 0x3b4c1eb83e307b2 0x277c4658039026a 0x3dbc1188865213e 0x2bb46f18fdd1cee)))) (q (q (q (w 0x18540b789b7149e 0x1a344e5849b1382 0x26a44e8898513ba 0xb444580290002) (w 0xe2a0b7c0d10182 0xc2c3e18b3b1552 0x1cd439d87970f5a 0x40ba032c3e700ca)) (q (w 0x44d488cb03d6 0x5bc1f380c11116 0x347c75a416f8052 0x12bc501881120c6) (w 0x27e43b2876f1ed2 0x2074449418f82e2 0x116c6b18f04832b 0x17e02f818a8337))) (q (q (w 0xec3fa878703b5 0xf6402f807320e2 0x10c4089818f07c6 0x272c32388cb026a) (w 0x133c4e889850d1a 0x270407c81010182 0x277c016816f0936 0x222c10280011352)) (q (w 0x14ec082403b8052 0xf9c0b3405f9076 0xa44ef803b13ba 0xee44580011352) (w 0x1e0437386e91961 0x4d421887c119c2 0x21941eb87730336 0x1c3439a873b1196))))) (q (q (q (q (w 0x261407480391cee 0x289c0d289a913a2 0x41474c89dc820b 0xec4db88cb03d6) (w 0xa400089a913be 0x3d406880c1005a 0x222c0b780f90202 0x25443c688ca8077)) (q (w 0x26a452483d70672 0x222c06880290002 0x2d6c31d40d18076 0x416366867f04e2) (w 0x17e265805f13f1 0x272c25685b71b35 0x132c4e884a515f6 0x272c30a86348317))) (q (q (w 0x146c01f8819020a 0x1cc3f885b7194a 0x1624495883b00be 0x27444c2818b13f2) (w 0x3e408080f5099e 0x81406084cb0076 0xb40b7849b1382 0x232c3c68951026a)) (q (w 0x3444ee83e71116 0xfe00089a90052 0x2aa45018a251dd9 0x2e6a02fc7670eca) (w 0x41640880738f96 0x290a039c0730fe9 0x41430180730a2e 0x17c7568bfb09d2)))) (q (q (q (w 0xfc11d8db70b6e 0x81426588cb026a 0x44d489d1130a 0x222c24d89c10182) (w 0x3444ee83e7005a 0x3dbc52740298052 0x26dc02fca7f007f 0x5bc07a803b0052)) (q (w 0x22b40bc4029805a 0x9e435d805a805b 0x4344c382ff097e 0x1b4476383e1115a) (w 0x8547be80d68077 0xd6c4328537011a 0x1fac4038e5d0c06 0x22ac0f382c30652))) (q (q (w 0x16e4cc88cb127e 0x68413481750535 0x11cc2388951018e 0x291402d841f087a) (w 0x16e4b488cb0652 0x103412c8c1911c1 0x3724165825880e7 0x24c14e807310de)) (q (w 0x29144d4871300b6 0x25a42d380290652 0x428c12c405b8002 0x2c1c049829d1b92) (w 0x16c4ef83271396 0x291419485a71382 0x16e00089690052 0x15e258866300ad))))))) (q (q (q (q (q (q (w 0x232a039c9991f4e 0x1e945028a33143e 0x30624d89c11f32 0xec0ba90a307a1) (w 0xe5418e838301da 0x173403980c112a2 0x1ce00080291352 0x306366822b045d)) (q (w 0x270424d812f0515 0x2ddc3da86470fe6 0xc9c4e580c112a2 0x277402d807313be) (w 0x1ce4b480290002 0x3972060c20b0cc1 0xf4c07540c794ae 0x162472f88ed0a3e))) (q (q (w 0x28cc536880d0516 0x2b6c41c88411406 0x17344cc89850b76 0x34600089a913be) (w 0x19fc0ab8ad10539 0xb5c01e41058652 0x85407090d308ee 0x17f429b854110ca)) (q (w 0x272c1458a03100e 0x3864cc8329020a 0x272c350867f1685 0x282c501828b0b0a) (w 0x15042fe8809100e 0x344070808d10ca 0x1be401485bb03ce 0x232c2e789990652)))) (q (q (q (w 0x22b2070c0011352 0x27cc43289510bd2 0x1fcc403884d1cba 0x3d0c4c341059406) (w 0xa6c60c80a104e6 0xa2c4e5886f0afa 0x173c4cc8329020a 0x82c08b81791196)) (q (w 0xca429640a19352 0x29b447680ea820b 0x201c2db84a91466 0x2bfc5808e6b1076) (w 0x173c2a081f11cba 0x234050416f8dc2 0x4144ef816f10ca 0x266446580e11156))) (q (q (w 0xa400089a9130a 0x277c50c88aa8143 0x38410590b081c3 0xa405080931196) (w 0x3a2c167869681c3 0x16ba0b7c3290cfe 0x1c8413f800d033a 0xb4434b84710892)) (q (w 0x372412c82ab059e 0x224c00586f102de 0xa6c000849b15ea 0xca40dd8093053a) (w 0x38401481050946 0x25a40148a450142 0x22aa006c0730df2 0x107c5ff40a1829a))))) (q (q (q (q (w 0x391c516858904b6 0x3bb43d28a051406 0x272c0ab867f1382 0x44d483330c92) (w 0x232c2e78d6d1332 0x26a4014839512a2 0x82c29940e18002 0x34482788ab12a2)) (q (w 0x26a4465802913be 0xcb448c40d18002 0x10240b188aa82df 0x34480189cb0396) (w 0x232c2e780e10052 0x9a068c0011352 0x1ec455480279f32 0xa41ca895116ee))) (q (q (w 0x22aa070c9cb01a2 0x118c23385a90386 0x3cb46f681fd007a 0x157432d86f110ca) (w 0x6ec34b88930a6e 0x19fc0e5812b0ebe 0x3844a8904f13be 0xa400089a9072a)) (q (w 0x532070c8cb01a2 0x22ac1058aeb115a 0x277c8278a1912a2 0x4ae01480011352) (w 0x26a47dc87a5004d 0x7f443240278002 0x14dc2ae865b1156 0x72c3af86970812)))) (q (q (q (w 0x74a0b1c0290cfe 0x366c2dd88ab0416 0x25440b7886503e2 0x4ac0b189cb004e) (w 0x44d488cb01c2 0x3409780d10052 0xd0a006c96900e6 0x232c0a3895114e2)) (q (w 0x272a013c9dd0252 0x201c20f81871de2 0x21944a88e5d0342 0x24fc4658031028e) (w 0x2774161802713be 0x2914006812912d2 0x44d489990052 0x2a3404e80ca804f))) (q (q (w 0xa8420b88ed039e 0x282c5018a331de2 0x16dc3ee86450eb2 0xff44088809100e) (w 0x7c472e8aff18a6 0x17404688650a82 0x22ac105811702f2 0x27444c286e11432)) (q (w 0x272c01485cf0252 0xa72018c0011352 0xd0c26b8ac105a2 0x277c3668449014e) (w 0x254409480290062 0xca400089a9028e 0x1b446868ac08063 0xca4018886f04e2)))))) (q (q (q (q (q (w 0x9c465814712a2 0x25a400089a91332 0xa4522800d0252 0x261c4f18950804f) (w 0x5fc465810d028e 0x4a400089a92116 0x9c018c0290126 0x344b48029148a)) (q (w 0xe547d28950804f 0x26a4006802912d2 0x3e944d440738002 0x16641e8409d8002) (w 0x28cc66086491396 0x232c4328e5d100e 0x17344b489dd0706 0x31c43240a793be))) (q (q (w 0x71c20f80ab13e2 0xf44191840b08de 0x45c46586491396 0x17342dd88ab0416) (w 0x2744a880a713be 0x9c039899912d2 0x26a4014800d0252 0xf043a240c78002)) (q (w 0x15942d2881f0572 0x272c075867d07a2 0x276c853853d0c92 0x20344f88d4711da) (w 0x1c0441c88411466 0x173405386e1018e 0xa44e8898513be 0x44d489990252)))) (q (q (q (w 0x9c039809d12a2 0x108a063c969001a 0x3c5422486b71e5a 0x266404e8951018e) (w 0x3409489690052 0x3ea44c3409d804e 0x2862dd80a0818f 0xaec1bf8275018d)) (q (w 0x51c4a890a306b6 0xa44ee908b1196 0x31e00089a90252 0x2b740a68e9d18a5) (w 0x277c01481290142 0x25a406380011352 0x1ce04e8073001a 0x112435b8f2d01d9))) (q (q (w 0x232c0a389511e2a 0x4a4013809d00e6 0xa400089a9001a 0x2e9c4a8400d92d2) (w 0x277c4b48029072a 0x16a013c0011352 0x1ce00089a91f4a 0x219412d808d0535)) (q (w 0x232c0a38e5d06ee 0x213c42687b7101a 0x304237841f13e2 0xccc194807313ba) (w 0xf5c4b4802906da 0x277c2e68999001a 0x1ce01380011352 0x25a44ee831306b5))))) (q (q (q (q (w 0x234040802c813b 0x203472e811710ca 0xaec4f888cb109a 0x22ac10582fb083e) (w 0x2544194809d07e6 0xf5c4b4802900e6 0x277c2e68999001a 0xb601380011352)) (q (w 0x1ce00084971351 0x20a4324847f100d 0x82c43280191156 0xc741c18129115a) (w 0x25a44c289dd014e 0x2064ef85cd1332 0xcb405582bb08dd 0x39ac62f82f4813b))) (q (q (w 0x73c4f840a18b9a 0x2843ac8a330196 0x7c472e8811100e 0x274432806f0a82) (w 0x71c0c280991196 0x16c42db81170382 0x17344cc89d1130a 0xbd2050c20b0dc2)) (q (w 0x29e2e68e6b1dfa 0x31c43ac81cf0195 0x19246a18811014e 0x1bc2a081f11cba) (w 0x61404c809d10ca 0x232c08b81c1038e 0x82c37085cd1332 0xfc41f988ab0142)))) (q (q (q (w 0x1cc4a8808107be 0xf5c4ef8027005a 0x26a40148969001a 0x29244ee40278002) (w 0xb6013800d07ae 0x41480181311395 0x9c01683f31156 0x25a401480011332)) (q (w 0xc402d4027801a 0x9c4b48029148a 0x69c1b8402d93ba 0x232c0a3843d03ce) (w 0x9c4ee825d1382 0x17344b4800d07ae 0xccc00089a913be 0x45c7524031805a))) (q (q (w 0x11a40ba8c6680b7 0x1b447d1803b1bd6 0xe5418e838301da 0xf5c2c9803112a2) (w 0x16c455802d001a 0xa44b489dd004e 0xc41938c848063 0x277412e89c1005a)) (q (w 0x9c00683d712d2 0x10f47ea89f2805b 0xb400089a91196 0x1f4314403193be) (w 0x254401dc39519b6 0x22ac10580270062 0x25a4006802d07e6 0x3b0c34b40318052)))))))) (q (q (w 0x272c33f81cb1d16 0x126c08b89c10c8e 0xc4014820b020a 0xb437c83f31156) (w 0x364b4800d004e 0x28cc39d8e290e35 0x8f407d80430dd2 0xa1467087c1047e)) (w 0x7c83b882d1f82 0x10ac19981ff07ca 0x4f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,136354878521385),(3,981893031400808581),(4,1040455223410761861),(5,14161658060),(6,136345951928373),(7,139103590686935),(8,57123700556860616949809172),(9,8449315930624192716840),(10,15101255881),(11,824242854582845468),(13,1261025489527685125),(14,171563034824164040804667458654726058591083395172888051938576506902),(15,96718751479049957876867101),(16,792724804889280552),(17,693269394247027544480156811270),(18,128450877253388956818538501),(19,21103644618596734414470504948317986845),(20,16644243509),(21,123707407442073),(23,1013420430231478312),(25,8301904129064732852369),(27,42208039661587282850552485304372469800),(29,9150490390200193384601),(30,140200686117036),(31,1148554259522486473),(32,1121531553991098408),(34,1416267478904515311245225428804333319221354517),(35,3914960668636651510804674198626329),(38,1121501870599700534),(40,69520023849412203543560232),(41,1026920777511411766),(42,40878406091895764278397132244477444136),(43,1139547060536148161),(44,68916187962248216017543208),(47,1148554259522461844),(48,10330568516987066195975),(50,778601280547845078224642046779783892877672045452244099078),(53,172881056756109265415283791985043514302489),(57,139654620176437),(58,63776629951444050058035345),(59,79723788034088),(61,84121834545192),(63,110510113611816),(65,12483674284),(67,84121834528808),(68,1013422629590343813),(69,110510113595432),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,1416267478904515311246132898013367328699752473),(75,1144040762612105257),(77,126448736477214),(79,623991297720391897348741439529),(81,1148554259388358860),(82,53198639728292135961665617),(84,106115154313268),(86,2576175535504401951344908036202521),(87,69518990584005409204871221),(88,140200551833772),(91,138555177050236),(92,389300641935207681905832873525591345864708),(93,869298094525046944),(94,389300641935232441916208542080267184160785),(98,125905154768936),(102,139100905914420),(103,1878116497361395765),(106,170158797820741757707318536198358858645524),(108,140204712583325),(110,4259615214474626482376950595803867541219426348),(113,562197647966791730944219000640852363304985),(114,139104865755329),(115,20771337607270500553677534112361201693),(116,13490094214),(119,12953264180),(120,1491011),(121,7748434234164989026331),(131,19949194611137382822494212),(132,1116979029519540358),(133,828752501658509364),(135,1393940865599187889721348694366627921947328518),(136,10000425012),(137,4685909879624235917343),(138,1031410636598706216),(140,6936804518167793008680),(141,11602063187183629231349167501606519424202725072912),(142,10268876852),(143,6936777500419930759220),(144,2089303612808067765794752537198600),(145,239463847423908321833486560805025994892155657390383129),(146,10000310324),(147,1135033008501088297),(150,1396149973036507155),(155,1148553159809441964),(158,240188780588150949056281255958),(161,1148555910333448396),(165,140203236540614),(167,828760199649271860),(168,1148544910854660136),(169,14610384314609596538926),(170,100615582834820),(171,9408879935014238224577),(174,968374534258720808),(175,14362550358),(179,74958086852099517597581337),(181,95042366040471626289464993137532427941993652982808582),(195,1022608294705032899583736995880),(196,10268778629),(199,11601851326022018003905713063947442415175295213576),(200,37780887443024900887068680),(201,14161920102095138001024206787878018213646294650811763153690652),(202,136353267941524),(203,1148557006153965620),(204,8080498149338322731155),(207,115457101809195093984813111),(209,135254830145734),(212,16711688232),(213,21103644603739337658778825546034151455),(214,7708078258839841491549495354630173),(215,1040449725516685447),(216,11806335077677747380245),(222,139103322169501),(223,9372085527150213128245),(245,136349642924065),(247,11806208975237504294929),(250,57730893922596550892511257),(259,12986944728737325260817),(274,136901613223976),(275,139104932773974),(277,1148557009710751933),(278,77078319172861790747041832),(280,9798992004),(281,136905708019752),(283,123709689569425),(289,95118829191208),(290,95118829854760),(291,125905692565544),(292,90718635196456),(293,869298094524981408),(294,77078097838974297084166184),(295,127008962437172),(296,1040455773166428295),(297,774709854475821097),(298,1026915284114505769),(299,1139534413735321653),(300,1026915284114505781),(303,21103644608690191010825628886476464148),(308,100617059360808),(309,96218475716648),(310,127005338427432),(311,100616522227752),(312,127005875298344),(317,9408879935012694573097),(320,9150449853405432553513),(323,8412152194057900466201),(324,91820295004200),(325,103372308125991632708026390),(326,97317853143080),(327,109411407282228),(328,7785350241959946649652),(329,6789194543930004275240),(330,828759099600830504),(331,9150449853405433364521),(332,828753601908244520),(333,828759099600601128),(334,828759099466383400),(338,517282369375186869726752533728843304239136),(339,71946980553112057894194050500774821908),(342,11363464594523139940357),(343,136343133036567),(344,15975173135897138012185),(345,20771337592410081520240230993746149422),(347,8301904129064263073949),(351,139103590285487),(353,136345952182359),(355,77078282130749906077515828),(358,12819341489),(362,824257148368265256),(369,38387195238936259928244256),(371,139101174423604),(374,274854727617041208801543684126),(376,9408970011955728621740),(379,84122639941766),(384,828752501322965044),(387,29319845718411576177057817),(394,11879702568),(399,11879686184),(400,819739251532431414),(402,12483698833),(404,12953460776),(405,11879456808),(407,2535563670948496279326200072478766),(411,16979968157),(413,8032601757908981983470255819898884),(414,12282388532),(415,12550823988),(416,12013690932),(417,9408668240540165390376),(420,586852494772523684896695541813),(428,1139537714687434804),(429,16980123822),(430,103916265185332),(431,101715899752500),(432,9335115476717268402228),(433,846777896962129972),(434,846777896961998900),(435,828760198978109492),(436,846774597487591476),(437,846777896022474804),(445,139104999555229),(447,855785096552431766),(451,3579060207449779937300),(452,74356022284786945529905204),(454,101717106917416),(455,76775866167856072209104948),(456,136901614297140),(459,16711688264),(460,101717107744808),(461,136901614297128),(462,1013416028762390664),(463,106115287646248),(464,140204713033943),(465,136902151184436),(466,101715093651496),(467,38388006751547119590703126),(468,136901614051380),(469,1117016417613045964),(470,136902151184424),(471,28412966809694823700963348),(473,7084382990301290471465),(474,8052730660229118212312928069328921),(477,1117019716550607063),(478,519972560685230348484481522552444830597164),(481,828757448319205416),(483,14631420108),(484,15237447501880391680031),(485,103365100068916),(486,21104029996758603524979576041539805209),(488,8523265057949247438998),(490,106115288719412),(493,1000352269719158944142620622877),(501,10367633169960086642720),(503,16979968052),(508,123159664861280),(509,1013416031312650393),(510,314473646016451016044577366048),(511,842263300809064500),(514,106115557072948),(515,106115556941876),(520,3579082729299630088217),(521,16979959860),(522,139100905775156),(523,119998505593084561550729220),(526,9298010295745312423989),(529,136354877481001),(537,1117016417075241001),(544,13960208573),(545,140203236532443),(546,140204713099486),(553,1144019321397625006),(562,140203236048967),(565,9335079445721493610551),(566,10330361345906179227665),(573,1108003719121936531),(574,14094147737),(575,8376949633909195151592244694401028),(576,3468379739159299039239),(577,314467903397401868480129982505),(578,140204377301116),(579,38386002167939151762148302034351611929),(580,12282175540),(581,314474552489432276284576555037),(583,106115154288692),(586,69823399128566814393950340),(587,139654620438583),(589,1876169),(591,172881056634355380324332343279085395582996),(592,8052809881137044397161287738605572),(597,15237582609869883826198),(601,12027736547755672788998),(602,140202632208556),(606,846779546632224820),(609,1139516820946157620),(610,1400734936860123189),(611,1148544913673625793),(612,963883583378350214),(613,4612122919274396745760),(621,8301940165559205372040),(622,15369576601),(624,3210026233041367851037),(625,140204712648887),(626,1513259508011958288),(627,12987070831177366765599),(630,139652943757517),(631,9408708775685859410080),(632,74355727132368820700774440),(634,1148556458747240655),(636,139103322169532),(644,77076437460848885408071732),(645,8781573520375263109284),(648,138554371768461),(649,869295894159401012),(657,9150157071044296761369),(661,140203236532439),(663,9298185948227756982471),(664,76170849932309730903359528),(666,16040190086),(671,13758570629),(673,24483625863555102978187268),(674,125354594410633),(680,117659958190103),(688,472950223541218124266982146088),(692,12483698728),(696,56221839806623085169639464),(697,15101255840),(702,1040432680737505320),(707,3813571723129328827618771260309728409155682308),(711,140204578758864),(712,9335020881330796134440),(715,1107991623486570536),(717,9076667382909312073768),(718,609123627862609962203474067496),(719,1148557008570081332),(721,10367493555622657843225),(729,172881056634404904272801227475779668123673),(732,3468379716619109343251),(752,136903559987286),(761,1121479873723170840),(763,314474552710815711071929016361),(776,140202833682592),(780,15436906723),(785,38388006873149807222235168),(788,828762947488784520),(793,6936898554770341732061924385153049),(795,81922609283096),(796,11806479192864413949969),(798,130857387475110),(799,864775247806136384),(800,1204276),(806,1031448572635545640),(807,32946918338680239438708780),(808,1148544913673625776),(810,38387453493357689371549721),(811,1031427681042202664),(816,9150404801462549848161),(822,1013416031312617512),(825,1135037413527748780),(837,1148544913673674942),(856,136903559790678),(875,90719642501172),(891,123159664394264),(899,1116978479695929377),(900,16711606312),(917,14093884498192089202719),(919,314474552489409746191140593681),(920,37782141889190203077427231),(922,1787965337157812228),(926,1842008532686258180),(927,8052809885368284702762095335383058),(929,4021840609816753848364),(931,3449175),(932,3547445),(933,38386604821521011883319304),(934,136905774579814),(937,314466089639638480372145266710),(944,2629943),(945,1121501870532501545),(948,3449113),(950,3514649),(951,3547417),(954,3318043),(955,3350811),(958,3514653),(959,3547421),(962,3514655),(963,3547423),(971,1783483730447679532),(972,124826092304153396034289690),(974,1842030525603495980),(977,11252991316006586122306),(985,3137847),(987,3547447),(989,37783433323410446352719904),(990,2150158270771006118239077379776518),(997,3547457),(999,135254830145559),(1002,3449161),(1005,140204712960188),(1006,14610298737421724516418),(1007,16711360552),(1009,1108012517094465743),(1012,136902150512741),(1013,15237582613719651172374),(1017,3514711),(1020,7416415367633520762920),(1021,16710533160),(1025,14094114868),(1026,1031442522436575284),(1030,3514721),(1033,3416421),(1037,7121298999746991915048),(1038,1794196),(1043,4095636594410358423596),(1047,26296534901074886576562205),(1049,136896043286552),(1050,8449437548705657290792),(1051,51178016225478991900676069276831260692),(1053,29319919505397767626555414),(1054,9076694405056833142919),(1055,37783433282875301464145940),(1058,589386673684719498422297142695471054200836),(1070,11437553318590417354774),(1072,112713431982132),(1075,1135033558256656425),(1078,15101190304),(1080,936859236700463144),(1081,4686022487209253806111),(1084,548888),(1085,1466516),(1088,10330424396301230874632),(1097,136354073264332),(1099,86321931657268),(1102,38388006850631809420754975),(1110,1116993323170717828),(1113,15369609380),(1128,16980590653),(1129,3468379716618840866835),(1130,38387896201692564555038751),(1132,1148557009711014106),(1137,28412966809700322802835487),(1138,114859759342613973703311405),(1141,828753600028483624),(1142,1720444885033271343),(1143,136901546721382),(1147,9076816018191838306356),(1148,127008022913159),(1152,123709957546129),(1153,824242853374230568),(1154,14130777953351474946080),(1156,127008962027560),(1158,93696436884977388666396697),(1159,846777897297674292),(1160,792724803009445925),(1162,135254359744647),(1163,69520023849405603923410984),(1165,1135037963283595461),(1168,81922609938484),(1169,11843381705806361255968),(1170,4612122911576070422557),(1171,74356354326180272301727784),(1172,16711606324),(1174,38388006882169101574660118),(1175,1040457422702567571),(1178,14093884498193162969135),(1179,12986944724889437282336),(1181,96718751479049958212427805),(1184,1148544913942257870),(1191,4990042282019698233650276585496711),(1195,11806353092076257116189),(1196,1148541615004549255),(1203,2039991),(1208,17114833069),(1210,14647043593583743614985),(1212,16711360564),(1214,1026936177788780676),(1217,11363757329598632009769),(1219,136349240836228),(1220,14429659188),(1221,1148524020133707828),(1242,38387195238940657437827097),(1244,138555176222816),(1247,2576175538225075449395465035399212),(1252,1387199398966370324),(1258,208924121587772),(1265,905329640255578152),(1271,118210654576692),(1272,1720444885033271358),(1274,38386973832963681350492182),(1275,28412966809682178847457300),(1276,28412966809682178847457288),(1277,3579060201952221798408),(1280,1108012517094187048),(1281,3383639),(1282,3383607),(1284,18740379584583234373206036),(1285,3416445),(1289,37783433323428041827393568),(1291,14093884496544365289527),(1293,1040455223410835663),(1296,12655038443398636167190),(1297,9150274186628532019249),(1299,2056340),(1300,16980476052),(1302,11437373172956055117855),(1303,17114833132),(1304,8301904131263286157352),(1305,3383679),(1306,8301904132362797785128),(1307,38388006873161902521286687),(1308,16980271292),(1309,115462210887732),(1310,1139511872674177076),(1311,11363757328498918924313),(1313,12618009843414641926169),(1314,101715093749800),(1315,16980566252),(1316,17114833084),(1317,828760199582089268),(1318,12987070831176628543513),(1319,15101313225),(1321,140204712665140),(1323,3137889),(1325,84633293776101446645497878),(1327,29319919527919614859722784),(1328,12617996332615759814681),(1330,240188780329896536974230421536),(1331,250083535267882063511752671273),(1332,495228912380657396922425835560),(1334,15237582622516415488022),(1335,14094541001),(1337,14093884498192558989367),(1338,123709689569484),(1339,1022418281489924148),(1340,160950945671151468505186172948),(1341,1112492474402766900),(1343,13758963860),(1344,15101141152),(1347,136349710721076),(1350,262470492037476332793191841836),(1351,16711868600),(1352,103366442246196),(1356,139104999710772),(1357,1761428),(1358,9408695262688423854230),(1360,16979828788),(1361,945889557857517472536567668761),(1362,1148554258851373191),(1364,3416373),(1366,16711688375),(1367,112713432014995),(1370,38388006850631808145678353),(1372,14094147636),(1374,1720444883154198590),(1375,139104194699472),(1376,84122438541352),(1377,17114800312),(1381,11806488200064071442464),(1385,1148541614467678398),(1388,1035953273653952553),(1391,135254830145686),(1393,11437553318590417354790),(1394,1855518784765788192),(1398,16980222153),(1399,855785096552194183),(1400,8449401510561984184360),(1402,112713431982120),(1404,38387896201690914952200230),(1409,1387141674270367780),(1411,136352864460901),(1413,4095636594410358448172),(1414,684616968187600920),(1416,9224480046622017282231),(1417,2810167),(1418,1135032464383246447),(1419,1035942826683719814),(1420,1711437685778513980),(1423,37782510923156367232720925),(1429,37783433305411993916112928),(1430,15973613741),(1431,29319919527919614054105110),(1432,2040039),(1434,1135037963283595468),(1436,37783433354935644885319712),(1437,38388006945207401125904416),(1439,28412966809694825110355993),(1442,9150584977888808198276),(1446,11437373174605322559519),(1447,68916520251368111275745332),(1448,123709957578897),(1449,37782658519626953905217568),(1452,15237582613718174720022),(1453,1859732),(1454,1022613434336321741398120587289),(1456,314463066328920223972717699092),(1459,1026935627428962436),(1460,26296534901072136656592904),(1461,8215069157966257656968425051930630),(1462,11437274089914821238809),(1463,1148557009711120574),(1464,100061396803607),(1468,1720341),(1474,15237402456538739040278),(1475,8781681617762845589669),(1476,19647258394216945212899336),(1478,10330505466592283009046),(1479,38388006873149807557795872),(1483,15790975927630359339028),(1484,15369183365),(1487,1126035161940942995),(1488,38387453493361538668937248),(1491,136347965382711),(1492,314470321470415540720478142508),(1493,26296424243129542303227924),(1503,139650863194285),(1504,117657945956485),(1507,1108009218089869510),(1508,118210789040275),(1510,1117010917370028164),(1515,9076694401758298259591),(1517,15053034108739421585474),(1518,8301904114219379490868),(1519,232759023920552554471440326663),(1522,140202833731744),(1524,26296424243129542303277076),(1529,2040023),(1534,1873567272162672702),(1536,118210989957172),(1538,130302598029444),(1543,125906430500916),(1544,1121496923536334900),(1546,1031425481684066356),(1547,609137833626438655983547187375),(1551,314474552120375782775898505247),(1554,38388006850641155605127193),(1555,139104798384285),(1557,17114800311),(1558,38386973832971928358608918),(1560,15100272673),(1562,136900204765236),(1566,1040455222470705287),(1567,14093884498192089227295),(1568,9297978754048064987190),(1569,38388006850631809420746777),(1570,9298194926832661831741),(1571,9298059818841827450941),(1572,6789122479187865673780),(1574,11437373174605322436639),(1576,17114603727),(1577,38388006895682650913603616),(1578,26296534923593984560586772),(1581,76775866172376164510892084),(1584,846777896961876020),(1585,1148557009710866622),(1590,4612122919273859915805),(1592,38388006895683750760792096),(1593,139100570230836),(1598,589329277375936477927898816520),(1602,136354877710377),(1604,12349120564),(1607,62871559003799854209179781),(1613,13023973324872827199510),(1615,1108009218089869447),(1617,14429691956),(1618,262470492148165809933201719312),(1619,112713432015001),(1620,4611978784842451255318),(1621,65803925514002631188525785215066701853),(1622,136354744303719),(1628,11806479192865621934111),(1630,1134989028707237940),(1633,16980082836),(1637,15369609364),(1648,38387896201692564689485856),(1650,1116978477883990077),(1651,136347965202495),(1652,314473645684265489936201023517),(1654,136352864444457),(1657,846777896962039860),(1661,14130777965446639697951),(1662,136354073288905),(1665,55616491349508640773226512),(1668,13154541620),(1669,1761301),(1671,29319919527907518755242016),(1674,631424986976031819071848169606),(1676,12987070831177568362525),(1678,7121289990348714778769),(1684,2535541380471338592508879848054809),(1685,309517653216830649460676886550),(1686,1148524020133584948),(1688,138546787024920),(1690,1035933474190000169),(1691,1035953271506206761),(1693,38386973832963681350451225),(1694,136905708019764),(1696,11474167580812160262173),(1697,38387896273767753061204000),(1698,125909249400884),(1702,17114833101),(1704,2089209),(1706,1139547607807819828),(1709,1067478469435760772),(1711,10330505479785952755729),(1714,12986944720490987782175),(1719,12986944728737324933137),(1722,14698094644),(1724,138548733771828),(1725,16980590821),(1727,8781614059370522738822),(1729,127008962699471),(1731,11843381700307326525471),(1736,15101075601),(1739,828750302635262087),(1740,309514329740850458243520241686),(1741,309514329740872988338164072470),(1742,127008962355252),(1743,12986944724889504325663),(1744,129757876101284),(1746,9408879935014238273736),(1747,123708548587673),(1748,479138177808791629520348145693450481958940),(1751,140203236565127),(1752,1761476),(1754,129757473218736),(1755,309514329740872973494287368224),(1756,3579078225696647258134),(1757,4612122917624860639254),(1759,2251609936497299083896645445173292),(1760,11806208975238779346969),(1762,1720453),(1763,123709957873817),(1764,1035945575529382021),(1765,123708548612232),(1768,10330613566177009647636),(1771,17114833125),(1775,29319845718422571293335581),(1776,11437553313092724842521),(1777,13490167941),(1778,125908712800453),(1781,1108012517094449353),(1782,140204511650014),(1784,4686035998008135917599),(1785,140202833731774),(1786,16711606425),(1787,125908712833230),(1788,819708464871432246),(1789,7896071240446439505981),(1791,139104999710877),(1792,15089999660526313381934),(1795,11806208974138932191257),(1796,1761413),(1797,6936754982421794029713),(1798,16711688345),(1802,139103590695076),(1803,38388006882169101775986713),(1805,2039956),(1806,1035911483957256216),(1811,1212563),(1813,887310291930628229),(1815,16980582588),(1819,4686035998006323879967),(1820,58035265456512438152527895),(1823,8523251547150365376678),(1825,11363757328498919055401),(1827,15237433991081509568534),(1828,140203236311206),(1829,15369781381),(1832,215421213909605466986906886161),(1835,10367462021079417413654),(1838,12986944728737324982289),(1839,1540300897656692758),(1840,1026926275069550656),(1842,4612235510914549817373),(1845,3579060206902842753046),(1846,15385147558008749203492),(1850,139104932888776),(1853,140204712976574),(1854,4686022490505305563183),(1858,3925366737142386083887481578132847604015636511),(1859,48663950005250511327371284),(1861,9408974511706863960236),(1862,828750302635261975),(1865,1540282755445891091),(1866,123708548587677),(1871,123709957972128),(1872,139652338819167),(1873,1143967638042107934),(1875,11437553330685045162015),(1876,1010196854899879905402200621122),(1877,10330469445491778330632),(1879,1585320401457225760),(1881,136905774383158),(1891,13490135173),(1893,569521637376446581826372837572),(1894,15237433991081509568537),(1897,314465182133594508309005803540),(1898,103367843486942513972305945),(1900,450657327019078901515644575798),(1908,10537312308),(1912,124826276812127629019258942),(1915,1387177408666705956),(1922,14905541226988472623148),(1925,15237447501881062907935),(1927,869283245211238428),(1928,55617340012335922936791142),(1929,93091014645392451370721300),(1931,1148541614467727495),(1933,140203236565190),(1934,123708548292761),(1937,14610298723676822274079),(1939,4685909879623765975069),(1944,123708951240857),(1945,1144036915261587604),(1946,314473646274561299195126587417),(1950,4686035998006323896349),(1951,314474552489441271389002047513),(1952,725163654659670032),(1954,239478005721006349672821270983615739864671376789094404),(1960,1013398437112283152),(1971,15100805265),(1973,1116984526607818884),(1975,1148554259522642124),(1980,77077507466587350813245574),(1983,15101173920),(1985,10330568530181138620436),(1990,16980418724),(1992,72240992360238507778736264),(1995,16980385952),(2003,136354743263273),(2004,1253523),(2005,1117022463114641508),(2011,140201692618897),(2012,124825391327875843876003871),(2014,702645111263600673),(2015,38386863053418398359117856),(2018,63473212966837899587181743815665393708),(2019,314467903397401870129397424169),(2021,1144040757645844521),(2022,38385793119740276307787796),(2029,1148557008704413871),(2030,1286291),(2047,29319661129369800717606937),(2048,232759023736076107084845989908),(2049,136352864460841),(2053,4685864846376405737503),(2054,84628386433217748785111057),(2055,1117002668414541833),(2056,139650796011693),(2057,28412155085388391460806675),(2059,83568722632727),(2067,693321382779718539340622848025),(2068,62870636662084321626095751),(2069,26296350433634148407255060),(2072,125358420099272),(2075,38386604798997516188327944),(2076,552147553871704218008820039700),(2077,28412966787176825497002004),(2078,16980582629),(2082,2150158270771006118245676664365097),(2083,12986944719391476154397),(2084,936859236566245521),(2086,8523251547150365376647),(2087,69824827285535),(2091,11806208965891655467037),(2093,869299194036617249),(2095,1365185175439622160390),(2099,136902620020800),(2101,2150098845719558013830939430526982),(2102,114362699776135),(2104,12618036868861837647879),(2108,900819987944882217),(2110,136354743509065),(2111,126459138613289),(2113,1720444882952609847),(2114,1013431975908974737),(2119,38388006895683748143300637),(2124,12987070831176427577376),(2130,139103322202327),(2132,16912449632),(2134,1144040757645615145),(2135,26296534923593984359268383),(2137,1144051204818452534),(2138,15828450447202401878048),(2140,38388006895679900658098201),(2142,16980582461),(2144,13154623641),(2148,38388006873149805678551069),(2149,15100747921),(2154,125908510998661),(2158,14352044306644888551455),(2161,139101174472756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c41c282d509e1 0xbda016c3990da2 0x28e423e4031821a 0x2774455804387ae) (w 0x232c71b8f270226 0x16e4ef800d0052 0x7fc2dd8c6d14bd 0x27746eb8cac80df)) (q (w 0x5444e584a900de 0x173c4cc805b0052 0x3446584e112a2 0x161a037c0011352) (w 0x4fc18482391406 0x366c6878db7100e 0x16ec6368d19163e 0x1f62e783e503fe))) (q (q (w 0x25c430c8b110105 0x2dbc00586871bae 0x1bac3668e7b18c6 0x2774040c4e31a9a) (w 0x2544037807d0133 0x27444c288cb09c2 0x26a44cc800d00b6 0x42bc465406f8002)) (q (w 0x1f64d48a4907ae 0x44d487311195 0xccc03e89dd001a 0x344a8800100b6) (w 0x2760f988ca80fb 0x41f203ec00d00fa 0x19147d540a1848e 0xa7402e84d5091a)))) (q (q (q (w 0x1a8437f865b0142 0x1f541a18583063e 0x202c0948a0b1406 0x397441d8809100e) (w 0x3644ee83e70a82 0x272c2548399001a 0x173c4cc805b02a2 0x1f403788ab1196)) (q (w 0x28600089a90052 0x4a445680a51075 0x824046832b02f2 0x12a42e780a110ca) (w 0x5441cc89cb1196 0x44d4899900b6 0x1bc455811700fa 0x8e420b408d8052))) (q (q (w 0x116c1a68e431e46 0x201c3e587491406 0x105a050c3e71022 0x1f745018aa9055a) (w 0x426449b87c10f86 0x173c26580a11d0a 0x13442c140a187ce 0x3a146cf87c11406)) (q (w 0x2a32052c3e70b9e 0x160c1828309094e 0x201c3e58a0308c2 0x2cac2db80a51022) (w 0x28435186a7066a 0x23446585cf0996 0x261406c89dd07ce 0x2664006805b13a2))))) (q (q (q (q (w 0x1bc45580011352 0x1be006809d00fa 0x22b40bf89270061 0x24c0a883991b92) (w 0x16c03e86cd0002 0x162a046c02900de 0x6cc15281c90a2e 0x1d243be86a11086)) (q (w 0x1f0c7898b97107e 0xf9411d8e6d0fda 0x157424c9048813b 0x210c3bf81b48143) (w 0x75405f82a50a86 0x29445680f2814b 0x284118856f068a 0x40c39a8039028a))) (q (q (w 0x139404e80f501f6 0x3c8c86e86010fca 0x255c43288cb0b9e 0x1f0c3c188090c72) (w 0xf942dd8b531cda 0x27444c288ab03fe 0xa426780011352 0x2704046823b001a)) (q (w 0x2044ee806f0936 0x8c2006c05b00fa 0x12dc25f88930332 0x2745ad814a813b) (w 0x191c76389cb115a 0x1f4046849b1382 0x34653811700b6 0xaa006c06f0052)))) (q (q (q (w 0x107202dc9b7148a 0x39451a83c52022 0x26dc01483291462 0x3941168969001a) (w 0x25a400689b70052 0x16e006802900b6 0x183430985071edd 0x26a427088ca80df)) (q (w 0x1f64a8805b0002 0x213c61f806f13bd 0x27744658b4d0f6e 0x22ac10690c11f2e) (w 0xa400089a900fa 0x16c4a8800d136e 0x26dc336802880b7 0xa6a03ec05b001a))) (q (q (w 0xe640bf803104de 0x6442287f4811b 0x23409488ad0516 0x1f0422e83030616) (w 0x10c42ee89cb1de2 0x261404089df037e 0x232c00089a913a2 0xf9410b886503be)) (q (w 0xe64314820d1156 0xa400689b700b6 0x664cc807d12d2 0x26a44ef88eb183d) (w 0xa402d83990002 0x13c2040c8cb12d2 0xc413780810d9a 0x22ac1f281df02fe)))))) (q (q (q (q (q (w 0x16c1cc8629041a 0x25a4014800d136e 0x1e1c05e408180fa 0x307c42785bd0616) (w 0x10c461f85dd146e 0x37cc0a18726811b 0xc7c122829306fa 0x277c3668f6f096a)) (q (w 0x4a4456853f011a 0xf9400c89dd0102 0x85c10688651156 0x27444c2862903be) (w 0x25a41cc80011352 0x26dc02d88cb00fa 0x2b0200cc029001a 0x6601480191f52))) (q (q (w 0x1fe41bf8bbf04b1 0x369c24d803104de 0x16c1cc8e2b02fe 0x26dc01480931b96) (w 0x3de203ec019001a 0x1b341a18927063e 0xe64000802d00fa 0x642ac887100b6)) (q (w 0xb600689b70052 0x372c01684991159 0xa402d80190126 0x430200cc00d136e) (w 0x3644432402d80de 0x2aa43c289830172 0x2fa43d887b50206 0x232c0a3843d145a)))) (q (q (q (w 0x27746e383f30b86 0x26a44e8898501ca 0x344db80190002 0x219202dc8ab0052) (w 0x26a410b88cb1ca2 0x344db80290002 0x288c7e6406f8032 0x6040be80f50062)) (q (w 0x25a414083e500de 0x254400c88ab00b6 0x2c2bc40318052 0x5f41408f7f1e62) (w 0x64018820d022e 0xc6014800d136e 0x27745548a0b0359 0x1bc42e8f970f62))) (q (q (w 0x2744455805b12d2 0x1f6199800d136e 0x8347bf8f310329 0xa040154081822e) (w 0xc4094807d0102 0x344db89510032 0x3dbc6e340318052 0x2192040c2191efe)) (q (w 0x3dfc1868f6f1202 0x44d4806f105e 0x2044b488cb0032 0x1be014800d136e) (w 0x1bc455820d0059 0x26dc014803113be 0x8da016c951001a 0xc630686130bca))))) (q (q (q (q (w 0x1be4cc84230031 0x2061ca832d0065 0x25f2046c1e51139 0xf4416882d91b42) (w 0x184c0c4800b115a 0x2ec3148f7f10da 0xa40168219072a 0xef204ec00d136e)) (q (w 0x3bdc15c8743085e 0x2e646d0823504a6 0x2c644e085b50b7a 0x28cc5548a0b0c96) (w 0x2cec3e087c30cb6 0x25a418681fb0c72 0xa44c28865013a 0x277437083f30032))) (q (q (w 0x26a40068999037e 0x232a04ec9df0002 0x2060408969011a 0x6fc4ee83f3013a) (w 0x44d489df00de 0xb400689b70052 0x3dbc480409d9156 0x28643282171efe)) (q (w 0x314432589411381 0x1bc04e89990032 0x37b2037c00d136e 0x2762f585490b1e) (w 0x5c7ee80750af1 0x8340d284f3000e 0x45c79981172182 0xa4037802d210a)))) (q (q (q (w 0x344db855f0002 0x219455a88ca800f 0x8347cb89dd1352 0x1bc1fd89690002) (w 0x277c00689b70032 0x1e003802d0052 0x3a7c44984430845 0x3dfc7b7401797ca)) (q (w 0x1c4cc8019002e 0x344db806f041a 0x3efc53340078052 0x27041f2830d0862) (w 0x64072849b12d2 0x1774003800d136e 0x78c00089a913be 0x5e43288ab1196))) (q (q (w 0x86401d805b12a1 0x5c4ee8ab512d2 0xa400380191196 0x26a44ef800d136e) (w 0xa478e88650002 0x5e003800d136e 0x2544465814700f9 0x20400089a913be)) (q (w 0x27744d488ab07e6 0x26dc00b82171f2e 0x277c0008029001a 0x3d441b8108805b) (w 0xc1464788ad02f6 0x282c22c88e50606 0x213c42487cb0e92 0x25a41f38c3f0862))))))) (q (q (q (q (q (q (w 0x232c039895107f6 0x3e5c4ee86e1005a 0x5c2ad808f042e 0x26a44e8898513be) (w 0xa400380190002 0x184200bc00d136e 0x254441789690432 0x26dc01480011352)) (q (w 0xb600b8007001a 0x344db8a4f000d 0x2a7435e8a6e8077 0x3d40bb8a79083e) (w 0xf940f1823b14fe 0xec7b78089115a 0x8644b4830d005a 0x1c00b88cb0032))) (q (q (w 0xa4455800d136e 0x124c4a08eca8033 0x3dbc2f580191382 0x1c2ac80010076) (w 0x184400689b7002e 0x344db8007002e 0x26dc00b80290142 0x26dc0038f1d001a)) (q (w 0x252a003c029001a 0x3659888330276 0x223a00bcdf51295 0x270a00cc96d1c1a) (w 0x252a014c88d09ba 0x21fa016c9430c92 0x89c4d5403b82be 0x1be6d485fe80b7)))) (q (q (q (w 0x1ce045807f0461 0x21aa03ac32110e9 0x21d203ec8bb1c1a 0x46a040ce0d155a) (w 0x385c1d385d70402 0x22609d83e71886 0x1c00081a912b9 0xf342db86228117)) (q (w 0x17441fe408f840a 0x23c3848944814b 0x1c02d89a512e6 0x29ca047c0010116) (w 0x1f0c424845b1862 0x1b1c4a2842b019e 0x23c4cf86d50d5e 0x22c003805b07ce))) (q (q (w 0x1c00085e10002 0x192424d89908117 0x2cc44d189a1011f 0x191c00080070116) (w 0x1c0458b311346 0xaa4028408b8002 0x2ae6ff88a8814f 0x258c3558eb31ffe)) (q (w 0x2cc402089b1139a 0x482020c08b000e 0x272401040b98276 0x2cfc3fa825b0e92) (w 0xcac46185cd1daa 0x2e402e806d10aa 0x22c02084a92016 0x7e42a890008177))))) (q (q (q (q (w 0x17343558dff1132 0x254c4a3893d0466 0x2ec04580070002 0x80c2e689f88177) (w 0x2f642988a500da 0x17340368203031d 0x22c4af896510b6 0x1aac6ff88cc817f)) (q (w 0x3c405e80bf0466 0x4ec07f80070e12 0x2f604584a92016 0x22ec20783ad1a39) (w 0x2f419588cd1122 0x22c25480072016 0x309c11940bd81fe 0x2f44a9893d1132))) (q (q (w 0x1c38480bb01fe 0x3450440418082 0x282205dcb311296 0x15444fb40bf8276) (w 0x12a405f89471bf2 0x1c04580010176 0x2ac4e640bb883e 0x254c6ff88988157)) (q (w 0x2ec07f80ab017a 0x11e423886ab03be 0x2cc419483ad0466 0x1c02083d70e12) (w 0x28840fc82a68083 0x16241d782630fea 0xccc09d80bd167e 0x259449e85cd0952)))) (q (q (q (w 0x2cc4020895f12c6 0x10600387090116 0x226a055c1a9000d 0xe1c45d40bb9ffe) (w 0x2ec1bd8fb70a6e 0x22c05c806d10b6 0x1bac0038b3112c6 0x2ee3ed8e608173)) (q (w 0x1a7435f85270015 0x1a1c18a83490c32 0x100c6eb8445145e 0x2e407f889b06f6) (w 0x1bac56180bb07ae 0x24f44b68d4d0d82 0x2ac4af896b12c6 0x133c0208b310e12))) (q (q (w 0x18cc7234041800e 0x2e62e68a0314da 0xccc05dc8d1069d 0x25b405c87a516f2) (w 0x24f435586af1c72 0x1c2436a86dd1aa2 0xe5c4af896b12c6 0x1c0458b310082)) (q (w 0x3d45b088ba8083 0x15e449e896d07ae 0x354435586af0e1a 0x1b7436a839b075a) (w 0x1c0458041016e 0x2b605688c68083 0x2f604580071662 0x2eac815841f20b5)))))) (q (q (q (q (q (w 0x11c40fa8f0e817f 0x3061eb83f308f2 0x2e4022883913a9 0x2fc461813b0df2) (w 0x2f4254900b0182 0xca438480f10116 0x1ef2022c007075a 0x39ac4fb8dbb0b6e)) (q (w 0x2dc40f680470902 0x25346fc84a91172 0xeb402289471296 0x3c40458b310652) (w 0x72022c0070e12 0x1d943d287b7109a 0x2e43fa87ed0fe6 0x12a473e813b1daa))) (q (q (w 0x258c4b2893d0b9a 0x1b84598804512be 0x1c38480f10116 0x1c2401b86dc803b) (w 0x1c4c00e839712be 0xeba00ec041000e 0xde45d85cf03da 0x54c581832b1221)) (q (w 0x96c131874910b6 0x1fd402e806d12ea 0x173c52189fb167e 0x12a401b80f91176) (w 0x257c4b18965127a 0x2cc438480f10156 0xde02080070116 0xdc1cb8d5112d9)))) (q (q (q (w 0x22ea00ec007003a 0x1c7201bc4a92016 0x177421e8de10f66 0x29bc59a86751176) (w 0xdc4ad85590936 0x1b1c4b6893d0dc2 0x258c36a8d510d5e 0x10437c801d0156)) (q (w 0x76003808b1662 0x22201bcb790175 0x1abc01b89b9147e 0x2a8c4d986d50d56) (w 0x1edc55487f3109e 0x1c48687b10f6a 0xde0458333003a 0x15e438680f50021))) (q (q (w 0x81436a86ab0d5e 0x4ec19989e11376 0x746a880070116 0x15e2008c037000e) (w 0x1b5407a80418d5e 0x273c4ec89bb01aa 0x4ec59880f1003a 0x1c6a880070116)) (q (w 0x2522008c0370022 0xcdc18a8645057e 0x252c078806b1132 0x1c00e894d1662) (w 0x8201bc08b128e 0xaa418a826b04b2 0x3f741bd80730462 0x5aa010c49b1bc6))))) (q (q (q (q (w 0x226407f813d0272 0x1b544a486ab0042 0x173401b89430936 0x8144a6808b01e2) (w 0xde003801d128e 0xdc022cd5112a9 0xde008800712a6 0x216408788d300c9)) (q (w 0x15e401c805901ea 0x3f7435780730462 0x250c24d86d51bc6 0x22642178425012a) (w 0x17348478f3f0996 0x2cc44a5808b01e2 0xf9c0038205129a 0xdc0038045003a))) (q (q (w 0x2432008c011128e 0x40e201bc3e7098a 0x3d45408a4f03be 0x1c342bc8e7507ae) (w 0x1b5435586af1af6 0x4400380b70116 0x233a01cc08b0276 0x1abc01b8b7918aa)) (q (w 0x1c04586d51aa2 0xde01c801d07ce 0x293c2e18ed31171 0x1c3407a8e7507ae) (w 0x1aac00e85791af6 0x35444aa86d50d5e 0x310c45c4039800e 0xe44dc83e7008b)))) (q (q (q (w 0x17d401b8d5112aa 0x74003808b0022 0x1d92008c0070e12 0x97c5c6810108fe) (w 0x2cc44e3894b001a 0x17340788011000e 0x1924008401d8116 0x26a00ec01d006f)) (q (w 0x1c598801d03da 0x126c4b0401d8022 0xe5c4ad89630c8e 0x440038b31003a) (w 0x258c12b894a803b 0x19240038b311362 0x2b44a540398022 0x22c00e803910ce))) (q (q (w 0x7600880071662 0x7a4023cf6710b1 0x7202cc1df1172 0xecc36e401d806e) (w 0x74035c39700cb 0x760088165000e 0x740b2845500c9 0x292200ec0070022)) (q (w 0x38c46340658456 0x443b387651552 0x2cc44a5808b138e 0x7b4463406d800e) (w 0x194433806d171a 0x258c4e7874d001a 0x7400880071662 0x296a01bc0370116)))))))) (q (q (q (q (q (q (q (w 0x22a403682130062 0x344d883330322 0x5944b189cf1296 0x219c03884cf003a) (w 0x2cc404580370072 0x443248011000e 0x744778006801b 0x4400684550766)) (q (w 0x36008864902ca 0x764ce849b1389 0x44003800d00d5 0x36003896702ca) (w 0x4d4008c5dd13f1 0xde2ab83c68063 0x37cc3428b2d0161 0x196323801c8073))) (q (q (w 0xccc1a7905f1605 0x1b63ef85f280d7 0x6403e84a92016 0x4006803b1066) (w 0x413c4a54089800e 0x22144e788c71bea 0x405c4fa408b9662 0x3401d87df00da)) (q (w 0x254a04ac0070002 0x255204dc8cd209e 0x223c4678df511c6 0x1c04584a9012a) (w 0x3401d80891d42 0x42cc44740898002 0x1c32488328117 0x2ae0448095801a)))) (q (q (q (w 0x2b659886491109 0x45c4e683d71985 0x231c0578e370226 0x340038b31110a) (w 0x44c0218898815f 0x1c6fa88b91e4e 0x22432480ae8087 0x2cc404490ad0156)) (q (w 0x2260038d51000e 0x21da055ce270461 0x1c1cb800d0fbe 0xec2e78ea28173) (w 0x220a05dc001001a 0x1f7c05ec87d0936 0x1aac0108868817f 0x21f444786d5004e))) (q (q (w 0x1c43c87df110e 0x26c4f04021801a 0xec05c836d0042 0x1c00680bf0002) (w 0x86003800d00da 0x524427874900d5 0x9c4fa8a730282 0x21e4443888f017a)) (q (w 0x4006803b0112 0x2e400387df07ce 0x9e04480bb0042 0x17cc71b8df51171) (w 0x2ec01080270116 0x3404480070172 0x273a010c0071aa2 0xec59885cd00ca))))) (q (q (q (q (w 0x9e0038001001a 0x22e00383970ec5 0x26e41986470c7d 0x2e60068007072e) (w 0x1c59880af139d 0x7c468806a815f 0x281436f8aa90f82 0x12bc57c81410f62)) (q (w 0x120c21589f515c6 0xec1998089003a 0x841308001001a 0x22c05c80af0c8e) (w 0x7e0448021004e 0x7c4cd86470051 0x8404580b9015e 0x255200fc089001a))) (q (q (w 0x22c0268df50086 0x22400f83970042 0x37d44a94027800e 0x1c045801f004e) (w 0x223a00fc0210112 0x2cc444288770bee 0x26a013c00d000e 0x1c1cb8027001a)) (q (w 0x2cc404f89ce804f 0x17dc0324029800e 0x9e37c80270052 0x1d200bcb31002d) (w 0x5e00b86471bea 0x1c00f80270116 0x3544010800d0112 0x402c435401f800e)))) (q (q (q (w 0x12a4363888f10ea 0x1f7c44286d51aa2 0x4006803b1662 0x40f473a4021800e) (w 0x133c00389b9004f 0x25432480288087 0x37d443b404d8df2 0x340564065927a)) (q (w 0x3d44023406b800e 0x255445c808d156a 0x1941f3806b1bea 0xec021804d0102) (w 0x7c37b8021000e 0x1c6a88001001a 0x2a0407a8e868043 0x2ff2021c8d10af2))) (q (q (w 0xf9c3708675019e 0x29bc02189b9166a 0x156421586ab0d5e 0x21dc44786d50936) (w 0x3437b87df10fa 0x10e0008007072e 0x22c7cb81771c35 0x3437b89b90dba)) (q (w 0x11e02180070002 0xec00c904f00f9 0x6000800d000e 0x1b5457186af0989) (w 0xf9c1998007003a 0x10c37c802904c2 0x1be400080290c8e 0x8400f8043008e)))))) (q (q (q (q (q (w 0x21d2000c0071aa2 0x4036801712ce 0x6003800d0042 0x29d2003c2690701) (w 0x944118400d8aa6 0x1a2c01c827a802f 0x5b200ccda50a92 0x16dc754401d9a16)) (q (w 0x1e64749818c803f 0x280c2e285650dc6 0x30f424c82308043 0x872014c0731b96) (w 0xf1c308832b155e 0x131c328802909ea 0x2502014c49b0886 0x3d046814039813a))) (q (q (w 0xe9453b8e148087 0x8c2023c001018a 0x1b3c0d784c108f6 0x1960ac838e809b) (w 0x1c3a035c0011311 0x11a036c001082a 0x2662023c001023a 0x25e203ac00112f2)) (q (w 0x93c211407d8002 0x1f45d389510002 0x11e02384dd00ea 0x11c03e8dd713bd) (w 0x46bc806b02be 0x20c00088f6808f 0x360c500864d1bca 0x436786171b3a)))) (q (q (q (w 0x9342b784868103 0x36bc78d86c91212 0xc0411840898002 0xa5414e804b197a) (w 0xe7c0628329181e 0x3054490408b8002 0xcf41c6815d106a 0x1af41b440958002)) (q (w 0x477484151572 0x27600083588137 0x164204fca2700d9 0x89436d40ad8002) (w 0x49c4e640af8002 0x1b1405780b99662 0x1b1405740bb93ba 0x2fe023888b017b))) (q (q (w 0x1f72060cbf31331 0x203455e90470942 0x3dc07e8a330ed2 0x127c3e087c50f92) (w 0x1c3c45583d712ae 0x272c35982e300da 0x10ac33180811c2a 0x3144e88969040a)) (q (w 0x126c060809501e2 0x25442cf89df0002 0x1b60008095017a 0x2fa04ac12521a9) (w 0x2b2036c0bb00da 0x2ec0368001018a 0x1b400789b680db 0x108a007c0bb017a))))) (q (q (q (q (w 0x126c4cc80bb013a 0x3e32007cbf3001e 0x1b64ee8001018a 0x2760008ee9013d) (w 0x41ac78286e919c1 0x2b2c0b98b6b0f2e 0x20443e5876f20ae 0x12041da85b91956)) (q (w 0x1c44c289d10b9a 0x3f6c4e5409f840a 0x277c3ed80cd0c92 0x198c04e88ab013e) (w 0x222c000849b1332 0x277400789a9008e 0x2afa036c06d12d2 0xd846f285490d12))) (q (q (w 0x35ec1f786b50dda 0x277403689b70cc6 0x126c02b406d8002 0x32f202bc9dd00da) (w 0x195c41a859d04de 0x89406286c7067a 0x1b04057406d8002 0x2cc44e689b513c2)) (q (w 0x22c4b5409f9372 0x16c0368953013e 0x15c023888d001e 0x3c05c8056801f) (w 0x11e00087fa801f 0x386c36e835d1c5d 0x40f402b406d8002 0x2624445400f801e)))) (q (q (q (w 0x29a202bc0010076 0xa54028829d0436 0x2041948573181e 0xe7c035849b018a) (w 0x351420d40518002 0xd9c19f8001022a 0x4741d28a7706d6 0x22e062800f0df2)) (q (w 0x2c3204fc88b0002 0x15c04f800101de 0x24bc0268de4813f 0x27bc2b581af0462) (w 0x13740018001100a 0x222c5d3809f02be 0x4077808a8007 0x22e700801e809b))) (q (q (w 0x27e00089890075 0x32e449b904508bd 0x36ec3e088071d5e 0xfe478585cf03e6) (w 0x51c2c0836d01e2 0x7bc05040ad8852 0x28600080ef12d2 0x313413080191395)) (q (w 0x160405087c1140a 0x25a405689df0852 0x13744e8899901de 0x27c4658001001e) (w 0xe4458003009a 0x1361a0811106cd 0x27e000839f0a25 0xcba04ac0010129))))))) (q (q (q (q (q (q (w 0x28655e845b2132 0x148a056c2af0005 0x126c001899909a6 0x8140568170815f) (w 0x2be0578003015b 0x1f2440889350141 0x1d943b6876f1466 0x10ac05786e1014a)) (q (w 0x27441b680f1040a 0x272c24d80031332 0x2864db800f0102 0x2844b4809f0cc1) (w 0x3144db836d001e 0x1b2c3e7409f8002 0x406288b30146 0x261c02a894e8143))) (q (q (w 0x41c0098af101b6 0x6c02e8063201e 0xdb4078817102da 0x15ac24d89990006) (w 0x3ba41ff85690102 0x4e00080c51156 0x139c6b282630565 0xdb40788b6d1c0e)) (q (w 0x204446582052132 0x1db43b78a050f92 0x28465480130eca 0x272c24d899913a2) (w 0x22cc05186cb0102 0xc102800f018a 0x35045b640138002 0xc12d88cb00ab)))) (q (q (q (w 0x2bc2031c00f07da 0x402e900f0656 0x4c03180ad0143 0x1d0a031c0030936) (w 0x255c84c8421084e 0x282c3e488110e0a 0x1d9c3b6876f07d6 0x4c2dd83ed00c6)) (q (w 0x2664007861b040a 0x4da009c49b0006 0x25a41cf8329014e 0x277c36580a30026) (w 0xdb44598081013e 0x4e00089b7018a 0x189432d80e70e09 0x4a40998adf0d5a))) (q (q (w 0x17d41b680f1001e 0xb14164802480c7 0x1cf4050848d01ea 0x9946d8857901ba) (w 0x16d42de8bdb04b6 0x18c5c78d2b06ea 0x28145198a0b025a 0x19e43e087c30f8e)) (q (w 0x3cd422d8ce10cee 0x3c430d86e10856 0xeac2b5849b13a2 0x59438380c51166) (w 0x1444b483ed0006 0x328c455800f06da 0x26a404089cb0026 0x11041e540258002))))) (q (q (q (q (w 0x3c5c0d18987162e 0x944ef8ad30d96 0x31445980810756 0x4c04a856b0936) (w 0x41a009c0011352 0x40ec809848100d2 0xdb407885cf13f6 0x26644658001040a)) (q (w 0xb043824025936e 0x20243e58a0b1e8a 0x3dc52689251022 0x5c400d8dd109a6) (w 0x814654836d01e2 0x1461f685bb0276 0x204438290990c9d 0x1d9c3b783eb1416))) (q (q (w 0x942dd83ed00a2 0x186c04489cb0952 0x16044e8836d01e2 0x36ec85c89df08aa) (w 0x4ec102800f1cd6 0x126c4cc80030026 0x40264025936e 0xa747b58294809b)) (q (w 0xe7c0268329181e 0x1464b48001018a 0x395c6af4025804a 0x2d4446588650852) (w 0x26645d389df1ede 0x2e1457240638276 0x20621488ca80d3 0x4ec0318ce500d1)))) (q (q (q (w 0x2664254816503d6 0xc24d8013001e 0x9406288b30102 0xe424b40638002) (w 0x9400980631396 0x126c801801380a2 0x272c40e83ba804b 0x22ac0008ee9004a)) (q (w 0x1bc42f6872c8073 0x1b3c1dd867f04f6 0x18e1b6866080a3 0x26a401c800f034a) (w 0xe402889de8073 0x4c1b680251396 0xa3c5e340399352 0x286c6fb8579193e))) (q (q (w 0x26dc01289cb0d9e 0x44d4856b0072 0x34241788b86804b 0x1f8c2438d15009a) (w 0x36bc78d827b052e 0x2e9c4ef81570d92 0xdb46ce86811c96 0x4c32489cb0c2e)) (q (w 0x332c40e83c71332 0x59401285810bea 0x4774849b0006 0x1c481b88ca8073) (w 0x26dc2c0801913be 0x9432489cb0072 0x126c4cc80130006 0x16a434083c68033)))))) (q (q (q (q (q (w 0xcb42af8b510d3a 0x84c5ee81c70166 0x392c00c8969080e 0x19244e586171b3a) (w 0x332c24d89990026 0x47748039136e 0xe65d380248033 0x10f42ee85a31101)) (q (w 0xa3c1638d1480a3 0x36bc78d827b052e 0xe44ef81570d92 0x272c2c0816506da) (w 0x4c00180250c92 0x400c849b1332 0x1b4c08e80648007 0x12c11840138002))) (q (q (w 0x6614e8295181e 0xa5414c82cd15dd 0x96000826f071a 0x31402683290031) (w 0x944c340198002 0xe3432b804d182a 0xc4a8833d018a 0x175446a40258002)) (q (w 0x1ddc0c98e008073 0x16dc2d8801f07ba 0x175421888730072 0x77c01840398dc2) (w 0xc600080a91196 0x126c4cc86490049 0xc4a8824f1396 0x965f980038002)))) (q (q (q (w 0x12e00087fb0005 0xc598808f1345 0x10a012c0250096 0x3f1c753887d0752) (w 0x24b2021c00104c2 0x218c1d482091d1a 0x6947748043110a 0x1734397842b1662)) (q (w 0x40cf884f0f6e 0x3f1c79e88a08087 0x22a4622893a80cb 0x213c3e5804300ca) (w 0x10e59886f9033e 0x21f2032c0011571 0x2cc44bc88850c92 0x1abc03240698002))) (q (q (w 0x22600186d50103 0x1924047d04f118d 0xdd43b08dc0812b 0x192413088a1188e) (w 0xc24585409f8276 0x2e244968ca90a42 0x311403881f71e6a 0x22404f89971152)) (q (w 0x9437c80690276 0x3c370804b1662 0x3e001849b0856 0x3c24d8d51012d) (w 0x3e0018b310096 0x252c025849b20f1 0x3e0018b31001e 0x258c69e808f0e99))))) (q (q (q (q (w 0x126c02590670c92 0x9400780031662 0x192483340258002 0x2cc44a5849b0032) (w 0x94001893d0746 0xa007c001001e 0xe000800f1252 0x3e1188087122d)) (q (w 0x9ac06684bd0105 0x1ec14e8299147a 0x9b406640198002 0x3c04381190532) (w 0x408580190462 0x365c6248230801f 0x6600088970412 0x9603c80850461))) (q (q (w 0xd9a025c00106c5 0x41b240698002 0x22600083d4810b 0xda2047c0010809) (w 0x41b540978002 0x2860008ee8813f 0xd72051c0010221 0x409240a58002)) (q (w 0x2b6000835e814f 0xcfa057c0010679 0x487140b38002 0x2ee00088028173) (w 0x243a05fc001150d 0x44c540c18002 0x2a600080a8818b 0x332063c0011495)))) (q (q (q (w 0x416340cb8002 0x33e0008b4e819b 0x28ea068c0010c81 0x452940d58002) (w 0x36e000810681b3 0x53a06ec001050d 0x463040e18002 0x39e000819681c7)) (q (w 0x2a62075c0011945 0x460040ed8002 0x3e60008c1081e7 0x30d207dc0010825) (w 0x455040fd8002 0x4060008d5481ff 0x29ea081c00118b5 0x41f741058002))) (q (q (w 0x4260008cf2820f 0x34b2085c0011521 0x41c4410d8002 0x4460008636821f) (w 0x130a089c0011a61 0x414841158002 0x46e00086d6822f 0x2182090c00105cd)) (q (w 0x424741258002 0x4a60008c72824f 0x472095c0011ae9 0x41c8411d8002) (w 0x4be00083a8825b 0x101a098c0011911 0x411241378002 0x3be00080ee8273))))))))) (q (q (q (q (q (q (q (q (w 0xe7a09ec0010749 0x4124413f8002 0x50e00084888283 0x90a0a2c0010719) (w 0x408c41498002 0x52e000881a8233 0xf0a0a6c0010a11 0x4298414f8002)) (q (w 0x54e000857082a3 0x5720abc0010b2d 0x42cd41598002 0x58e000890282bb) (w 0x1caa000c001023d 0x64432411f99f6 0x5ae05980828033 0x222a0b7c07510f9))) (q (q (w 0x2fcc4e5417397e6 0x5de35889a882eb 0xe66f885bb0071 0xde069854d006d) (w 0x720bccdeb078d 0x4cc2ea8b590eca 0x26a410289511196 0x764db805712d2)) (q (w 0x38e08580e30461 0x5ee05180a70461 0x5f6053814100d1 0x2f3411880a3021d) (w 0x3740a2815902fa 0x2bc36980131116 0x26a40018713003a 0x28c0ad810e8027)))) (q (q (q (w 0x5140ac817d0462 0x26da00ec6d3015e 0x3240b840138026 0x1f043b2860308be) (w 0x8142158b591936 0x180c52b90828147 0x2e4194814a8193 0x27e0a0809e821f)) (q (w 0x44608581110462 0x1b4c0ac815d01c5 0x27a071c13f015e 0x27e0858231014e) (w 0x18a01ac03504a9 0x18e4ee89b701d6 0x37403180e312a1 0x3bc44589a9136e))) (q (q (w 0x26a2031c0030026 0x301401b40a781d6 0x3b438882fd0dda 0x27c002807706b6) (w 0x43c194813f0172 0x4fc0778115043e 0x374053801300c6 0x4c07789b71116)) (q (w 0x18e05e80138006 0x4c09c80810db5 0x2c6485a884080ef 0x228c7de8dfb0b76) (w 0x18c4ae805b02be 0x16e009871300ee 0x16c00980bd133d 0x268400981770fd2))))) (q (q (q (q (w 0x220a02dc00300c6 0x4bc06e80639c3a 0xc02d80131662 0x2cc456c8013151e) (w 0x4e001805b0026 0x16c0af80dd10fd 0x4e0018013133e 0x222a02dc0031381)) (q (w 0x12e41184077827a 0x21c405d80d10016 0x2c1c005caf51d8e 0x51c4b48c2d0a6e) (w 0x222c02d80131196 0x2e629783c68103 0x24c57a8cfd09be 0x81c00c40bd8006))) (q (q (w 0x207405e899901a2 0x16ec2454019823a 0x213440680191156 0x26d44b44019833e) (w 0x422040c0130102 0x53c06580830166 0x145426440838afa 0x1a0c185863d104e)) (q (w 0x2e8453282df04da 0x15041eb80cb0192 0x24c43281111332 0x10ac041854500f6) (w 0x22ac4b489cb03fe 0x2042e685810252 0x222c001801300ee 0x5ac07040818226)))) (q (q (q (w 0x25a2059c57d029e 0x1be400985cd0032 0x6603b80811116 0x3abc72f851b0f45) (w 0x326c51086030622 0x1d4c05182bd05ca 0x34ec32a842b040a 0x3c42e689d112d2)) (q (w 0x4c00c813b06da 0x47408b85788033 0x2544445816302aa 0x32c04f40818032) (w 0x28e0a2826904de 0xc5414d80d100e5 0x27045838073820e 0xc4a880a3028a))) (q (q (w 0x12419580d6817b 0x35bc0b08865009e 0x14dc039899901a2 0xe1440382210c06) (w 0x2f44e586d1030e 0x2bc0a281290146 0x25a44ee8951040a 0x59400c85cd0b02)) (q (w 0x46a027c0130102 0x2bc034829b00fe 0x20618a8269028a 0x1abc6ad8b67182d) (w 0xc5404085790afe 0x2bc0be80a101c2 0x39944558003028a 0x13c370896912a2)))))) (q (q (q (q (q (w 0x11c00985cd0032 0x25ac4da89cc8033 0x26c3358254809f 0x2060018de3013a) (w 0x1ae42b6849102f1 0x104051c0bb0afe 0x270432389cb0083 0x19ac01a40bb8006)) (q (w 0xc04e809b0afe 0x270405d8cec806b 0x644458003017e 0x1bc39f87dc8137) (w 0x343a037c2051d5e 0x173418483e90b66 0x10943cb409d840a 0x1ba467440bb885e))) (q (q (w 0x203455e806e817b 0x1f244918a330ed2 0x1e5c56587c10f8a 0x8142e685b9017a) (w 0xed404e80bb013a 0x1be4e889850b9a 0x1bc45580a10069 0x26c4b4801313ba)) (q (w 0x8c30e40358032 0x1cd42c180670d4a 0x3a4c3018517046a 0x2a3404b879700c2) (w 0x1dbc4098747101a 0x16c41eb83dd0df6 0x213c424884b109a 0x284c4f88c7119c2)))) (q (q (q (w 0x1b8410287bb0b9a 0x17fc01088068047 0x862e68ba9137e 0x27444c28ce70045) (w 0x28485c8951015e 0x17344e08e651156 0x8e00184cf0dc2 0x33b2033c90511d9)) (q (w 0x8144e080670046 0x25a400180130b9a 0x8e01a80190136 0xd6001807d1105) (w 0x1c32037c0c704a9 0x1f470e409b814a 0x8c00c8b31006a 0x13c85e875280fb))) (q (q (w 0x15e2027cb310276 0x1b44a9409b8136 0xb2027c967009e 0x1f204ecb3112ce) (w 0x13e0118013009e 0x8c027810112d5 0x4bc08286da809f 0xb4406a825480fb)) (q (w 0x1b6c07e807d0d5e 0x1f6001811d025e 0x640018b3100c6 0x10c00940638046) (w 0x8c00c8063013a 0x22c6704043809e 0x350a031c6e118e2 0x1e743ba801f0042))))) (q (q (q (q (w 0xe403184251e0a 0x284c3dd83c70a2a 0x6940508a7f103a 0x3b644a4894d1296) (w 0x19c85c86e101e2 0x259c00185cd040a 0xb200fc0131662 0x19244544021a172)) (q (w 0x1b842e68e651142 0x40c5e08254805b 0xb405080f9018e 0x8405786c7025a) (w 0x1c4c0218165003e 0x2cc400c80130b02 0x34dc001804f0046 0xc0118b310032))) (q (q (w 0x254409089dc8033 0x7e0098019174e 0x36fa010c0ef1115 0x350c59783bf07ea) (w 0x36e46cd8a1318e2 0x1b842e681f90b76 0xb65d380128047 0x4d41df83f505d9)) (q (w 0x8c6298d4318e2 0x49c45581f90b76 0x26144e889c112a2 0x7c370802d0042) (w 0x4c00c84550b9a 0x2540d4401f8006 0x7c00983971662 0x14c75940138032)))) (q (q (q (w 0xe5c00182330d8e 0xc32489bc8043 0xe5c59880210c96 0x4e00c801f0026) (w 0x6636e86470271 0x26dc59889b1135e 0x16a009c0030026 0x7e00189c300da)) (q (w 0xc4d08bf31381 0x8e00a80128043 0x11c130811f1189 0xc2158b31137a) (w 0xc00f80211382 0x7c4b38948803f 0x6a200fc0031382 0xc59889bd0c92))) (q (q (w 0x270400f8961072e 0x4f4015401f8006 0xec03581728043 0x23c808814a805b) (w 0x2f2435c80168073 0x156400484bb092a 0x4dc12582b68013 0x5e194813f0426)) (q (w 0xda01dc17b01d1 0x291c48a80c30636 0x356c287817b043a 0x2a6c2b990310196) (w 0x15ac27c8e091b62 0x25a201bc003214a 0x6f401b40438202 0x115400a85f52152))))))) (q (q (q (q (q (q (w 0x39201bc01302ca 0xb401b804317e6 0xde00985f52152 0x42a401b82271351) (w 0x6aa01bc0130bea 0x16f42da865f05d2 0x2ce402a8f3519c2 0x170c519871c8087)) (q (w 0x1a6c30487650cea 0x3d46ad8b6702d2 0x15ac6d885790262 0x272a027c0030026) (w 0x2d1447c85c31f8a 0x15ac2bc8dc502f6 0x16d432f87c11466 0x432459c845b0b7a))) (q (q (w 0x2614370843107da 0x4324654804280a7 0x4cc0f086e107da 0x403c0274043887a) (w 0x19140ba81510436 0xca409f80231332 0x4cc0f086e10df2 0x25440218969087a)) (q (w 0x27444c288ab1196 0x8e00984330026 0x191c4cc800902e9 0x14c4b480e30c96) (w 0x4c46581e10046 0xdc01680eb1156 0x5da004cbf3003e 0x7c00489a90032)))) (q (q (q (w 0x661f6808c8013 0x4c46ad85590015 0x47409e857f1452 0x6408940238006) (w 0xac45588cb0046 0x3bc4b4813d0026 0x3e4200cc0091116 0x1403f821d180a)) (q (w 0xec5408db50d3a 0x3fc4cc83150ab2 0x254409f846b020e 0x22015c003028a) (w 0xde4a8802d974e 0x9ac0394043828a 0xf6a027c1070076 0x12043e0876516d6))) (q (q (w 0x4d421887eb0b72 0x13c4cc88cb0bba 0x3fc16f88ab0e0e 0x42a40728969020e) (w 0x27440b280130bea 0x2844554053930a 0x59c1eb83ed010a 0x14c0168951015e)) (q (w 0xb600480190086 0x1a7c33984ed149d 0xc00987130ab2 0x11e417e845280ab) (w 0x403c10d839d08ee 0xe402a805100ba 0x1be42c0871306da 0x22ac465832900a6))))) (q (q (q (q (w 0x27a00bc013002e 0xca44f18055011e 0x403c25480308073 0x1b444e580391332) (w 0x5c4a8803302ae 0x1be401689690652 0x4c00c804300a6 0x95200bc0090b02)) (q (w 0x71c000809705a6 0x2542000c0030142 0x50c21881ef1b0e 0x4c86588cb10ca) (w 0x2444580ef12d2 0x1af40004019802e 0x84c09b8e95019e 0x9481440018006))) (q (q (w 0x1410e831b016a 0x184c08380fb01a2 0x162ac8aed0076 0x144ee83ed1885) (w 0x158c61240059156 0x14040806513ba 0x4c2558765204e 0x25a4465813502ca)) (q (w 0xc0378068800b 0x8c48268c84804b 0x22405780d10262 0x1b8458a871c805b) (w 0x156451980e513ba 0x280c2c2856314de 0x86c432846d0eca 0x1409a85dd0152)))) (q (q (q (w 0x640098037002e 0xc600180091196 0x7c018841f0059 0x6400b8037000a) (w 0x5c00f8ced0012 0x387200bc047000b 0x14598801f00fa 0x192c0b74019802e)) (q (w 0x6600b801f0032 0x213c4548c450561 0xb62158a170c8e 0x19d40168c410089) (w 0x26c05b8b350dc2 0x1aac357806514de 0x7c36e85590daa 0x6400b8b310012))) (q (q (w 0xb60018013000a 0x265c130811f117d 0x4c01380b71662 0x9e59880950856) (w 0x1c4254874b1171 0xb401389431296 0x5c0028b310012 0xe5c69a40278032)) (q (w 0x5c598801f099e 0x231a00fc005004e 0x258c00088a900a2 0x1c459880130c92) (w 0x2dc400888b88003 0x402c894b0952 0x2400f906700e2 0x5c00980051662)))))) (q (q (q (q (q (w 0x144b380270032 0x49405c88708003 0x1600185590256 0x2a004c13900ed) (w 0x24c0c182230aba 0x2fc0118129160e 0x16c22a888b027a 0x21ec08440118226)) (q (w 0x12144d44013827a 0x6c200bc00113be 0xc1c785903b0f82 0x13a00cc4290b9e) (w 0x22ac00c89b70056 0x16040b280ff1196 0x404c00d80da803f 0x64785903b0eca))) (q (q (w 0x66102813b0b9e 0x444a8801f13b9 0x4602d8b07002e 0x15ac552817b0af1) (w 0x5e00089df1352 0x1a7c29a851101a5 0x244017832b1236 0x7e0018559043a)) (q (w 0x8e1f682051a51 0x5e02d8017160d 0x20741e385470015 0x2e44580a1194e) (w 0x22ac2dd8c6d1bbd 0x5c00885cf0016 0x26da005c8cb12a2 0x4437c800b000a)))) (q (q (q (w 0x1602d8b071116 0x8c453f8959149d 0x2e6f18fdd0142 0x7c7b7849120d9) (w 0x11542ac8a4f0c22 0x437c89df0016 0x41c45898c4c803f 0x232c00c85cf04ca)) (q (w 0x277c078800b136e 0x400b8951000a 0x8c00f89b6802f 0x5c45581651196) (w 0x2c1c4a880050022 0x3345cf400580b6 0x113c00340118462 0x1e3668145015e))) (q (q (w 0x46366817b0021 0x2c40a485610181 0x9bc1c283810092 0x2bc0be80e10022) (w 0x277c00386cd028a 0x11543168619000a 0x2aa002c0030002 0x1e059808700f6)) (q (w 0x29c45580231195 0xe844ee805712a2 0x26a429589b70cfe 0x400289cb13be) (w 0x277c36480a28023 0x5e000888b023a 0x222c08e8009000d 0x3922003c0051396))))) (q (q (q (q (w 0x1ec144828d1afe 0x3e33f8083001e 0x173c0078d9913b9 0x22ac0ff88cb028e) (w 0x25444ef8017000e 0x442c080051396 0x1e000888b0012 0x173c00c8bdf18f9)) (q (w 0x19fc46582050852 0x277c00289cb01e2 0x4008800712a2 0x1d945ef8eaa800f) (w 0x3e2e780191e16 0x3439284410025 0x4ac08e86c90cfe 0x222c010811d019a))) (q (q (w 0x272c4ef84550012 0x400389b7000a 0xcac8078b688013 0x232c34e80290606) (w 0x19fc221800d11b2 0x144e586c912a2 0x1c4db801113be 0x1e000800902ca)) (q (w 0x55404385610231 0x1242b04009828a 0x2bc026804b0462 0x2400e8bc1028a) (w 0x3c4471f80b10292 0x5144ef89cb04e2 0x11540028007015e 0x277a002c0470002)))) (q (q (q (w 0x53c01e40078002 0x53404f814b00fe 0x25a44cc813f0652 0x43a004c007000a) (w 0xc83e400d81ce 0x5240a9809e8023 0x272c74582ab011e 0x4fc194800d0022)) (q (w 0xc003800512d2 0x277a002c0470012 0x4447899d00fa 0xd44e04007800a) (w 0x191c00240098006 0x272c08e8040801b 0x24006888b00ea 0x92003c0071aa2))) (q (q (w 0x1946f182970d7a 0x260028e950142 0x27144ef8b311f95 0x60018001000a) (w 0x36002800301b9 0x3544078800f1195 0x3e0038001001a 0x83c1968e0b09dd)) (q (w 0x4dc050900d10ca 0x11944e54011800a 0x3ee4530801384b6 0x443b28a031d9a) (w 0x146a882c31196 0x25a406c89dc8023 0x32140018e8a802f 0x144e086f90572)))))))) (q (q (q (q (q (w 0x191c25940198006 0x1fcc4068a610bfa 0x173c00c833b0f6a 0xcb4003813b13a2) (w 0xc00289c110ca 0x1f4c00b85bb1196 0x5b407b873f0e7a 0x4ec80680610036)) (q (w 0x25a400888ab03f2 0x1400380011aa2 0x3ee40098a428023 0x1450185cf0792) (w 0x3c00887651196 0x3544003800d01e2 0x46a889510002 0x3e6a889b6801b))) (q (q (w 0x262006c001001a 0x147465240119aa2 0x1e1c40381d51b3e 0x10443fa8a030b6e) (w 0x4d41028dbb0b0a 0xc00280dd0b9e 0x6c06d856701be 0x814030846d1f06)) (q (w 0x35444c289d10022 0x1c06e81350002 0x48a009c003000a 0x367c2738eaf0a2e) (w 0x1f244088a431972 0x1d943b6876f1406 0x37410285cf0026 0x26144e88011000e)))) (q (q (q (w 0xc00280011aa2 0x46a881a51196 0x4d42e78d9a8027 0x22ac2dd83ed1196) (w 0x3741028d510026 0x140008011000e 0x2f02008c00d0006 0x4340bd802501e6)) (q (w 0x35444b48089018a 0x3a009c005015e 0x59400680130022 0x2662006c001000e) (w 0x34007c0011aa2 0x4600a89a8801b 0x2d7200acd5100bd 0x3e0c03c8765187a))) (q (q (w 0x10a400a80f502f6 0x444a888cb043a 0x5946a886110012 0x11540068001000e) (w 0x131c6424009800a 0x246a889c112d2 0xc002800d0002 0x46615805e8013)) (q (w 0x142a00ac491007d 0x2b47b78721064a 0x293c22680b1014a 0x5426d883d17ae) (w 0x874008817b00f2 0x1c0b286110016 0x2461586cd015e 0x4c22a800d0002))))) (q (w 0x400381650012 0x41fc0024001801e 0x12003cb310006 0x400380031f4e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h110 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,Z794,Z1533,(R Z2459 u64 64)⟩,⟨⟨Z178,Z3931,Z178,Z178⟩,Z989,(R u37 (R u1 Z1677 1) 37),(R u120 Z2838 120)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,(R u85 Z1171 85),(R u37 Z1909 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z616 u108 108),Z4090,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1389,Z2170,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z826 u79 79),Z1554,Z2586⟩,⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1046 21),(R u106 Z1758 106),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z503 106),Z4033,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1222,(R u37 Z1972 37),Z3257⟩,⟨⟨(R Z669 u69 69),Z4125,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1432,(R u37 Z2285 37),Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,Z906,Z1574,(R Z2645 u116 116)⟩,⟨⟨(R Z323 u5 5),(R Z3971 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),Z1808,(R u121 Z3026 121)⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,(R u121 Z1271 121),Z2029,Z3331⟩,⟨⟨(R Z720 u110 110),(R Z4145 u60 60),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u21 Z1461 21),(R Z2354 u42 42),Z3614⟩⟩,⟨⟨⟨Z149,Z3910,Z149,Z149⟩,Z945,(R (R Z1632 u28 28) u64 64),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z417 1),Z3991,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1131 21),(R (R Z1870 u108 108) u116 116),(R u57 Z3106 57)⟩,⟨⟨(R Z560 u79 79),Z4071,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1331,Z2059,Z3424⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,Z1510,Z2404,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,Z814,Z1539,(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨Z182,Z3935,Z182,Z182⟩,Z1018,(R u101 (R u65 Z1703 65) 101),(R u120 Z2842 120)⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,Z1193,(R u101 Z1934 101),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,Z1393,(R (R Z2195 u44 44) u59 59),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z847 1) 21),Z1559,(R Z2592 u122 122)⟩,⟨⟨Z286,Z3954,Z286,Z286⟩,(R u85 Z1060 85),Z1773,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u120 Z1226 120),(R u101 Z1987 101),(R Z3261 u128 128)⟩,⟨⟨Z678,(R Z4130 u60 60),Z678,Z678⟩,Z1436,(R u101 Z2317 101),Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z923,Z1586,(R u52 Z2657 52)⟩,⟨⟨Z372,(R Z3976 u79 79),Z372,Z372⟩,(R u21 Z1086 21),Z1813,(R u121 Z3036 121)⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1282,(R u120 Z2045 120),Z3339⟩,⟨⟨Z736,Z4149,Z736,Z736⟩,(R u85 Z1481 85),Z2386,Z3618⟩⟩,⟨⟨⟨Z156,Z3918,Z156,Z156⟩,Z967,Z1640,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨⟨(R Z586 u28 28),(R Z4076 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1339 u122 122),(R Z2086 u42 42),Z3434⟩,⟨Z782,Z1514,Z2414,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,Z1543,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z186,(R Z3940 u79 79),Z186,Z186⟩,Z1032,(R u106 Z1749 106),Z2858⟩,⟨⟨(R u106 Z495 106),Z4024,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1205 u56 56),(R u101 Z1941 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4104,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1424,(R Z2217 u108 108),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z873 65) 85),Z1563,Z2607⟩,⟨⟨Z290,(R Z3961 u79 79),Z290,Z290⟩,(R u85 Z1066 85),Z1787,(R u121 Z2938 121)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1235,(R u101 Z1998 101),Z3318⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,Z1440,Z2332,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,(R Z1603 u79 79),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z3981,Z401,Z401⟩,(R u85 Z1107 85),(R u52 Z1824 52),(R u121 Z3040 121)⟩,⟨⟨Z541,(R Z4062 u60 60),Z541,Z541⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2049 120),Z3378⟩,⟨⟨Z743,(R Z4156 u60 60),Z743,Z743⟩,(R u85 Z1490 85),Z2390,Z3645⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,Z971,(R Z1654 u128 128),Z2797⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u101 Z1894 101),(R u121 Z3143 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4080,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2102 121),Z3443⟩,⟨Z786,Z1518,(R Z2432 u79 79),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z822,Z1547,Z2537⟩,⟨⟨Z247,Z3945,Z247,Z247⟩,(R Z1039 u116 116),(R u106 Z1753 106),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R u120 Z1217 120),(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z651,(R Z4111 u60 60),Z651,Z651⟩,Z1428,(R Z2221 u108 108),Z3522⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,Z897,Z1570,(R Z2641 u116 116)⟩,⟨⟨Z305,(R Z3965 u79 79),Z305,Z305⟩,Z1076,Z1798,(R u121 Z2942 121)⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,(R u57 Z1248 57),Z2016,Z3323⟩,⟨⟨Z698,Z4139,Z698,Z698⟩,Z1444,Z2344,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z934,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z405,Z3985,Z405,Z405⟩,(R u85 Z1111 85),(R (R Z1865 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,Z1319,(R u120 Z2054 120),Z3399⟩,⟨⟨Z748,Z4160,Z748,Z748⟩,Z1501,Z2395,Z3661⟩⟩,⟨⟨⟨Z174,Z3926,Z174,Z174⟩,Z982,(R Z1658 u128 128),Z2824⟩,⟨⟨Z462,(R Z4011 u60 60),Z462,Z462⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),Z3158⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,Z1372,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3452⟩,⟨Z790,Z1527,Z2444,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,Z1536,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z179,Z3932,Z179,Z179⟩,Z990,(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120)⟩,⟨⟨Z476,Z4016,Z476,Z476⟩,Z1182,(R u37 Z1913 37),(R Z3183 u58 58)⟩,⟨⟨(R Z617 u108 108),Z4092,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1390,(R (R Z2191 u44 44) u59 59),Z3462⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z827 u79 79),Z1556,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z272 u5 5),Z3951,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1050 21),Z1761,(R u57 Z2925 57)⟩,⟨⟨(R u106 Z504 106),Z4034,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1223 120),(R u37 Z1974 37),(R Z3258 u128 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4126,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1433,(R u37 Z2291 37),Z3551⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,Z1580,Z2646⟩,⟨⟨Z332,(R Z3972 u79 79),Z332,Z332⟩,(R u21 Z1081 21),Z1809,(R u121 Z3027 121)⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,(R u121 Z1274 121),(R Z2034 u56 56),Z3333⟩,⟨⟨(R Z721 u110 110),Z4146,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1470,Z2382,Z3615⟩⟩,⟨⟨⟨Z150,Z3911,Z150,Z150⟩,Z954,Z1633,(R u120 Z2790 120)⟩,⟨⟨Z429,Z3992,Z429,Z429⟩,(R u21 Z1132 21),(R u37 Z1873 37),(R u57 Z3111 57)⟩,⟨⟨(R Z564 u79 79),Z4072,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1336 u122 122),Z2064,Z3427⟩,⟨Z779,Z1511,Z2409,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,Z815,Z1540,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z183,(R Z3937 u60 60),Z183,Z183⟩,Z1020,(R u101 (R u65 Z1704 65) 101),Z2849⟩,⟨⟨Z488,Z4020,Z488,Z488⟩,Z1196,(R u101 Z1935 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1421,(R Z2196 u59 59),Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z849 1) 21),Z1560,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z287,(R Z3958 u60 60),Z287,Z287⟩,(R u85 Z1062 85),Z1774,(R u121 Z2935 121)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,(R u120 Z1227 120),(R u101 Z1988 101),(R Z3262 u128 128)⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,Z1437,(R u101 Z2320 101),Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z924,Z1588,(R u52 Z2663 52)⟩,⟨⟨Z375,(R (R Z3978 u60 60) u79 79),Z375,Z375⟩,(R u85 Z1103 85),Z1814,(R u121 Z3037 121)⟩,⟨⟨Z533,Z4058,Z533,Z533⟩,Z1288,Z2046,Z3341⟩,⟨⟨Z737,(R Z4151 u60 60),Z737,Z737⟩,(R u85 Z1482 85),Z2387,Z3619⟩⟩,⟨⟨⟨Z158,(R Z3919 u79 79),Z158,Z158⟩,Z968,Z1644,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1143 21),(R u101 Z1889 101),(R u121 Z3132 121)⟩,⟨⟨(R Z587 u44 44),Z4077,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1340 u122 122),(R u121 (R u106 Z2093 106) 121),Z3436⟩,⟨Z783,Z1515,Z2416,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z819,Z1544,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨Z187,Z3942,Z187,Z187⟩,Z1036,Z1750,(R u120 Z2888 120)⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,Z1213,(R Z1957 u110 110),Z3211⟩,⟨⟨(R Z643 u5 5),Z4105,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1425,(R Z2218 u108 108),Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z875 65) 85),Z1565,Z2613⟩,⟨⟨(R Z296 u69 69),(R Z3962 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1068 85),Z1788,(R u121 Z2939 121)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,(R u57 Z1239 57),(R u101 Z1999 101),Z3319⟩,⟨⟨Z694,Z4135,Z694,Z694⟩,Z1441,Z2333,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,Z930,(R Z1605 u79 79),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z402,Z3982,Z402,Z402⟩,(R u85 Z1108 85),(R u52 Z1837 52),(R u121 Z3041 121)⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,(R Z1313 u58 58),(R u120 Z2051 120),Z3380⟩,⟨⟨Z744,(R Z4157 u60 60),Z744,Z744⟩,(R u85 Z1493 85),Z2391,Z3651⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,Z972,(R Z1655 u128 128),Z2804⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u85 Z1157 85),(R u101 Z1895 101),(R u121 Z3144 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4083,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2106 121),Z3445⟩,⟨Z787,Z1519,(R Z2434 u79 79),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z823,Z1550,Z2541⟩,⟨⟨Z258,Z3946,Z258,Z258⟩,(R Z1040 u116 116),Z1754,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u106 Z500 106),Z4029,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u120 Z1218 120),(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,Z1429,Z2222,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,Z898,Z1571,(R Z2642 u116 116)⟩,⟨⟨Z308,(R Z3966 u79 79),Z308,Z308⟩,(R u21 Z1077 21),Z1799,(R u121 Z2943 121)⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,(R u57 Z1251 57),Z2020,Z3325⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,Z1445,Z2345,Z3602⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,Z936,(R (R Z1629 u28 28) u64 64),Z2753⟩,⟨⟨Z406,Z3986,Z406,Z406⟩,(R u85 Z1112 85),(R Z1866 u108 108),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z554,Z4067,Z554,Z554⟩,Z1325,Z2055,Z3401⟩,⟨⟨Z749,Z4161,Z749,Z749⟩,Z1503,Z2398,Z3663⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,Z983,Z1659,Z2826⟩,⟨⟨Z465,(R Z4012 u60 60),Z465,Z465⟩,(R u85 Z1168 85),Z1905,Z3178⟩,⟨⟨(R Z613 u108 108),Z4087,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1375,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3454⟩,⟨Z791,Z1529,(R (R Z2456 u44 44) u64 64),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1537,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z180,Z3933,Z180,Z180⟩,(R u52 Z999 52),(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120)⟩,⟨⟨(R Z481 u42 42),Z4017,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1187,(R u37 Z1915 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z618,(R Z4097 u60 60),Z618,Z618⟩,Z1391,(R (R Z2193 u44 44) u59 59),Z3465⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,(R u21 (R u1 Z836 1) 21),Z1557,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,(R u21 Z1052 21),Z1765,(R u57 Z2926 57)⟩,⟨⟨(R u106 Z505 106),Z4035,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1224 120),(R u101 Z1985 101),(R Z3259 u128 128)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1434,Z2299,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,Z921,Z1583,(R u52 Z2650 52)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z3973 u79 79),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1083 21),Z1810,(R u121 Z3028 121)⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,(R u121 Z1277 121),Z2042,Z3334⟩,⟨⟨(R Z722 u110 110),Z4147,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u85 Z1475 85),Z2383,Z3616⟩⟩,⟨⟨⟨Z152,(R Z3915 u60 60),Z152,Z152⟩,Z956,Z1635,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,(R Z1337 u122 122),(R u57 Z2076 57),Z3432⟩,⟨Z780,Z1512,Z2411,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1541,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,Z1027,Z1712,Z2850⟩,⟨⟨(R u106 Z489 106),Z4021,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1199,(R u101 Z1937 101),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z639 u5 5),Z4101,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1422,Z2214,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z862 65) 85),Z1561,Z2594⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,(R u85 Z1064 85),Z1782,(R u121 Z2936 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R u120 Z1228 120),(R u101 Z1995 101),Z3263⟩,⟨⟨Z684,Z4132,Z684,Z684⟩,Z1438,(R u101 Z2322 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,Z925,Z1592,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,(R Z3979 u79 79),Z378,Z378⟩,(R u85 Z1104 85),Z1817,(R u121 Z3038 121)⟩,⟨⟨Z534,Z4059,Z534,Z534⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2047 120),Z3351⟩,⟨⟨Z740,Z4152,Z740,Z740⟩,(R u85 Z1487 85),Z2388,Z3620⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,Z969,Z1646,(R u120 Z2795 120)⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1144 21),(R u101 Z1891 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4078,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1341,(R u121 (R u106 Z2096 106) 121),Z3437⟩,⟨Z784,Z1516,Z2420,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z820,Z1545,(R u57 Z2490 57)⟩,⟨⟨Z189,Z3943,Z189,Z189⟩,(R Z1037 u116 116),Z1751,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,(R u120 Z1215 120),Z1958,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4106,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1426,(R Z2219 u108 108),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,Z1566,(R Z2620 u59 59)⟩,⟨⟨(R Z298 u69 69),(R Z3963 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1069 85),Z1796,(R u121 Z2940 121)⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,(R u57 Z1242 57),(R u101 Z2000 101),Z3321⟩,⟨⟨Z695,Z4136,Z695,Z695⟩,Z1442,Z2339,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3897 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z932,Z1606,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,(R u85 Z1109 85),(R Z1840 u44 44),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,(R (R Z1314 u28 28) u58 58),Z2052,Z3384⟩,⟨⟨Z746,Z4158,Z746,Z746⟩,Z1496,Z2392,Z3654⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,Z979,(R Z1656 u128 128),Z2806⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,(R u85 Z1159 85),(R u101 Z1896 101),(R u121 Z3150 121)⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2109 121),Z3447⟩,⟨Z788,Z1520,Z2435,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z824 u79 79),Z1551,(R Z2566 u58 58)⟩,⟨⟨Z259,Z3947,Z259,Z259⟩,(R Z1041 u116 116),(R u106 Z1755 106),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u106 Z501 106),(R Z4031 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1219,(R u37 Z1962 37),(R Z3237 u59 59)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4113,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1430,Z2276,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,Z901,Z1572,(R Z2643 u116 116)⟩,⟨⟨Z309,(R Z3967 u79 79),Z309,Z309⟩,(R u21 Z1078 21),Z1800,(R u121 Z2944 121)⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,(R u121 Z1265 121),Z2022,Z3327⟩,⟨⟨Z709,Z4141,Z709,Z709⟩,Z1446,Z2349,Z3608⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,Z941,(R Z1630 u64 64),Z2770⟩,⟨⟨(R u1 Z408 1),Z3987,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,(R (R Z1868 u108 108) u116 116),(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,Z1326,(R u120 Z2056 120),Z3412⟩,⟨⟨Z750,(R Z4165 u60 60),Z750,Z750⟩,Z1504,Z2401,Z3665⟩⟩,⟨⟨⟨Z176,Z3928,Z176,Z176⟩,Z985,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56)⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,(R u85 Z1169 85),(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4088,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1384,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3456⟩,⟨Z792,Z1530,(R Z2457 u44 44),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1538,Z2470⟩,⟨⟨Z181,Z3934,Z181,Z181⟩,(R u52 Z1008 52),(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120)⟩,⟨⟨(R Z484 u42 42),Z4018,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1190,(R u101 Z1932 101),Z3193⟩,⟨⟨Z619,(R Z4098 u60 60),Z619,Z619⟩,Z1392,(R (R Z2194 u44 44) u59 59),Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z842 1) 21),Z1558,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z285,Z3953,Z285,Z285⟩,(R u21 (R Z1059 u5 5) 21),Z1770,(R u57 Z2928 57)⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,Z1225,(R u101 Z1986 101),(R Z3260 u128 128)⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,Z1435,(R u101 Z2316 101),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1584,(R u52 Z2651 52)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3974 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1085 21),Z1811,(R u121 Z3029 121)⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u121 Z1280 121),(R u120 Z2043 120),Z3337⟩,⟨⟨(R Z723 u110 110),Z4148,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u85 Z1478 85),Z2385,Z3617⟩⟩,⟨⟨⟨Z155,Z3916,Z155,Z155⟩,Z959,Z1638,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),(R u37 Z1879 37),(R u57 Z3117 57)⟩,⟨⟨Z567,Z4074,Z567,Z567⟩,(R Z1338 u122 122),(R u57 Z2080 57),Z3433⟩,⟨Z781,Z1513,Z2413,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,Z1542,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z185,Z3939,Z185,Z185⟩,Z1029,(R Z1734 u42 42),Z2852⟩,⟨⟨(R u106 Z492 106),Z4022,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1204 u56 56),(R u101 Z1938 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z640 u5 5),Z4102,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1423,Z2215,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z868 65) 85),Z1562,(R u52 Z2604 52)⟩,⟨⟨Z289,Z3960,Z289,Z289⟩,(R u85 Z1065 85),Z1785,(R u121 Z2937 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1229,(R u101 Z1996 101),Z3317⟩,⟨⟨Z688,Z4133,Z688,Z688⟩,Z1439,(R Z2325 u110 110),Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,Z927,Z1597,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,(R Z3980 u79 79),Z400,Z400⟩,(R u85 Z1106 85),Z1818,(R u121 Z3039 121)⟩,⟨⟨Z538,Z4060,Z538,Z538⟩,(R (R Z1311 u28 28) u58 58),Z2048,Z3375⟩,⟨⟨Z741,Z4153,Z741,Z741⟩,(R u85 Z1488 85),Z2389,Z3641⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,Z970,Z1653,Z2796⟩,⟨⟨(R u65 Z447 65),Z4001,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1145 21),(R u101 Z1892 101),(R u121 Z3138 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4079,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),(R u121 (R u106 Z2100 106) 121),Z3439⟩,⟨Z785,Z1517,Z2425,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1546,(R u121 Z2516 121)⟩,⟨⟨Z190,Z3944,Z190,Z190⟩,(R Z1038 u116 116),(R u106 Z1752 106),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u106 Z498 106),Z4027,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1216,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z650,Z4107,Z650,Z650⟩,Z1427,(R Z2220 u108 108),Z3521⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z894,Z1569,Z2639⟩,⟨⟨Z300,(R Z3964 u79 79),Z300,Z300⟩,(R u85 (R Z1075 u69 69) 85),Z1797,(R u121 Z2941 121)⟩,⟨⟨Z520,(R Z4047 u60 60),Z520,Z520⟩,(R u57 Z1245 57),Z2011,Z3322⟩,⟨⟨Z697,(R Z4138 u60 60),Z697,Z697⟩,Z1443,Z2343,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z933,(R Z1627 u28 28),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,(R u85 Z1110 85),Z1848,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,Z1317,(R u120 Z2053 120),Z3395⟩,⟨⟨Z747,Z4159,Z747,Z747⟩,Z1500,Z2394,Z3656⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,Z980,(R Z1657 u128 128),Z2823⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,(R u85 Z1166 85),(R u101 Z1898 101),Z3155⟩,⟨⟨Z603,Z4085,Z603,Z603⟩,(R Z1367 u59 59),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3449⟩,⟨Z789,Z1524,Z2439,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z825 u79 79),Z1553,Z2573⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,(R u21 Z1044 21),(R u106 Z1756 106),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,(R u120 Z1221 120),(R u37 Z1970 37),Z3251⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4124,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1431,(R u37 Z2278 37),Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,Z903,Z1573,(R Z2644 u116 116)⟩,⟨⟨Z318,(R Z3969 u79 79),Z318,Z318⟩,(R u21 Z1079 21),Z1801,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,(R u121 Z1268 121),Z2026,Z3328⟩,⟨⟨(R Z719 u110 110),Z4143,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u21 Z1449 21),(R Z2351 u42 42),Z3613⟩⟩,⟨⟨⟨Z146,Z3906,Z146,Z146⟩,Z944,(R (R Z1631 u28 28) u64 64),Z2771⟩,⟨⟨(R u1 Z411 1),Z3988,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R (R Z1869 u108 108) u116 116),Z3105⟩,⟨⟨(R Z559 u79 79),Z4070,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1328,(R u120 Z2057 120),Z3417⟩,⟨⟨Z777,(R Z4166 u60 60),Z777,Z777⟩,Z1507,Z2402,Z3666⟩⟩,⟨⟨⟨Z177,Z3930,Z177,Z177⟩,Z988,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120)⟩,⟨⟨Z471,Z4014,Z471,Z471⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4089,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1388,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3458⟩,⟨Z793,Z1532,(R (R Z2458 u44 44) u64 64),Z3747⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
