import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044931) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 62127843434573) (lf 1056893)) (node (lf 43431850270727) (lf 62125695672337) (lf 15101272277) (lf 3506487)) (node (lf 2080563219) (lf 4362543157) (lf 123709823844560) (lf 3424627)) (node (lf 10551960966121102983182) (lf 5302198343) (lf 139104396091565) (lf 128653464518686))) (node (node (node (lf 4765048839) (lf 138553095848026) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 123709085524113) (lf 3285391)) (node (lf 96217938911371) (lf 132504104607917) (lf 120960977617098) (lf 3195205)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 7047241799) (lf 3383707)) (node (lf 53328528744465) (lf 15638012103) (lf 132507057660081) (lf 1876003))) (node (node (node (lf 900812294115631238) (lf 15704408170) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 1744981) (lf 3490073)) (node (lf 936845489248239752) (lf 63225878437907) (lf 15101305051) (lf 3277139)) (node (lf 50031738740763) (lf 68723839311917) (lf 128108407095464) (lf 9664503824)) (node (lf 1482915) (lf 58829174300683) (lf 7852679221) (lf 123156980039726))) (node (node (lf 13624270987) (lf 96218744414351) (lf 16443482325) (lf 3244331)) (node (lf 14161436819) (lf 16443154581) (lf 6510338079) (lf 3457383)) (node (lf 120409073868947) (lf 12953518256) (lf 62129722712141) (lf 15369175064)) (node (lf 96218610196615) (lf 14832738507) (lf 68727329366109) (lf 12483182650)))) (node (node (node (node (lf 1204363) (lf 827470) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 53331750412305) (lf 1056881)) (node (lf 25840603750411) (lf 62126769446929) (lf 14564270233) (lf 3506491)) (node (lf 10268893331) (lf 106115288703129) (lf 1859683) (lf 3375481)) (node (lf 87421510402190) (lf 13423403142) (lf 9298226494919463764140) (lf 11677319203))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 1008921229187940496) (lf 3416479)) (node (lf 783705509597364358) (lf 132503030800529) (lf 120410617757850) (lf 3342661)) (node (lf 119309428007061) (lf 102816283967642) (lf 196819561496614) (lf 3506559)) (node (lf 1335331) (lf 14027399305) (lf 132506722107568) (lf 15704809578))) (node (node (node (lf 2885804043) (lf 16912449650) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 6241853525) (lf 3440927)) (node (lf 1812127763) (lf 102266662445218) (lf 14832853197) (lf 3359067)) (node (lf 12550660251) (lf 35738222010417) (lf 1630362445917470794) (lf 9664610320)) (node (lf 1482925) (lf 120410282221707) (lf 8389566517) (lf 131953073193006))) (node (node (lf 7453250302387237781643) (lf 96768768655502) (lf 1777815) (lf 3408175)) (node (lf 99516071190675) (lf 170428060811286) (lf 1843297) (lf 3178861)) (node (lf 14832279693) (lf 680003) (lf 59930564993069) (lf 138548666662936)) (node (lf 3825541159) (lf 14027432077) (lf 14020102025498824900700) (lf 119859653066816)))) (node (node (node (node (lf 1105927) (lf 933966) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 62128917192777) (lf 8657969217)) (node (lf 43432789794823) (lf 132503030849709) (lf 51133398212635) (lf 3350935)) (node (lf 10671546515) (lf 101716906541208) (lf 827491) (lf 3506553)) (node (lf 87421510402190) (lf 7047028807) (lf 62129722695729) (lf 12885426211))) (node (node (node (lf 7305658333200028598407) (lf 15705350250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 63227623530515) (lf 3547567)) (node (lf 114908697059465) (lf 1466419) (lf 68725987057755) (lf 3342663)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 925801) (lf 10939924496)) (node (lf 811043) (lf 8560262142083443769480) (lf 63228563054643) (lf 1335410))) (node (node (lf 5033517067) (lf 26941189316623) (lf 7852433429) (lf 3178785)) (node (lf 5570453523) (lf 7852171315) (lf 139103322218701) (lf 3318163)) (node (lf 12550627467) (lf 11806492703664571351088) (lf 130307900137643) (lf 10939990040)) (node (lf 1368103) (lf 128656552321162) (lf 7852597337) (lf 12482797626))) (node (node (lf 13758472331) (lf 35737416622121) (lf 1777753) (lf 3211569)) (node (lf 14295441557) (lf 4362543157) (lf 53332555735073) (lf 3285391)) (node (lf 14765211788) (lf 1679561) (lf 110016824868412175078228012) (lf 102265185058846)) (node (lf 7046766601) (lf 44535523106831) (lf 139104597410012) (lf 128655746220096)))) (node (node (node (node (lf 2617368583) (lf 15369715802) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 132506252353741) (lf 3195139)) (node (lf 96216999387275) (lf 106114751783057) (lf 12765570287405265141786) (lf 3473729)) (node (lf 31338296188951) (lf 33539064487963) (lf 1876195) (lf 3375485)) (node (lf 35736342749201) (lf 7047159881) (lf 13577380161132188991536) (lf 14630469667))) (node (node (node (lf 110511187370119) (lf 1876082) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 14698586323) (lf 3178773)) (node (lf 792713258540826760) (lf 63225475784723) (lf 12839492372788973043788) (lf 3457359)) (node (lf 32437673615379) (lf 68723839311931) (lf 7584161865) (lf 9664225296)) (node (lf 1859747) (lf 43435877294091) (lf 1666395090623021106) (lf 105564793733166))) (node (node (lf 11476770955) (lf 1360113478899384334) (lf 14295916693) (lf 3260709)) (node (lf 12013723795) (lf 12416622771) (lf 16980353229) (lf 3514795)) (node (lf 120407194820755) (lf 12953518256) (lf 129758144315562) (lf 10201186328)) (node (lf 3154436103) (lf 6241787981) (lf 1693423836420964408) (lf 12483076154))) (node (node (lf 918828891648401546) (lf 62126769446959) (lf 6510288969) (lf 3359031)) (node (lf 1677910035) (lf 532537) (lf 106390194929471084095471648) (lf 3457393)) (node (lf 18144022454287) (lf 1876173) (lf 132507057873069) (lf 119857371365406)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 139104597410012) (lf 639043))))) (node (node (node (node (node (lf 1138823) (lf 933955) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 53331750412361) (lf 8658067569)) (node (lf 25840603766799) (lf 35737416572945) (lf 14564368537) (lf 3522871)) (node (lf 2080563207) (lf 35737953443865) (lf 15101296856) (lf 3309941)) (node (lf 10551960966121102950414) (lf 5302181895) (lf 132507057627309) (lf 131951999451166))) (node (node (node (lf 9597689991) (lf 15033213024) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 132505178546321) (lf 3293443)) (node (lf 96217938911367) (lf 132503030833297) (lf 990912328639266970) (lf 3227973)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 7047241767) (lf 3408255)) (node (lf 53330676293657) (lf 13490512009) (lf 132506990739664) (lf 1335397))) (node (node (node (lf 900812294652502150) (lf 138554169589866) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 5973385299) (lf 3522841)) (node (lf 1204243) (lf 92487031319405306755432466) (lf 139103053766869) (lf 3293523)) (node (lf 10404369013426299748362) (lf 11658900734477227950124) (lf 1925227) (lf 15369109520)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 68727329415253) (lf 11677769774))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 14832803989) (lf 3260715)) (node (lf 7748434236364146507923) (lf 3825524759) (lf 6376087631) (lf 3359083)) (node (lf 8043618172539877081226) (lf 12953518256) (lf 62129722712109) (lf 128653061865496)) (node (lf 92370185240710) (lf 15906480331) (lf 68727329366077) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 1876046) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 62127843434513) (lf 1056865)) (node (lf 43432789794827) (lf 91882494582086001678942224) (lf 123709622493337) (lf 3522875)) (node (lf 87421443301511) (lf 106115288604825) (lf 7718396003) (lf 3408249)) (node (lf 10671571094) (lf 1646665) (lf 9298240007367613317292) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 15033319520) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 1080978823225868432) (lf 3449251)) (node (lf 783713206178758790) (lf 132504104607889) (lf 1810525) (lf 3162439)) (node (lf 828746454143238280) (lf 12550815914) (lf 196819561267238) (lf 3539327)) (node (lf 319523) (lf 15638143177) (lf 1085497268139327664) (lf 16107044899))) (node (node (lf 5033287691) (lf 1062946280693907596) (lf 7852466261) (lf 3473695)) (node (lf 3422740499) (lf 98968060313746) (lf 16980353243) (lf 3391835)) (node (lf 14698143899) (lf 35738222010401) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 1876141) (lf 129206375243915) (lf 112434676543674628493180980) (lf 11677876270))) (node (node (lf 1207006484530069517) (lf 96218677297294) (lf 1728711) (lf 3440943)) (node (lf 117108257235091) (lf 170428060712982) (lf 53332690051161) (lf 3244397)) (node (lf 10335977612) (lf 811075) (lf 68727060930637) (lf 10603487262)) (node (lf 3825606697) (lf 15906611405) (lf 14020102025498824900668) (lf 123158187999296)))) (node (node (node (node (lf 1006706695) (lf 16912449614) (lf 1006706695) (lf 1006706695)) (lf 90067113590792198824411146) (lf 53331750363153) (lf 8657838145)) (node (lf 43433863536647) (lf 106114751783081) (lf 12765570287955625001034) (lf 3375425)) (node (lf 10671546503) (lf 105565532782744) (lf 860261) (lf 3539321)) (node (lf 18144022437905) (lf 5973352521) (lf 62129722499121) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 63228026183699) (lf 3383707)) (node (lf 97316510998665) (lf 3959857203) (lf 68725718605909) (lf 3162443)) (node (lf 972878684850667656) (lf 102816283967642) (lf 7584161865) (lf 95667175669776)) (node (lf 1368227) (lf 1663051) (lf 1666395641519816786) (lf 16912449571))) (node (node (lf 80396297311661228071944203) (lf 25841409253391) (lf 14564368595) (lf 3178789)) (node (lf 10403094675) (lf 4094107701) (lf 15101305037) (lf 3375457)) (node (lf 14698111115) (lf 11806492703664571351072) (lf 129758144512202) (lf 95667712540696)) (node (lf 3154452519) (lf 5436448843) (lf 7852466233) (lf 12482887738))) (node (node (lf 11611021453) (lf 26941189333009) (lf 6510288981) (lf 3162419)) (node (lf 954862087250813074) (lf 466997) (lf 53332287299617) (lf 3375473)) (node (lf 14765162636) (lf 1745097) (lf 110016824881924623227781164) (lf 105563719991326)) (node (lf 11879653543) (lf 43435743043599) (lf 16980541676) (lf 131954281152576)))) (node (node (node (node (lf 4764852231) (lf 128657491050586) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 123709085556881) (lf 3219847)) (node (lf 87420906365063) (lf 132504104607919) (lf 121510733439179) (lf 3522881)) (node (lf 48932092846103) (lf 33539064422427) (lf 1908965) (lf 3391869)) (node (lf 53328528793617) (lf 7047028745) (lf 13577380161132188794928) (lf 14631067738))) (node (node (node (lf 92919001391241) (lf 16912449637) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 14295916691) (lf 3277077)) (node (lf 936828446616682632) (lf 3959840787) (lf 123709890978005) (lf 3490127)) (node (lf 50029859659795) (lf 68723570860085) (lf 7584161833) (lf 9664315408)) (node (lf 10773348927599370633250) (lf 58829040082955) (lf 2007157) (lf 11677491246))) (node (node (lf 13624254603) (lf 1360112928808026126) (lf 14832836821) (lf 3309861)) (node (lf 14161207443) (lf 16443154611) (lf 9298167940976811344076) (lf 3539297)) (node (lf 102815008776331) (lf 12953518256) (lf 129207784521898) (lf 119856968712216)) (node (lf 385063) (lf 7315529805) (lf 1693423836420833336) (lf 15369453626))) (node (node (lf 1171471) (lf 62125695688721) (lf 53332287234073) (lf 3408183)) (node (lf 17044108140551) (lf 466985) (lf 106390194929471083827036192) (lf 3482023)) (node (lf 18144022421519) (lf 1876181) (lf 139104127639757) (lf 123155906297886)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 139104597410012) (lf 15033172035))))) (node (node (node (node (node (lf 1204359) (lf 14630469710) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 62127843434569) (lf 8658067553)) (node (lf 43432789811215) (lf 62126769446953) (lf 15101272265) (lf 3359035)) (node (lf 10256524826167014998022) (lf 4362543145) (lf 15101296848) (lf 3342709)) (node (lf 10551960965571011592206) (lf 12027628456416746422278) (lf 139104127393965) (lf 10604134430))) (node (node (node (lf 10134560903) (lf 15369764960) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 132506252353681) (lf 3326211)) (node (lf 6420178585566483398790) (lf 106114751733905) (lf 120960977617050) (lf 3260741)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 7047012391) (lf 3441023)) (node (lf 53330676293649) (lf 14564335817) (lf 132506990739632) (lf 1876131))) (node (node (node (lf 1138699) (lf 16107061360) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 6241820755) (lf 3244315)) (node (lf 1812111379) (lf 102816485367955) (lf 14832853205) (lf 3342675)) (node (lf 10671579283) (lf 11658900736126696718380) (lf 59930565173291) (lf 128652524994576)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 68727329415221) (lf 15369355310))) (node (node (lf 13624369291) (lf 96768768688294) (lf 1777875) (lf 3309867)) (node (lf 1243039680132456466) (lf 3422871575) (lf 6376087583) (lf 3391851)) (node (lf 14832328853) (lf 581699) (lf 68726792478797) (lf 131951596797976)) (node (lf 1384489) (lf 14832771277) (lf 68727329235005) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15704342606) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 62128917192781) (lf 1056833)) (node (lf 43433863536651) (lf 106114751783085) (lf 123709622395033) (lf 3178813)) (node (lf 10671562903) (lf 105565532881064) (lf 15302680738) (lf 3424633)) (node (lf 10671571086) (lf 5436416071) (lf 1974385) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 1728595) (lf 3482023)) (node (lf 1187857) (lf 7084346957107568115856) (lf 53332555817045) (lf 3211591)) (node (lf 972861642219094152) (lf 12550815898) (lf 196819158614054) (lf 83572547584016)) (node (lf 352291) (lf 14564270217) (lf 64329148555315) (lf 16107462768))) (node (node (lf 2885902347) (lf 1433647) (lf 7852499029) (lf 3490079)) (node (lf 5570224147) (lf 1482805) (lf 139103322218709) (lf 3490139)) (node (lf 12550627475) (lf 35738221944865) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 1876149) (lf 129207314768011) (lf 138554908639412) (lf 138550143057966))) (node (node (lf 9731940491) (lf 1450033) (lf 1728663) (lf 3457327)) (node (lf 117110136283283) (lf 170427658059798) (lf 53332555800657) (lf 3309933)) (node (lf 120956615032972) (lf 630857) (lf 68727060930605) (lf 10940039198)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 14020102025498824769596) (lf 12885729344)))) (node (node (node (node (lf 2617319431) (lf 123159932829786) (lf 2617319431) (lf 2617319431)) (lf 90068884478223274941366282) (lf 62128917192721) (lf 3162371)) (node (lf 43433863667727) (lf 97318524493969) (lf 12765570287955625000986) (lf 3408193)) (node (lf 711652314142883974) (lf 1531963) (lf 893029) (lf 3187075)) (node (lf 35736342749209) (lf 7047094345) (lf 62129454063665) (lf 639011))) (node (node (node (lf 110510650499207) (lf 16108003440) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 12470404363979179180050) (lf 3490059)) (node (lf 114908697043081) (lf 7717953587) (lf 68725987057749) (lf 3244363)) (node (lf 972878684850651272) (lf 35738222026805) (lf 860233) (lf 102264245534736)) (node (lf 1400995) (lf 50033081294923) (lf 1666395641519816754) (lf 16912769148))) (node (node (lf 9597722763) (lf 1360113478899417126) (lf 14832804051) (lf 3195173)) (node (lf 12013707411) (lf 7852204085) (lf 16980386013) (lf 3440993)) (node (lf 14698373275) (lf 11806492703664571285536) (lf 129758144512170) (lf 102264782405656)) (node (lf 3154452519) (lf 6241755211) (lf 7047159865) (lf 119859250413626))) (node (node (lf 13758505101) (lf 62125695688745) (lf 53332287332377) (lf 3277107)) (node (lf 1237015) (lf 4362543145) (lf 106390194929471084095537232) (lf 3408241)) (node (lf 1302559) (lf 1876169) (lf 139104396091627) (lf 10603749406)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 16980541660) (lf 12885835840)))) (node (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 132505178579089) (lf 3227907)) (node (lf 96216999387271) (lf 132503030849681) (lf 121510733439131) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 32439015923739) (lf 1941733) (lf 3416479)) (node (lf 53330676293663) (lf 14027399367) (lf 13577380161131920359472) (lf 15033172003))) (node (node (node (lf 110511187435657) (lf 16913309820) (lf 110511187435657) (lf 110511187435657)) (lf 4094009357) (lf 14698569875) (lf 3277079)) (node (lf 936845489248256140) (lf 7718002739) (lf 123709890977997) (lf 3244369)) (node (lf 32437673615371) (lf 68723570860077) (lf 132506789159081) (lf 119856431841296)) (node (lf 1384611) (lf 58829979639883) (lf 8389566579) (lf 11677581358))) (node (node (lf 10403045515) (lf 97318524510375) (lf 16443449557) (lf 3326245)) (node (lf 12013756563) (lf 12416622741) (lf 6510338139) (lf 3408231)) (node (lf 120407194820747) (lf 1581240) (lf 1941613) (lf 123155503644696)) (node (lf 3154436103) (lf 7315628109) (lf 1693423835615526968) (lf 128655343566906))) (node (node (lf 17043571204107) (lf 35737416605713) (lf 6510288921) (lf 3424567)) (node (lf 2080579607) (lf 466969) (lf 123709890961617) (lf 3359091)) (node (lf 17044242358287) (lf 125358554317000) (lf 139104127639725) (lf 10604027934)) (node (lf 15637815465) (lf 1712209) (lf 1056863) (lf 1876035))))) (node (node (node (node (node (lf 1335431) (lf 15033172046) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 62128917192783) (lf 8658067521)) (node (lf 43433863553039) (lf 62125695639569) (lf 15101272217) (lf 3391803)) (node (lf 87421443301523) (lf 4362543129) (lf 15101264080) (lf 3252619)) (node (lf 87421577519247) (lf 13490512007) (lf 8855504637150434525356) (lf 138549069316126))) (node (node (node (lf 13355786375) (lf 128657893703776) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 1080987069898653896) (lf 3350935)) (node (lf 711647915559436422) (lf 132504104607913) (lf 120960977551514) (lf 3293509)) (node (lf 119307280490633) (lf 102816351084699) (lf 196819561496646) (lf 3473791)) (node (lf 10625756967207516225552) (lf 15638077641) (lf 132506990543024) (lf 15704342563))) (node (node (node (lf 1812062219) (lf 138554572243056) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 7852433491) (lf 3359007)) (node (lf 3422724115) (lf 837768498751226002) (lf 139103053766861) (lf 3211609)) (node (lf 10671579275) (lf 1581121) (lf 59930564976683) (lf 131951059927056)) (node (lf 1876137) (lf 129207314784459) (lf 8389566549) (lf 128654538260526))) (node (node (lf 13624500363) (lf 96768768688270) (lf 1777863) (lf 3359023)) (node (lf 10268876947) (lf 170428060811302) (lf 6375989279) (lf 3457387)) (node (lf 14832328845) (lf 614467) (lf 68726792478765) (lf 10201481240)) (node (lf 3288670247) (lf 15906513101) (lf 68726792364093) (lf 12885540928)))) (node (node (node (node (lf 89070240874630) (lf 16107044942) (lf 89070240874630) (lf 89070240874630)) (lf 58827026554891) (lf 53331750395921) (lf 8657969249)) (node (lf 25840603750407) (lf 97318524526737) (lf 1794139) (lf 3277117)) (node (lf 10268893319) (lf 105565532881048) (lf 1876069) (lf 3449251)) (node (lf 10671538318) (lf 5973286983) (lf 62129722695761) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 15704342629) (lf 11208417415) (lf 11208417415)) (lf 8633913991695749628042) (lf 63228026200147) (lf 3514795)) (node (lf 97316511015053) (lf 8855234388183685070992) (lf 53332555817037) (lf 3260743)) (node (lf 972878684850667668) (lf 12550750362) (lf 1908841) (lf 86871082516496)) (node (lf 417827) (lf 15638012041) (lf 64329148424243) (lf 933923))) (node (node (lf 5033385995) (lf 26941189349391) (lf 6241820693) (lf 3522847)) (node (lf 3422773267) (lf 4094074931) (lf 15101305045) (lf 3244381)) (node (lf 14698111123) (lf 35737953509409) (lf 1630361895557480490) (lf 10200834072)) (node (lf 1026919682631073954) (lf 119860459298954) (lf 134705476960436) (lf 105565599039546))) (node (node (lf 11610988683) (lf 35737416622125) (lf 118761350283414) (lf 3522863)) (node (lf 12147957909) (lf 1515577) (lf 53332555800609) (lf 3342701)) (node (lf 14765211796) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 95668115193886)) (node (lf 7046897705) (lf 44535523139655) (lf 14020102025498287898684) (lf 15369502784)))) (node (node (node (node (lf 1543626759) (lf 14630559834) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 101553901283135817486237712) (lf 3187075)) (node (lf 87420906365067) (lf 132503030849705) (lf 12765570287955624935450) (lf 3440961)) (node (lf 1253401) (lf 33539064487979) (lf 958565) (lf 3219847)) (node (lf 53328528793625) (lf 5436416009) (lf 13577380161132188991568) (lf 1335374))) (node (node (node (lf 92919001325703) (lf 933989) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 12470512450370236071954) (lf 3326221)) (node (lf 114910844559501) (lf 63225878454323) (lf 68725987057741) (lf 3342667)) (node (lf 1269787) (lf 35738222026797) (lf 860201) (lf 105562780467216)) (node (lf 1466531) (lf 58829174317131) (lf 1666395641519685682) (lf 102266258800686))) (node (node (lf 10403029131) (lf 1360113478899417102) (lf 16443416787) (lf 3227941)) (node (lf 10403111059) (lf 7852236853) (lf 16980353237) (lf 3490145)) (node (lf 102815008776339) (lf 11806492703664302850080) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 335911) (lf 7315497035) (lf 1693423836420964440) (lf 123157785346106))) (node (node (lf 13758734477) (lf 35737416622097) (lf 5973385241) (lf 3309875)) (node (lf 17044108140563) (lf 4362543129) (lf 106390194929471084095537184) (lf 3441009)) (node (lf 18144022454295) (lf 1745101) (lf 132507057873101) (lf 10603839518)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 16980476124) (lf 138551351017536)))) (node (node (node (node (lf 4764917767) (lf 14630666330) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 132506252353737) (lf 3260675)) (node (lf 96217938927759) (lf 106114751766673) (lf 121510733373595) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 1414163272303001642) (lf 2007269) (lf 3359103)) (node (lf 35736342700049) (lf 14564270279) (lf 132507057856689) (lf 15033720928))) (node (node (node (lf 110512261177481) (lf 131957099724906) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 119860996235410) (lf 3375385)) (node (lf 936845489248256136) (lf 7717937171) (lf 139103322218715) (lf 3162451)) (node (lf 50029859659787) (lf 68723839311925) (lf 1080992018976014504) (lf 123154966773776)) (node (lf 1417379) (lf 50033081278475) (lf 7852679253) (lf 119858445107246))) (node (node (lf 11476787339) (lf 97318524510351) (lf 14564368533) (lf 3162411)) (node (lf 14161240211) (lf 16443187381) (lf 6510338127) (lf 3424615)) (node (lf 120409073901723) (lf 1581232) (lf 68727060930667) (lf 10201374744)) (node (lf 319495) (lf 14027432139) (lf 2072701) (lf 131953878499386))) (node (node (lf 17043571204103) (lf 62126769446957) (lf 12691792317210304249880) (lf 3473719)) (node (lf 1677910023) (lf 35737953542169) (lf 123709823844560) (lf 3391859)) (node (lf 10551960966121102983190) (lf 1630279) (lf 139104396091597) (lf 15369224222)) (node (lf 12416524425) (lf 53331750412365) (lf 25636634718) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee2425c5150ae1 0x1cda426c27b0512 0x2136426873304f2 0x213e0d581b10a51) (w 0x1672428c3a506f9 0x1c843234853909a 0x2156387866a8c8f 0x1d9242bc7210d25)) (q (w 0x1a6a42cc82908fa 0x4dc196469b8c62 0x2176387870c90b7 0x1c3c37b485f8d2e) (w 0x5043eb46f78e1a 0x218e244837c90c3 0x1b52432c7210ccd 0x1b5627d870d0e1e))) (q (q (w 0x17fa433c5310bad 0x1c22434c6330e3e 0x1c84369486b8e42 0x21be390871e90db) (w 0x13ec438c5ff0da6 0x1a16390868490e7 0x21d63c184150e5d 0x6ec35386d10cb5)) (q (w 0x18b4370487786de 0x1c2243dc52d10f3 0x21f62ff886f90de 0x19e243fc8570ccd) (w 0x184007486b90d6 0xf7c42848818052 0x221639086f29107 0x18c432748878e3e)))) (q (q (q (w 0x222e38386ea9113 0x1a8a446c5710cae 0x15c61b785711116 0x1bca445c1db04a9) (w 0x9e41ab486590ca 0x1ca639485fe911f 0x193c2ff86310e55 0x1dbc11187708c9f)) (q (w 0x224e0a081809123 0x1de2429c53110a5 0x1dea44ac4dd09c2 0x225644a881509ca) (w 0x1cfa44bc20d04ad 0x167244cc19d0332 0xd5c27d889b8baa 0x227634986d30de6))) (q (q (w 0xb9a339c7150ce5 0xce41a8489f85f2 0x9e412a887f1143 0x172419d85ea90ff) (w 0x3f40c148a38c02 0xb6416348a5832e 0x229e12185f2858f 0x1fda342c6850d25)) (q (w 0x22a63f487eb097e 0x220a455c5750b45 0x1294281850508a6 0x15d42a948ad894e) (w 0x22c618481ce915f 0x62a459c48d0a0d 0x4340c748b5821a 0x22e645a876e916f))))) (q (q (q (q (w 0x22ee243810d0259 0x1ed43e680a1001d 0x22fe36c86d6917b 0xd8235cc6fb0d71) (w 0x107c28348c1854e 0x1aee36c86ba9187 0x1a52462c62b0cf9 0x1b2234ac71b0e3a)) (q (w 0x1a1a364c6d30e42 0x1e6c00748c78e3a 0x23263da800e8f37 0x3a465c793001d) (w 0x1e3c00748cd8f3e 0x233e0a281470f1f 0x17fa468c4870a05 0x13341be47258e4a))) (q (q (w 0x91c1af48d389a2 0x22c246bc5f711ab 0x120c43148b18616 0x2366316866c90c7) (w 0x3a34cc69904b2 0x236e1be87a58f4a 0x23760ac815d001d 0xdbc36387170d41)) (q (w 0x147c2f848df88fe 0x231432448e18a3a 0x19b437d872691c7 0x239612c866d8bfe) (w 0xd7a337c6310cdd 0x131c1be48e7851a 0x23ae38e871a91d3 0x1faa326c62f0c99)))) (q (q (q (w 0x1b5c27c48ed85f2 0xa340e7462f8c5e 0xb0c31086748daf 0x1a7c1b746758cb2) (w 0x6d40db832a91df 0x147428f85f291e3 0x23c647888b111e7 0x1ed641e87b5039d)) (q (w 0x23d6184830b11e2 0x189e0dd86270cb9 0x62a32ec0a10319 0xa4c36b48f7820e) (w 0x23e6120832a8daf 0x1e6a47dc0a10f79 0x23f60af815b02ae 0xd6a47fc2230ab1))) (q (q (w 0x22340dd49018536 0x240e0ac818a911b 0x234a365c71d0d95 0x192a482c41f1016) (w 0x182c3f549078d72 0x1b5c1af49098c1a 0x1b5e3cf88250f82 0xd7a42ac8550cf9)) (q (w 0x215c38f490b8542 0x14aa42bc5ff06aa 0x1e2c007490d8a62 0x24463cb800e921f) (w 0x1e14489c50b0f01 0x245e2858826922b 0x169c2d283a70a81 0x193e32781829233)))))) (q (q (q (q (q (w 0x246e304860b1051 0x24761d283ab0b51 0x162a37cc62d0df1 0xd7a48fc51d07ce) (w 0xc3c188892183f2 0x1c84371492385be 0x1772493c709124b 0xc3a494c5970dee)) (q (w 0xc42187c313038a 0xd5a189c1c30392 0x1a641ab492b84ee 0x11ba34cc5fd04ee) (w 0x1c02496c37f085a 0x90c2c447018e1e 0x1694132892f87ce 0x76c41487c10b52))) (q (q (w 0xb9c297853103a2 0x18a4384867b0bb2 0x16d437e86ff0c66 0x209c28588250bfa) (w 0x11ba498c82d0b7a 0x17c05c493388e2 0xa6c3e0405980b2 0xb9c29881db1052)) (q (w 0x18a4384867b0bb2 0x24c437e86ff0c66 0x209c28585fd0b6a 0x1b8a49ac82d0b7a) (w 0x14c42a58599110a 0x8ac14d88290abe 0xcb4195820300c6 0x209c3cf85fd04da)))) (q (q (q (w 0x157c2d28828910b 0x22141af49378aba 0x20b4413850b0626 0x24d415e87d70562) (w 0xd7a442c82b05de 0x1f5c44288b111f2 0xbbc49a82b1057a 0x221641588250f3e)) (q (w 0x14c42a589270bb1 0x1dea47cc5fd0abe 0x17f41ab81990292 0x110c1cc88de926b) (w 0x16cc2ed85d90aca 0x1b8c37e870d0a96 0x1a4c34b86330c56 0x20a414e873f126a))) (q (q (w 0x80c031822b11f2 0x1fec2fe832d0656 0x209c285879f1046 0xe66136882b0b7a) (w 0x1a4c34bc7210df9 0x1f5c15e88a10b6a 0xc340e482d90732 0xbbc2fe826d03f2)) (q (w 0x20ac2de88270a16 0xe6618781170fd6 0x157449b82011231 0xbbc47c854b1052) (w 0x55444a470d904a 0x225619981490e43 0x14bc2d4892f0b49 0x1b8c31987090bb2))))) (q (q (q (q (w 0x80c47c870d1052 0xac415e87d7112a 0x16f444283991262 0x20b4413882b0a16) (w 0xe6617785fd104a 0x17a4371c55d0b49 0x176c2ec84eb0a5e 0x13ae38c87090bfa)) (q (w 0x16a42d283e70b11 0x16a2386c1c70402 0x16241b883e70a82 0x1c3418681cd1232) (w 0x237e0af8804910b 0x23e627084df0eed 0xcb426f84dd11be 0x72418648df8732))) (q (q (w 0xf841e8492f8386 0x24de25284a9126b 0xc9c0048939900a 0x237c16c82cb01c2) (w 0x6d41cc84df09ba 0x23e4086819091bf 0x237c116806300be 0x6d41cc830f125e)) (q (w 0x24ee0fc82ac91bf 0x203c0ed820d10fd 0x1ef43e98813101a 0xc3243fc5fd0fce) (w 0xb2a49ec1bd0382 0x24f444a815705b2 0x24f645b830e912b 0x26c49d888510fd)))) (q (q (q (w 0x137c17789110146 0x225449e805d0732 0x201243fc92f11be 0x137c26e887f02b2) (w 0x4440c5487f8732 0x17b434a8352910b 0x21fc45a830e8d2b 0x21fe2988596861f)) (q (w 0x1dda44ac4c506f9 0xe6427084df061e 0x237e47c8398861f 0x62a497c14b1169) (w 0xec249dc111028a 0x1c242ee42018402 0x129402f8934927b 0x1f4c0af83330952))) (q (q (w 0x16cc15882bd085a 0xa8427549358b6a 0x14c43ac880f1162 0x1c242ed85d908fa) (w 0x142c49a86fd0c66 0x202c40688110b7a 0xbbc2fe8797100a 0xc3c1cc84df09ba)) (q (w 0x444007430f91be 0x14742c444eb8226 0x157c29889289163 0x44c00749298bfa) (w 0x63c0c680d702ba 0x6f40e08310927f 0x250e16c832c9283 0x17642f488eb0e15))))))) (q (q (q (q (q (q (w 0xc3c4a0893e928b 0xc3c46f88b711be 0x63408988fc9283 0x16d415e87d5031e) (w 0x176c38486330dfa 0x16f445b875b08fa 0x250440d881f0a16 0x137417785fd061e)) (q (w 0x240a187c8df0732 0xc3c40946fd8222 0x1a62187c39909be 0x21541734399834a) (w 0x1a6615e820d04b6 0x215640384e31029 0x185246fc32d02be 0x432989038e2a))) (q (q (w 0x81c10789418376 0x252629785d8928f 0x1f5c19688df0e41 0xac403d882b0d32) (w 0x237e2df85da8e43 0x153c1dd836f08ea 0x18f40008105041e 0x186c310869f0c32)) (q (w 0x1aac35686af0c2e 0xd941c8801f070a 0xbac294852d0a26 0x1c24372867d0dbe) (w 0x19ac31986290c56 0x137c2fe86670cd2 0x1cf2082c50b09c2 0x1ddc0af88fd0136)))) (q (q (q (w 0x137c26e87d30666 0x444a343bb89c2 0x2961268775014a 0x2940af83610fd1) (w 0xac40d7833300ba 0x137c3e940a58406 0x186c40480a48c37 0xeec056839904e6)) (q (w 0x96c12c820304da 0x1a6415f82b5020a 0xac40d7807b061e 0x204427084df09ba) (w 0x2032052c72109be 0x9ce413810589be 0x11f42ed40a5814a 0x9b4498882a8733))) (q (q (w 0x19f4315866b04b2 0xeee03d80a505ce 0x20142de850b1269 0x18a437f88131022) (w 0xeec26f84dd0cf6 0xeec08280a505ce 0x1e142de85b4820b 0x13840828787122a)) (q (w 0x19ec31486ff0776 0x1bfa052c0a505ce 0x139c40341058e3a 0x186e47c83bb8ef6) (w 0x564310c43d126d 0x2840518815119a 0x18f640387c109c6 0x24440ac843d1271))))) (q (q (q (q (w 0x23ec40287bd0146 0x18f426e84df0ccf 0x29605286af8c36 0x29605281db0d5d) (w 0x23b2357c26d06b5 0x1c86052830f06ba 0x1dca333c6670eed 0x1384187814b06ba)) (q (w 0x201439080a505f2 0xc3e39084df09ba 0x1ddc47dc8b50eb1 0x1c8427084df061e) (w 0x1fc2052c0a505fa 0x16f4409430f85f2 0x23f62de87868e43 0x185630b86150001))) (q (q (w 0xbaa30bc14b0319 0x23ac37a493185fa 0x24d62de85b68deb 0x8b249cc1591199) (w 0x1c74334494b8482 0x9ac4a58268929b 0x6cc0da826a9297 0x24fa4a5c94b129f)) (q (w 0x29430b4951800e 0x254e17c87b8814b 0x20ac4aac4df1021 0x204c26f882c92af) (w 0x256e03384a892b3 0x215426e84df1009 0xbaa052c0a510ab 0x2941dd495d83b6)))) (q (q (q (w 0x258617e874c92bf 0x29605288f912bd 0x96a4afc2bd0649 0x18c4345496383b6) (w 0x1a2e2de85ec8c63 0x1e6c4b2c113031d 0x52c47c84dd028a 0x23e24b3c8f900c6)) (q (w 0x23ea4b3c967031a 0x23ee47c84df05fa 0x23ec17480f50315 0x1a1c314867b057a) (w 0x28c3de467b91f2 0x6d433d8159001e 0x137c4b3880500be 0x80c4b188f909ba))) (q (q (w 0x1ec34386290cd2 0xbf41cc467b92ce 0x23ee45a87590733 0x62c01481111221) (w 0x259e47c84df00be 0x444236895b001d 0x23e44b381910226 0x4dc42a895b836a)) (q (w 0x19ee101867b12be 0x137c4ad815f0fa5 0x64233dc67b11f2 0x19ec42a495b81ea) (w 0x76c296467b92aa 0x6e428c850c92cf 0x18a438588fa92d3 0x129425585e90e36)))))) (q (q (q (q (q (w 0x15542ae85fd087a 0x25a44ac84df0b7a 0x2554052867b11f2 0x1c2c440818a8e17) (w 0x25a42ad84df0f2e 0x644052867b11f2 0xf3426f879709d6 0x29433d89690ab6)) (q (w 0x215447c814b11f2 0x18c032855a8cf7 0x220608988cc8e17 0xeec47cc14b10a9) (w 0xe9c21448fb8cf6 0x62a4aac5a50b4e 0x25ae3cf895989d6 0x23ec40384e70ef6))) (q (q (w 0x1842ad496d8cf6 0x25a44b6896f80be 0x19ec1dd496d814a 0x25c623684a88777) (w 0x25b41dd819110aa 0xf34275497391f6 0x25b41dd819112e6 0x19ec3cf885511f6)) (q (w 0xbe41ab40a5814a 0x137c3cb89588777 0x15d42aa467b879a 0xf3433d896a8f2f) (w 0xaf43eb467b90aa 0x186c47c867a8f3f 0x23e62dd85f48cf7 0x1dca47dc4150b39)))) (q (q (q (w 0x28c007495985f2 0x62c0af81590452 0x15f449f805f09d6 0x25a42ad8553036a) (w 0x25ae15e85b88afb 0x25b6031805f0319 0x14324b9c2ef06b9 0x130c474450d8372)) (q (w 0x2942be861a91d3 0x62a2bec8550cf6 0x173c45340db81b6 0x11742e7467b8392) (w 0x218c084846e92eb 0x1a660ed869892ef 0x1bfa4bcc2db0be9 0x80c19546ff929a))) (q (q (w 0x25f633d822a92f7 0x1b9a4bfc531107d 0x7cc13346e78df6 0x7cc01781e28df7) (w 0x173a0f9c26704d6 0x18c135498185b6 0xf8c2fb49839296 0x29442a83d1093e)) (q (w 0xc824c2c0650afa 0x26140c64987857a 0x1c7437249858c36 0x25c64b881909313) (w 0x254446684df1221 0x21544b8815d02b2 0x161a4a8c61b130a 0x15742fb49718b42))))) (q (q (q (q (w 0x262e318831e930b 0x1b924c6c86504ad 0x221430d46e5929a 0x1f4c26f87d6929b) (w 0x263c0af832e931f 0x8344c7c61b10aa 0x16a441f49918406 0x15f44c882729327)) (q (w 0x26462ae85a284e7 0x257c41584dd103d 0x258c33486290d0e 0x186c4a6813702b2) (w 0x263c139895100f6 0x118623085f6929b 0x72c45382430cf6 0x24006894d0456))) (q (q (w 0x296126857d014a 0x57c19681c90595 0x6d402f822f0456 0x18a43348962845f) (w 0x19ee4ab895f0d0e 0x44c33d81370315 0x8bc4c7807b001e 0x15f430d895110aa)) (q (w 0x11b40c5467b849a 0x17403084a9129b 0x257a4abc9510c36 0x1d4434388b5026e) (w 0x1a6433482fd0c52 0x19ec3d487b112c6 0x2154117898f12ae 0x15f41268273014a)))) (q (q (q (w 0x2964a8807b0c36 0x1a7c117c7150d7d 0x137426f866684e7 0x5d42be80a50c7a) (w 0x1aca052c9510c36 0x28c488457d8e2a 0x17440281590f7a 0x166a30dc18f0316)) (q (w 0x16a43f9462984da 0x1f2413b87468c7b 0xbaa333c24d04f2 0x157c2cd467b83a2) (w 0x1a6638786de8d0f 0xdf2359c4bd06f9 0x12f425046bf88b6 0x14a42a285988dbf))) (q (q (w 0x1e4c49f454584aa 0x1dcc27387e68e1f 0x63c3b9470f8e1e 0x1c3e38787e909ca) (w 0x168c2d381fd0a81 0x24fe22e837c90ab 0x25463f384e30fd1 0x255e240848506f9)) (q (w 0x255c23749638a0e 0x62a4cac49b131f 0x1c3c3c9802d11ba 0x138c3f484e70ee6) (w 0xf844ca470f8fce 0x263c1ef8504932b 0x11942814997932a 0x1c3c4ca89971333)))))))) (q (q (q (q (q (q (q (w 0x137c27187eb0fd2 0x1282387c7ef0fce 0x2544052870f1332 0x263c24e818a8e1f) (w 0x1dcc3f587e9097a 0x1f9c27384df09c6 0x1aca4cac70f0fde 0x119c28346b38976)) (q (w 0x12ec4a84467932a 0xe7438783e506fa 0x2944ca87ef08ce 0x1c3e28587f088cf) (w 0x1bcc33586e10a89 0x19fc319862b0c5a 0x14c417586790cfa 0x9ec0ed85fd05fa))) (q (q (w 0x18ae26080a48a8b 0x44c46e84a50fd2 0x139c27187730fd2 0x119c23687930fce) (w 0x18b6373854c88cf 0x3a319c8d5123d 0x138c40c46798ea2 0x240c34f467d9016)) (q (w 0x250233fc36f0002 0x5aa34fc2b30576 0x6f4007406f80de 0x1e6c2718910837b) (w 0xd740fc83108dc3 0x107c1be475186be 0x235604b818c8f27 0x23763ac84e30eb5)))) (q (q (q (w 0x240e28383e50a05 0x247e28283a50a05 0xdf24a8c45d0be1 0x17d201fc1c7007e) (w 0x19d40dd4995897e 0x265e20d85048ceb 0x21be2ff886f0bb5 0x21c427b49998b7a)) (q (w 0x266e365872290e3 0x19fa249c5ff0926 0xf421dac3b5077e 0x267625284a100ca) (w 0x267e17488e30305 0x16e22c4c3eb0b11 0x15224d0c54f063a 0x122c1be49a38abe))) (q (q (w 0x10643c949a5891a 0x168c12385888f27 0xf9c2ab49a78b52 0x155e1d2888306fa) (w 0x14c423e86d50bb9 0x1bee37d826a8dab 0x1b2624a86c909ed 0x6224d4c57b0aa5)) (q (w 0x101c2cb4189812e 0x26b603680689357 0x17fa4d7c40309f5 0x12c443849b18e46) (w 0x1c6c38e87229367 0x1c762f4871b8bfe 0x17aa354c6a906dd 0x21b427a47238e32))))) (q (q (q (q (w 0x18c4395471f8e3e 0x26d62ff832510db 0x14c443386f70b2d 0x1a7434146f78f92) (w 0x17fc174872b0d07 0x26e6030818c936f 0x219a4ddc2ef06c1 0xf9c27f487d90fa)) (q (w 0x221c2ff49bd87d6 0x1a9c3688702910f 0x149a381c36f0b96 0x1a8c1b749bf8a62) (w 0x165c37a85e88d47 0x27060a083248deb 0x125a36fc3c70dbd 0x1a9c1b749c38282))) (q (q (w 0x271611d85708d4f 0x3a38fc71f0bfd 0x13ac0c781450136 0x22e43b78733028e) (w 0x13ae3c5819d034a 0x1b32139c27306dd 0x21b42ff46cd8db2 0x21b643e87c88f17)) (q (w 0x15542a98067079d 0x1e2e3c58320938f 0x12524e4c5f10f99 0x63a4cdc5ff1336) (w 0x6024e5c18b00ba 0x147c2e749cd810a 0xb2e0db82ca8b9f 0x8b2114c1b50451)))) (q (q (q (w 0x6d4115422d836a 0x78e0d981e28457 0xb222e6c51f0b99 0x14742c342c9836e) (w 0x14fe28d853e8b0f 0x15022c5c51d0b15 0x6dc16345418a36 0x25d628f8974858f)) (q (w 0x8524c0c51f1301 0x18244334215835a 0x172e28b85ca90cf 0xf0a1e2c3670789) (w 0x6b410b43c386ce 0xb0e0d782c2842f 0x15ba2b9c5150ae5 0xda421a456f8a2a))) (q (q (w 0x10de1b48436886b 0xe12109c1ad0425 0x1384452438586ca 0xe66305839889c3) (w 0x7ca452c51d12e1 0x133c28141f3929e 0x251e0d68946929f 0x26ca1dac3670769)) (q (w 0x1374364497189ba 0x25f60da897c8d93 0x227236ac60b0da9 0x188c000489d8c1a) (w 0x189631280008c47 0x230cc6190001 0x187c000461d8c3a 0x14e31a80528003)))))) (q (q (q (q (q (w 0x6ea30fc6530375 0x195c0dd46358caa 0x195632c81ba8ca7 0xdba0ddc65b0375) (w 0x1a941b746578d42 0x196639585fe86df 0x19022ffc7270bfd 0x1b6402946418db2)) (q (w 0x190e34e864280a7 0x197a32dc7150d55 0x1c5c30c465f8e2a 0x18d638b86348c33) (w 0x187232bc7170cad 0x1c1c329461d8e0e 0x1a7638386a28ca7 0x2331c6f10cc5))) (q (q (w 0x1bc432a40018de2 0xdbe378836e8cab 0x188a350c6d10d85 0x1b4435346238da2) (w 0x18de34886368d47 0x3a312c6910c49 0x70400741b38366 0x6e60dc800e8383)) (q (w 0x3a0d4c1a9001d 0x6dc00741b5836a 0x6fe0df800e836f 0x3a348c7a3001d) (w 0x1ec400746a58eda 0x1aae3d6800e8d4f 0x3a361c7a9001d 0x1c0e7400f8e62)))) (q (q (q (w 0x2e00581ce800f 0x2602006c00d039d 0xf9c45241cf88ae 0x1b6630388a08da3) (w 0x25c2378c60910a5 0x15042d447078c0a 0x1c5645882470386 0x16642f583490bb1)) (q (w 0x21a437c88eb0e12 0x6da38bc5ff1362 0x21da393c00b000e 0x14dc43b472b8726) (w 0x18c11547318a6a 0x1e8e06f832c8edb 0x166a3d4c8690d25 0x188c33b47ad910e))) (q (q (w 0x214e2bf88548f63 0x168c2d482471161 0x22961a086269143 0x8aa4b8c4d3132d) (w 0x1ea41ab498180be 0x34003890e9367 0xc2c18482a10016 0x273e3e2835d06be)) (q (w 0x12923d6c55f0f59 0x274e09b89d1885a 0x5fa4eac3df0941 0xd7a4ebc7290c9a) (w 0xe0c1fc49d984da 0x10cc1da40818102 0x276e267837c876b 0x1a6c1a949dd8f8a))))) (q (q (q (q (w 0x271c2ae86f493bf 0x16f424789690a62 0x23d41ae46f58f96 0x18a62ae862893c3) (w 0x17d24f1c55d0aa5 0x90c2c549e588ae 0x27764ee850293cf 0x1bda4f4c55d0b2d)) (q (w 0x6ca37bc5bd0abe 0x12044ee49eb8056 0x1bb24eec7c506fa 0x27b611f856f0d46) (w 0x63a37bc6f70f91 0x249c4d149ef8136 0x249e2de850b10ce 0x27c60aa82bd0f6d))) (q (q (w 0x21b24f9c5530f8d 0x43c487486d8b7a 0x120428149f592ee 0x15b42b5887693ef) (w 0x27ee443859693f3 0x12824fec55f0b2d 0x16f44e449ff8766 0xfac42a49c98b76)) (q (w 0x280e48189dc9403 0x249a502c2b10659 0x154c3e487c7077a 0xf841f2850d10aa) (w 0x27743e587c507d6 0x143437b89f2940f 0xff41ef83e70832 0x1f2c3e28a070a0a)))) (q (q (q (w 0x17da286c47113ba 0x134428286f787ce 0x1ef44ee850d0f9a 0x154a286ca030f7e) (w 0x8dc2b949f387c2 0x281e2a78a038a92 0x124a504c4ab0bed 0x101c43f4493877a)) (q (w 0x12ac4c288690de6 0x1c7e203871e9417 0x1bac503c50b140d 0xef4249842f0d3a) (w 0x1522506c9b11312 0x15d43e383bd0a16 0x13641be4a0f8aba 0x284e2fb8a1189ae))) (q (q (w 0xaac3dc895306ad 0x10242d3873304da 0x1ee250ac4f907fa 0x1674275826d06be) (w 0x285e203853109f2 0x17ca50cc6270ddd 0x168c29785d70b76 0x22fc42e84f507fa)) (q (w 0x286e3e687290e4a 0x28324a8c45b12a1 0x283627a840307fe 0x14ec2ce81eb0bb1) (w 0x287e29885d8943b 0x1a8c50e81bb05a6 0x17a42f6856d0ad6 0x23ac37c847908e6))))))) (q (q (q (q (q (q (w 0x26c42ff871f10ba 0x288620385bd0e4a 0x2882511c55f0bd1 0x13ac3a94a218962) (w 0x22fc50b4a258346 0x1c7c23e87530e52 0x282c50bc5ff0df2 0x1eec3c48a210f9a)) (q (w 0x25a44e34a0b8f86 0x289e2ba83711443 0x13ae27589cf0f71 0x2852514c47d0ea6) (w 0x8fc2b74a158aea 0x16f4515c5e90bda 0x1a743758a150f9a 0x1f0c51484f907fe))) (q (q (w 0x196434d87c90f76 0x11cc23c89b111d6 0x1bac2b74a158f8e 0xfdc0bc88b88adf) (w 0x22e609b83bd09f2 0x281e4d88989140d 0x168c4e789531291 0x281c2de85e90aba)) (q (w 0x23ac392885d0f92 0x1a7437583bd1362 0x125c45c83fd07fe 0x11f43a98a15077a) (w 0x1eec3e1847908e6 0x22fc36686bb1416 0x15d450d48b98e52 0x14bc4c849498f9a)))) (q (q (q (w 0x16f42eb85e91323 0x23ac392885d1292 0x22fc27a83fd1362 0x159c0dd49498e52) (w 0x17a42f682d303de 0x16f44cc86a30bae 0x1f1c2498a0d085e 0x13d420183ff1292)) (q (w 0x22fc42e88eb1172 0x1f0c39487251362 0x282c3e487890f76 0x2526155835e9173) (w 0x1f32503ca0f0f99 0x26c44c48a070bee 0x1f2445c84b10956 0x1b0421b48b99416))) (q (q (w 0xe841ce85a2940f 0x169c1d385a48743 0xaac51287b8874f 0x22e43e54a0b8b4e) (w 0xf461f183d09173 0x12e2506c14b0949 0x10d225cc69d0d9e 0x1b3e2da85b301a2)) (q (w 0x283e2bb83c70aa5 0xd042f5823b06a9 0xd8250ac3010376 0x28963dc8a1b8556) (w 0x10242788733142a 0x13c617787890f86 0xfe41fa804b0789 0x1b3c290850b142b))))) (q (q (q (q (w 0x23bc35a822f09e2 0x14dc29a869d0d46 0x1f0c4cc85bd0bae 0x1c0432c869b0f76) (w 0x26c4475872510ba 0x12d425b87290d76 0x1f22278c8b90f96 0x1f2c2de84f110ce)) (q (w 0x12e2278c72510ba 0x16cc2a485bf076e 0x10e41be838b0a16 0x15fc3e3899d085a) (w 0x1f142fb855d0aea 0x1c0425587bb0f86 0x1f344d889890e4a 0x28a645c87bf09e2))) (q (q (w 0x9b41a783630f71 0x12e41ee83638b36 0x21bc2eb82ef0a72 0x1c9442e87bb0f86) (w 0x22fc27d85ff0df2 0x157443f47b98e52 0x1be425587b91392 0xd8a3dcc4070bfe)) (q (w 0x237c2fb82ef0aba 0x1f2420384fb0f72 0x1c9442e84ab1452 0x17fc37c8729117e) (w 0x1f2c45c84f10f9a 0x17644e7895286c7 0x13b42858a150a42 0x1eec3e1869d0d6a)))) (q (q (q (w 0x11f43a9847908e6 0x6ea278c5bd096e 0x165c2ec856d05e6 0x13c43e48a1d0a62) (w 0x217435d86f90d9e 0x1c9439485ff0e02 0x16f435188ef045e 0x1e243dd87c3096e)) (q (w 0x13c6276847308f2 0x165c2ce83dd1389 0x15d42fb46b58a62 0x150c35a87c90f73) (w 0x1f3425587bb0f86 0x8bc47c86ce90ff 0x142c3dd87c311de 0xf741ea854892a7))) (q (q (w 0x1c943808952938b 0x1f1c28589c50f8e 0x17fc4c486f910fe 0x12ac27887cd1362) (w 0x13b423984791172 0x28921b1c7cb06c6 0x21bc2f682ef0696 0x1f2a278c9b111d6)) (q (w 0x13c643884f10b7a 0x21fe2fb857f1339 0x129a4a9c5751415 0x15242dc83b313e2) (w 0x17dc43f855d085a 0x1f1c28584cb0f8e 0x2624392870112a6 0x13c43e687cb1362)))))) (q (q (q (q (q (w 0x13d41fe84090e66 0x1f243948871117e 0x22e43df83630e3e 0x1a8c3768a2a89e3) (w 0xffc27584f88e67 0x1eec3e185430e66 0x11f43a9847308f2 0x1b3a275c5bd0b1a)) (q (w 0x1f1c285856504e6 0x23ac45f85e909d6 0x1c944d887290e02 0x1eec3e187cb0b7a) (w 0x22e41b1847308f2 0x27d4237427389e2 0x1f142fb88e90742 0xe8424d85f68743))) (q (q (w 0x25a42a983c7079a 0x15a42a443a18aea 0x84a24dc61f076e 0x15242a785690092) (w 0xdbc1ff83b707ee 0x1b3c15e86c10cc6 0x13ae3dd87c30b6a 0x185224dc49b11dd)) (q (w 0x26dc48782bf008a 0x1eec07a8109021e 0x12742fb45698f12 0x25f42a483330aba) (w 0x18543db80450782 0x16e415882bf057a 0x15a4237842d0872 0xdfc1c181d70936)))) (q (q (q (w 0x174c2e085270a52 0x1aec28584eb0ba2 0x1ca434c87011312 0xe843e387251362) (w 0x1eec3e187c50f96 0x11cc23c84710f12 0x1efc278847d0ea6 0x9ce13987cd1172)) (q (w 0x9cc3e48363142d 0xd8e2de8a2284e7 0xcb21d0c3cd094d 0xeac455449b82aa) (w 0x25a42a943a5874a 0x89c0a8832e89d7 0x15a6349835689e3 0x215a331c7930a09))) (q (q (w 0x15742d547338672 0x1e8e07087a28f13 0x27e4182828506a1 0x17bc2f685c90b8e) (w 0x1ede10f832e86a3 0x198a2b5c56b0b2d 0x1c6c2f647c393ee 0x22e624288c290ff)) (q (w 0x1f143e1490f8a1a 0x243a4a9c2730f82 0x1f044ee8953097a 0x9cc3e088b904e6) (w 0x140c238886c9173 0x1f343e582730f82 0x12f4286486d9172 0x9cc3e089dd10da))))) (q (q (q (q (w 0x9cc26087c08a1b 0xff437a490f90da 0x1f1c48787bf0a0e 0x121443684ab06c6) (w 0x26c4475850d06e2 0x1f343e588b90f92 0x27721b1c2730f82 0x143648f85050dee)) (q (w 0x143237ac9e9138d 0x9cc3e0836309aa 0xd8e2bf85f684e7 0x2252286c8f910dd) (w 0xfac4f347c78992 0x852436c5530ab6 0x1ca244ac6530cc2 0xf94428462f8c5e))) (q (q (w 0x15dc2d1485188b6 0x22e619c83528aef 0xb2a1e3c3c71351 0x243e195832f01ba) (w 0x254e30f865f0425 0x25f639287010b65 0x26a62cb83b313c5 0x28224e4c2410559)) (q (w 0x10bc1da49cf8aba 0x27761fe85a8876b 0x12822bbc7930aed 0x27f24f1c3eb07c6) (w 0x16042f949e7880e 0xa2c31a867093d3 0x23bc2be83c28517 0x15ee2bd85f68787)))) (q (q (q (w 0x73c2fc457d86fa 0x38e07580e2839f 0x189a075c6570d59 0x14a231ac27f050a) (w 0x1afa338c53703ae 0xa7c47a49f187c2 0x168a47ac35d06be 0x25441be49f587c6)) (q (w 0x1c524a8c575074a 0x27d4450471587c6 0x1c5638a885493eb 0x153a4fbc3950a4d) (w 0x8bc36749fd8422 0x282e1bb8586845f 0x13ec2ee859506ad 0x21a445f885d0d26))) (q (q (w 0x1ef250ac7290e4a 0x14c42ce427384e6 0x288e1af826d142f 0x11ba512c1090259) (w 0x121427f4a29887e 0x15f6469857c9457 0x1f32516c60b0f81 0x267a3e6c2730c02)) (q (w 0x18243e4499f81fa 0x214c4ab47c984e6 0x255a517c7c50756 0x1f1451785a30afe) (w 0x1f341398a2d0a0e 0x12043c9457f8f92 0x1e4c26685030f8a 0x1f143e687c90afe))))))))) (q (q (q (q (q (q (q (q (w 0x234a139c273145a 0x18c4191457f890a 0x1f2612385f28f8b 0x1f362e485c713f1) (w 0x6d2516c8ed0bb1 0x14ec4fc4a2f80c6 0x89c1994a318a72 0x4e409e86249467)) (q (w 0xc0419f8352946b 0x9bc138861e946f 0x276e26989da9473 0xd4a51dc3db0ae5) (w 0x6ea17fc33505fe 0x17da51ec26f04e2 0x5541974a3f899a 0x290e04e82689483))) (q (q (w 0xcba522c29d04cd 0x25a42ad4a478446 0x1bec0f1826a9493 0x129c06f84a08df7) (w 0x29360a4818c9497 0x156c2aa83e3079d 0x29461858360949f 0xc241ae4a53854a)) (q (w 0x295e14f835e94ab 0x29660b880d302e5 0x78a52dc2470bed 0x17442f44a5d83ee) (w 0xcbc06e832a94bf 0x298e0e8826a94c3 0x16d2474c8e90949 0xb6c1654a65857a)))) (q (q (q (w 0x36401481b694cf 0x70c148891894d3 0x1a1c106898c94d7 0x29b64d1882c931b) (w 0x6da4afc20312bd 0x159c2f54a6f81b2 0x29ce136826294e3 0xcba53ac2351281)) (q (w 0x6cc1354a778442 0x7d40f14a79836a 0x29ee073812e83eb 0x19e249cc15d1271) (w 0x5740c64a7d8222 0x7740ea894094ff 0x77628585b283ab 0xe122d9c65f0c3d))) (q (q (w 0x16da075c36501d6 0x19bc12a465f820a 0x2a0e15e82e69503 0x2a161b585111281) (w 0x1054543c40b100d 0x2a2e26584a69513 0xdcc26189e511d1 0xacc19d831e8987)) (q (w 0x207c2de882091d3 0x2a3628585b493cb 0x2a3e2aa83e30ab5 0x2a4604380950e5d) (w 0x2a443bb80830e75 0x2a4e205859c9523 0x1cda54ac0950c9d 0x2a5e3f587730336))))) (q (q (q (q (w 0x155254cc1490315 0x226454b4a9b8af2 0x180c2cb4a9d8182 0x2a8620383f6953f) (w 0x19624d5c60f1355 0x2a8e19c898b9316 0x2a963f380950ee5 0x2a9e10986230cc9)) (q (w 0x2aa63a482990fe9 0x20e400580070d4d 0xa4c14680069557 0x1c0da8264955b) (w 0x2c00381b30016 0x2c003878e8367 0x28c0c74aaf8fb6 0x78a559c10b1563))) (q (q (w 0x2ad613382650056 0x1744f54ab78432 0x2aba4f5c26704ca 0x6dc1954aaf801a) (w 0x2ae6165832a836f 0x27aa55dc15b065d 0x340d94abd94c2 0x2af655e832e8367)) (q (w 0x2afe24e8455087d 0x1dfc003800b0d49 0x232a560c77f001a 0x1fbc003800b001a) (w 0x2b1605188ca9587 0x16942d483e71161 0x2b160508ac4958f 0x4b2230c4610b9d)))) (q (q (q (w 0x160453540398072 0x2b264b48a4e94d7 0x1732565c2d90655 0x1054407446188c2) (w 0x15e448c45cd8812 0x11f43ad45798396 0x2b3e3c985a8959b 0x992568c0a304cd)) (q (w 0xfd2568cad103ea 0x18c0f94ad3877a 0x2b5e1f4817295ab 0x221256cc4d30a0a) (w 0x284007488582ae 0x64256dc0a3013e 0x6d256ec1130146 0x8840af8add0c42))) (q (q (w 0x1c844084add8446 0x1d2c2de874895bf 0x2b8e02f832e95c3 0xcb2572c15b031a) (w 0x29a6572818d14d2 0x161a573c0a312c9 0x17cc1118ae987d6 0x2bae16f8acb0bea)) (q (w 0xd72576c223149d 0x248c1ae4aef9596 0x36c49b49238bea 0x2ba42fa40db8012) (w 0x2bc616f8ae98be6 0xd72579c4710a05 0x7845214aeb95d6 0x27404c86a49487)))))) (q (q (q (q (q (w 0x106c210837c95eb 0xa401782688837 0x2be610d8a9a95ef 0x7ac16983d90e55) (w 0x17ac2f485970472 0x129a395c6030b32 0x101c27c4afb82a6 0x9a402f822c95fb)) (q (w 0x1666298859895ff 0x2c0615182a91581 0xfda581c03d0259 0x138c1de87290d76) (w 0x2c1e38085b8960b 0x17ca584c79309fd 0xef43bc4b0b8aea 0x2c3e1de8496961b))) (q (q (w 0x27ea588c42306f9 0x14fa4fdc6030abe 0x8342a543ab8756 0x2c4e25887788a7f) (w 0x20b258ac06502c5 0x26ca58bc6010c16 0x2c660d1861305ee 0x21ee285887b0bfd)) (q (w 0x10aa58dc47d0e99 0x165a58ec37306ee 0x17c1324b1f8de6 0x13342c385fa9643) (w 0xea40204b2386ee 0x2c865908268964b 0x2c9e1b889a51185 0x2ca615382a11581)))) (q (q (q (w 0x29ba595c4251521 0x2cb6196832f0442 0x1dea597c3a30081 0x226644c872f034a) (w 0xaba456c4c11159 0x1b42598c7930836 0x37c55f46d1848e 0x162628e8588957f)) (q (w 0x270a44cc899152d 0x180c34349c389ca 0x1c9e00687268d0f 0x27ba345c6010d15) (w 0x72c5354a978216 0x273627389cc94d7 0x28da449c4e51125 0x6c45424a378c02))) (q (q (w 0x2bf63078afc950b 0xf0a4f3c60f13cd 0x5d454e43c386ce 0x2a9e0d68aa6953b) (w 0x2baa261c37b0985 0x70c2bc4aeb8392 0x36e0ac80da8af3 0x266243ec60910f9)) (q (w 0x183c38f49998c02 0x28763048a1c8e3f 0x27e234ac6070d29 0x144c51849f98a2a) (w 0x1f3628a87cc9463 0x1cc20eac1ab03a9 0x180438b47318a26 0x2a8626f8aa08e2f))))) (q (q (q (q (w 0x1c7a57ec4df15f9 0x138c249471f89be 0x1cce30387328927 0x2632551c6071545) (w 0x182435a498d8c06 0x2cce12185868d6b 0x2aba59ac2df06b5 0x142c2944aaf8fb6)) (q (w 0x204c204874a966f 0x19c121822c9673 0xdc44584b3b8aa2 0x1ec0e882689163) (w 0x146c28e85a4967b 0x22c64588540967f 0x6324f5c06313d5 0x2d0e0508b41828e))) (q (q (w 0x13fa1dcc3b91095 0xdcc1bb84550856 0x154c03382289097 0x2a1c39f4b458aaa) (w 0x2d1e04f818e950f 0x162e2aa8a8f0b15 0x2c5a4c00d14f1 0x2d2e1468293155a)) (q (w 0xe225a6c3bd0a9d 0x13fc3f54b4f86e6 0x246659f891896a3 0x16062c0846113d1) (w 0x20f24f4c4d312ad 0x2aaa41ec8390b7a 0x2c00688c90b7a 0x6e241ec83d000e)))) (q (q (q (w 0x1464003800b001a 0x1d24205881096a7 0x211c2de884496ab 0x2d6611a895296af) (w 0x2af232ac6550d1d 0x554253468f8446 0x2d7631a86a896b7 0x17ca578c1c915e1)) (q (w 0x102c3434b5f88c2 0x2d7c50585ce96c3 0x91c2aa4a0b95d2 0x9ec3974b638b16) (w 0x22c64588ac696cb 0x1a2a5b3c3b30951 0xba238dc6010e36 0x141c0524b69857a))) (q (q (w 0x5744dc84a896d7 0x1d844c7811314fa 0x12a424e894c8953 0xdf41ce84e70e9a) (w 0x2943b084bd0976 0x255c5b5875911ba 0x1d8405288dd097a 0x12a60898a7c893b)) (q (w 0x1d84005800d0cf1 0x1b0a25dc761000e 0x20c4006800b000e 0x3400381b4929b) (w 0x2c0038910931f 0x9524dcc80b001a 0x205237fc5b50dfe 0x204253ec807077a))))))) (q (q (q (q (q (q (w 0x182c3174b6d810e 0x3400388cc96df 0x15c03c4b718016 0x21ca5b9c17302de) (w 0x13943bb4b758c16 0x65c39f44e589c6 0x2c0074b778326 0x2dc64128b7096f3)) (q (w 0x1962555c00d1555 0x180c2ff4a819502 0x2df6014818a96f7 0x8525bfc27906a9) (w 0x2e0618f8321009a 0x145c0f482d50375 0x42408781b49707 0x2e1e04a8806970b))) (q (q (w 0x5bc0b5807509b5 0xea405880409713 0x199c42687f28163 0x2e2e2af853e909b) (w 0xd7a4d9c2f91365 0x27c5224b8d8532 0x180c20587ac948b 0x7860f08268971f)) (q (w 0x22925c8c4b50d45 0x29a40c548a5867e 0x15ae206856a94d3 0x1aa25c9c049042d) (w 0x156a5cac4b7096a 0x2e4c12c4b97879a 0x11e44d74b9384aa 0x2e4625b8b90935f)))) (q (q (q (w 0xcb25ccc09f1499 0x8143134b9b858a 0x297e52f84f4973b 0x2e7e17d82f30c4d) (w 0x5245344ba18ada 0x23de0a288f69747 0x15c25d2c09f0319 0x1b9c2a5457187ba)) (q (w 0x2ea60a388d4974f 0x15ba5d5c13d0c29 0x2e9c5bd456f8ca6 0x10942d346538abe) (w 0x1f163e28658974f 0x106a371c52f0dc5 0x141c2818bad899e 0x2ec64b889a5175f))) (q (q (w 0x9a25d9c29b06bd 0x40c30a4bb580f6 0x2ee616c8900976f 0x2d725ddc24502d5) (w 0xac52e4b5d881a 0x297622f81728057 0x140c282841b016e 0x1414245841a816f)) (q (w 0x182450f4bbd8a06 0x24741f5837c977f 0x74c1734bc18b4e 0x5f41764bc385f6) (w 0x4e45d54bc584b6 0x74c5e3c61f1757 0x23a45e2833d03b2 0x1a0c33789b5063e))))) (q (q (q (q (w 0x2eda5e4c6590c62 0x74c34f4bb78202 0x2f2e102820b03b2 0x188a4c5c20d1315) (w 0x169a5e6c08f0112 0x10942824bcf8aea 0x2f0622d8bc097a3 0x2c425e9c8d30a05)) (q (w 0x100c1fa4b11883a 0x1adc35483c50702 0x1ade16f85f2878b 0x17642ee844b0b95) (w 0x286650c85728b97 0xdf25eac0951125 0x1ec41614bd78a7a 0x2f6613b83ba8f63))) (q (q (w 0x50e30e86450285 0x18760d780cf0f61 0xd0a322c28306ad 0x195616783438caa) (w 0x187a3d8c4b10bd9 0x101c3a34bdb85e2 0x193a2e6c5cd0e76 0x10244024bdd810a)) (q (w 0x2f7e27b84fb0962 0x99a43fc4b110fd 0xbf43ab4be1851e 0x9e442b4be385f2) (w 0x263e005898e97cb 0x23925f3c8870b39 0x15d43a248e583b6 0x20e45554be98e8e)))) (q (q (q (w 0x277629789dc9557 0x19e033855107a1 0x1cf21e8c2791549 0x10a22a8c74b0962) (w 0x2c4c3c3442987ca 0x2fae30a86e89627 0x27b25f6c14113ad 0x17a62f485ed07b6)) (q (w 0x5c24f6c3fd0175 0x22945ca4bef80e6 0x1c0068b7897e3 0x2fce16d872696f3) (w 0x2fd6001800502c5 0x29661f68a591629 0x2c5626280f102d9 0x2fde30682791365))) (q (q (w 0x2fe60a8814d1199 0x2f925fdca310b39 0x29640b84be58c22 0x2ff615e878a94b3) (w 0x12525ffc03b0255 0x4b224ac497076a 0x203a22dc45b08c6 0x622600c80d0abe)) (q (w 0x343554189828e 0x21da601c00b000e 0x30163d588331002 0x2702603c2b105d9) (w 0x9044c749c1841a 0x302e0ed8b369813 0x1f7a606ca1f107d 0x2d943c14c0f943e)))))) (q (q (q (q (q (w 0x7140e482ae96cb 0x1f4c04a87709823 0x6740cb87569827 0x6740d1874c982b) (w 0x2c003879a982f 0xa7c25d4c19801a 0x306e0cd81970e5a 0x1d62601c8351805)) (q (w 0x206460c4c1d88fa 0x102423e872c9833 0x307e27b84f9183a 0x2de2610c98f0655) (w 0x11f43b44c238e86 0x309e23e8754984b 0x13ec27b84b11671 0x307c2588c249673))) (q (q (w 0xa7c1558c029853 0x2ce66148b389857 0x13e460e840710b1 0x1d3242cc4e909ee) (w 0x1cb2614c19b0342 0x30a6614872f032e 0x1da2600cc011025 0x15440d0875b0962)) (q (w 0x5c423180f2985b 0xa7c1ac40f382d6 0x30c62ba8b44985f 0x2f7a619c40710e5) (w 0x2ce42a88821159a 0x10243a44acd983e 0x26644224b399022 0x21a449e4bdf908e)))) (q (q (q (w 0x30d63e48ae8927b 0x267261bc5311279 0x17dc2e7858508ae 0x178458f45858bea) (w 0x14c443e871f10d2 0x29545bc4b1f880e 0xaba5bcc19b0e86 0x2fec2cd42af848e)) (q (w 0x9ec4438a9297f7 0x2f9e2988be6910f 0x1d143a3855f0b31 0x2d5c5464c398e96) (w 0x1a1a61dc845107e 0x25b41144687882a 0x29fe04b8a7e92db 0x2c25b6cb6d0e91))) (q (q (w 0x93442640b18046 0x12a608684a8909b 0x30aa5c1c1ab1705 0x138c5694c2b854a) (w 0x15de1bc857695a7 0x223a61ec30b06b9 0x180c2b5488f8c22 0x26be26f89ae8ad7)) (q (w 0x30522ccc6090b31 0x7242c04c1b9836 0x212e229884a8b03 0x2d624a9c1ad12a5) (w 0x14542b74b59835a 0x15c628a85708adf 0x28625e5c1af1795 0x6bc34f4a198a2a))))) (q (q (q (q (w 0x21fe302887e8d3f 0x297a54ac4e71529 0x18045fd4a5f8c16 0xd46308835097f7) (w 0x26ba593c375164d 0x18143d849af8c16 0x2c3e2718b0e8f63 0x26ca5ecc60d17b1)) (q (w 0x180c3d649b38c1a 0x2f0659f8bc08f5b 0x125226ec4dd10fd 0x137c1e2449589c6) (w 0x137e20483f6878b 0x308243fc243131d 0x157c4134c218e4e 0x31062b181ba987f))) (q (q (w 0x140a621cba91199 0x141a52ec4cf14ba 0x122c3314c45934a 0x25d42fa4c478a06) (w 0x1ec0c749758a06 0x2636205898c9893 0x4d2458c8b11231 0x2f7a625c507164a)) (q (w 0xb3c3984c4d986e 0x14a401080ea989f 0x3ae28588428043 0x2632395c9f90e55) (w 0x2bfc132498d84f6 0x3146149836095ff 0x25d2629c1d11295 0xa941ac497589aa)))) (q (q (q (w 0x14c447d8c3898ab 0x30e60da858a91f7 0x315e60a8c170ee5 0x96a62cc1a10e6d) (w 0x2b6a1e8c25507a2 0x1d52562cac5034a 0x27e262dc7cf0346 0x15742fc4c5d85a6)) (q (w 0x1f4c5f6880498bf 0x318e62c875698c3 0x5ba632c0e70255 0x319e073803d1422) (w 0x1dda5cbc225172d 0x1292634c7e7033a 0x6743524c6b8996 0xf405d4c6d9196))) (q (q (w 0x31c61ce838898df 0x19123d4c7a91255 0x214c1be4645860a 0x31ce2c08c3090a7) (w 0xe7e1cf83a30261 0xfe29e803f0761 0xec60d281a30e59 0x31d63c08b0f0eed)) (q (w 0x1f9c63bc50b1699 0x1dfc0ce87ee98f3 0x75615b81d498f7 0x13943bc84e71009) (w 0x31f6342832289cb 0x31fe3bf84e71015 0x32063c184e7101d 0x320e3a684e70eb1)))))))) (q (q (q (q (q (q (q (w 0x321640e84e3101d 0x2792643c4e30e79 0x204a4f2cadf09c6 0x1612644c78709ce) (w 0x12fc2fb85870392 0x139c4084585814a 0x268c48a850b1917 0x157c2cb86f3124a)) (q (w 0x139c40649158bfa 0x322c3c244e78f02 0x1a5c21681dc924b 0x165c1d986f30942) (w 0x17f429885bd122a 0x245649284e70abe 0x214a645c1d11641 0x27d2429c481090a))) (q (q (w 0x168a38ac7150a36 0x1f524fac51b0a3a 0x204a646c7d309c6 0x1efa647c82109c6) (w 0x1cea3dec7bd09c6 0xf3425047bf990e 0x1bdc4ab4c87933a 0x1282648c5030def)) (q (w 0x1a5c0ee842d0e2a 0x32242de85db0e12 0x121423885fd06c6 0x320c17e8c7f12ae) (w 0x139c05284ff090e 0x27544ce41dd924a 0x17dc4de85848943 0xbbc5b44585814a)))) (q (q (q (w 0x27fc493471581ea 0x77423884651902 0x139c49280a509fe 0x10e43c98c8083bb) (w 0x7741fe84a1122a 0x278a0eecc7f014a 0x139e4ab85f708ca 0x1e4c2c24915814a)) (q (w 0x245427f84a10872 0x31fc05281dd1912 0x255c23286de83bb 0x29463f81dd0a06) (w 0x161628280a483bb 0x77631581dd09c9 0x2da236fc2a1131d 0x774272486b90d6))) (q (q (w 0x13962fe894483bb 0x29a248ac0871319 0x44c4f7492582be 0x26360a28170924f) (w 0x275640684e31035 0x1614315867d13d1 0x2b741994585814a 0x27be15a889e93c7)) (q (w 0x2d1a2c2c58516d5 0x2afc0c549ff821a 0x2dae089846e94d3 0x2daa61cc1bf1871) (w 0x77421f86e1070e 0x2dae052848506e6 0x138e40884e3103d 0x30e263fc38708dd))))) (q (q (q (q (w 0x5741d04c398372 0x249649281dc8743 0x772640c19f001d 0x7fc0584c838cba) (w 0x43445b88bb025e 0x161405284fd03ba 0x63c016846e9177 0x276a644c1dd0226)) (q (w 0x11ba649c0a50cfa 0x29427e81dd14d2 0x2b546414c958b0a 0x237256ac1dd0142) (w 0x2b5408687bd0a8a 0x325407a811116d6 0x10841ce8c850f7e 0x27540ee8c93083e))) (q (q (w 0x2a0a2a2c585014a 0x11c44944ad583a2 0xbf43e18503190a 0x19f42c283fd014a) (w 0x23440524929991e 0x44408986e096d7 0x32444944c8383ba 0x16140528b6b11ba)) (q (w 0x15162a2867d13aa 0x292163c2c706b9 0x276c28149298a06 0x324e26a850293ab) (w 0x18ac28184650941 0x12862a28585014a 0x1a540cf8bad0f7d 0x1614052833913ca)))) (q (q (q (w 0x323433e8c8f0956 0x18cc510454585fa 0x151423389db083e 0xf9405284a10cfa) (w 0x127405284c10b0a 0x155c09b895e88cf 0x16d407a85090316 0x1a0c318869716d2)) (q (w 0x12042ed87130e12 0x279415e892908e2 0x2942fe82fd09c6 0x119c250858503ba) (w 0x1276646867d11ba 0x77449484651419 0x24d2233c467093a 0x25bc0c6449d93a2))) (q (q (w 0x1b842a2c70b09c7 0x32143c984551912 0x271c2ae84e50a62 0x13f41f2888512d2) (w 0x7742c280a50956 0x115617e867d0942 0x9ec12b8c831891 0x1ef410182270cde)) (q (w 0x15643898c850f7e 0x1e4c20d83e711fe 0x12044ab88830bb6 0x161405285fd08e2) (w 0x279433e84a103ba 0xbf44f284551252 0x24942338c8f11ba 0x119e5b5845588ce)))))) (q (q (q (q (q (w 0x4340c581651175 0x115622a846703ba 0x1612233c575138d 0x139622a80a51922) (w 0xe7464a85451905 0x29427288d312d2 0x128422a858503ba 0x238427241dd8cfa)) (q (w 0x7740528455097e 0x211a0eec869014b 0x1cf222ac6090c02 0x2945f6864f010a) (w 0x1d2a250c0a518c2 0x2ddc3bd44e5810a 0x201a2abcc290eba 0x6743f8458598d2))) (q (q (w 0x6743f445db904e 0x1f9c0d2873a8bfb 0x6943f4462b900e 0x6943a2467d8e7a) (w 0x17f62fe87788d2b 0x276a2edc5db0f01 0xdcc26d46979186 0x1a5441346e186e2)) (q (w 0x1d740cf873e8d2b 0x19b412d43b18762 0x2052336c0a503b6 0xf9450045fd8bfa) (w 0xbec0eb82ea8e27 0x1efe61f88288f7b 0x21a640284071039 0x268a441c30b18a1)))) (q (q (q (w 0x2f543bd48bb877a 0x108428348dd902a 0x1ddc0cc873a91ff 0x18343f949258fce) (w 0x25c05d49298c12 0x25be14e826892bf 0xe9a4e8c0e71449 0x101c3c149e58aea)) (q (w 0x2646364a018eee 0xec463187ea941b 0x2dae304883e944b 0x2dc25bbc60b100d) (w 0x182c4134bad8c16 0x294139820d1853 0x31263058814987f 0x155a628cb8d0aad))) (q (q (w 0x18343fb4c619292 0x2543364c638c02 0x320e552866c98d3 0x141a642c1491169) (w 0x101c41f4c89890e 0x2941fd83f9077a 0x1efe3df882c991b 0x2af2647c2210369)) (q (w 0x2a4412b4c9184da 0x31a66348782992b 0xd5a64bc12302d5 0x2944cd4c919922) (w 0x2c3658687809337 0x284a36fc2a70dbd 0x326e4798c998aea 0x60a0bfc0a502fd))))) (q (q (q (q (w 0x29427d4183814a 0x13de05284f689f7 0x6120c0c0a50301 0x29424b4185814a) (w 0x13e605284f8892f 0x126227ac0a509e9 0x29444e4499814a 0xfde05283f6913b)) (q (w 0xfd21fcc0a507f1 0x2941fd43f5814a 0x193e052864e87f7 0x2662438c0a510e1) (w 0x29436a4999814a 0x26de05289b68dab 0x1c5a437c0a510dd 0x29432c4717814a))) (q (q (w 0x1c9605287248cb3 0x1ca24d8c0a51361 0x2942ff4729814a 0x26d605289b48bff) (w 0x2024ebc0a513ad 0x2941394081814a 0x1cce052873284e7 0x2a8a439c0a510e5)) (q (w 0x2944fd4aa3814a 0x21ee052887a93f7 0x2c624bec0a512f9 0x2943174b19814a) (w 0x21f6052887c8c5f 0x1c6a38ec0a50e39 0x2943c5471b814a 0x26ce05289b28f17)))) (q (q (q (w 0x2dd25c7c0a5171d 0x2945b74b75814a 0x2dee0528b7a96df 0x262a329c0a50ca5) (w 0x2943d6498b814a 0x215e05288568f5b 0x297a5e4c0a51791 0x2945404a5f814a)) (q (w 0x239605288e49503 0x2f723e2c0a50f89 0x29460f4bdd814a 0x21660528858983f) (w 0x267a5fbc0a517ed 0x2945f2499f814a 0x2ff60528bfc97cb 0x30da626c0a51899))) (q (q (w 0x2945ef4c37814a 0x2c7e0528b1e97bf 0x137a443c0a5110d 0x29456644df814a) (w 0x24f6052893c959b 0x30ca3d4c0a50f51 0x29450a4c33814a 0x2f9e0528be6942b)) (q (w 0x14325f6c0a517d9 0xac13340a5814a 0x2140c1402b84ca 0x11d423d86a88a1b) (w 0x44c08886a688eb 0x141a23dcb41031e 0x327e3e18c9d9782 0x13e2650c09507f1))))))) (q (q (q (q (q (q (w 0x19fa651c3ff095e 0x29d2062c44f018a 0x324026801d03d2 0x60c0c0825904ae) (w 0xd5416988890cde 0x1a9a064c69b06ae 0x62454b818b028a 0x26c04b86a6889f)) (q (w 0x694227874894eb 0x6743c281a30ece 0x28445888c6e994b 0x4346524c6f89ae) (w 0x6740d187850ece 0x6840868766994b 0x1a9a653cba90e92 0x11ea654c10b020e))) (q (q (w 0x1d9c0d0874914ea 0x329e0888ca71952 0x10dc221844710cd 0xbb415d80010d82) (w 0x1c240c2808f03b6 0x19640ee864d0d06 0x1ebc401899b0e52 0x183c09b878501ea)) (q (w 0x2e40928360886f 0x1d243fa8aa91957 0x30bc1528aaa995b 0x48409180ef0172) (w 0x10dc25581728243 0x1d9c09082ab108a 0x32b43e58cab0fea 0x5440a987e1103e)))) (q (q (q (w 0x1fd4022806d00ba 0x2aaa21bc7490ece 0xa9409a8cab8612 0x2e40b98851053e) (w 0x32b641c81210176 0xa94657ca551555 0xc2c6554cb180e6 0x32c4659c3591957)) (q (w 0xa40128cad00e6 0x1fd406b84370d4e 0x1a9a21bc7490ece 0x32b6036810f0212) (w 0x486656812102d5 0x2aac656c0ef02d5 0x2be65980af054a 0x2bc0398c97185d))) (q (q (w 0x1d9c3a484370242 0x329c3c281970336 0x2aaa057cca50fea 0x32ac090c0ef18aa) (w 0x31560b58a57086f 0x10dc09580b306b1 0x1d2452b8cab18aa 0x1fd40c587850336)) (q (w 0x32ba059c0af194a 0x484655812b0076 0x214406041219956 0x295c0904437825a) (w 0x2ffe5ff8aaa8243 0x1fd40cd81210e91 0x2392090c0af194a 0x242c305884504f6))))) (q (q (q (q (w 0x28c3e5835d1956 0x51422786a70e92 0x1e140c7805d00f6 0x32943fa80b30242) (w 0x29d40c740b3815e 0x1d24090c18b028a 0x1d9c0cb81a10f0a 0x1962057c0af0166)) (q (w 0x6160c280b39112 0x113e4b88957175d 0x325e4158c559072 0x27a42824ca5815e) (w 0x329e057882b1072 0x28c1f4898d0d4d 0x20ac23d89570142 0x1d240c98785015e))) (q (q (w 0x329c4288767194a 0x1824472498d9072 0x64c3c2847b00f6 0x26343e5827b0ece) (w 0x1f0a4c6cca50e92 0x26344228ca79072 0x20e44f480af1056 0xfe24c6c0af1056)) (q (w 0x2db412c8a930a4a 0x32be408874904f6 0x212430185311525 0x77437989d909aa) (w 0x135442486030e92 0x211440880af1056 0x32944c685030d2e 0x2636057882b1072)))) (q (q (q (w 0x329641c89db0a09 0x2634057882b164e 0x1e4c24589d49963 0x20ac41c8b271962) (w 0x4b24eac98d015e 0x121c658c50302ca 0x28ce0ad8a32996b 0x269265bccab06b9)) (q (w 0x2bc415883915b2 0x4a61ae898d0252 0x1aec33786f3195d 0x32be394865903ba) (w 0xd7c146829f0f96 0x1824094850707fa 0x2bc415835d1956 0x4a64ea8845131a))) (q (q (w 0x20aa14fc3e70ab1 0xd424c6c0af09aa 0x19640ee869b0e32 0x28ca1a8c6070672) (w 0x1eb44db88410562 0x62c07a8ca905f2 0x20dc1a887e10292 0x181c25587af1006)) (q (w 0xe2c0cc87851092 0x2c9c4228289131a 0x2bc415883913b6 0x22cc1fe81290fea) (w 0x2bc415883913b6 0x20e45d848b38e92 0x22cc4c6c0af1056 0x275617c87f49167)))))) (q (q (q (q (q (w 0x27aa519c8eb1361 0x49c06049eb8012 0x1e12654c07502da 0x26343a48199116a) (w 0x211265cc1290fea 0x269420c860d195e 0x20e4282850307fa 0x1f2c45980af1056)) (q (w 0x5140a386a71566 0x1d240cc87851972 0x106609487f5131a 0x2e9406b8af70d4d) (w 0x1d240ca8785168e 0x9b420c8767033e 0x1a5a459c1290fea 0x21142128bd11782))) (q (q (w 0x9b445987cb04f2 0x1d24057882b1072 0x1fd420c8767033e 0x80c19448b38252) (w 0x1ec53a80d904ae 0x1f840a48a4d1532 0x17fc34988d90db2 0x1e140cf874903ba)) (q (w 0x181c20c8767032a 0x1d9c18381290fea 0xca609487f50832 0x7743798c5f0b35) (w 0xff420d845d0c22 0x2f442828503108a 0x20e4194884909aa 0x67c3a480af1056)))) (q (q (q (w 0x4a43fa84190ece 0x2de26a80b68653 0x212419c8c7d0db1 0xbdc1358203016e) (w 0x4dc353802f15ee 0x2e645d280d70fc2 0xca4139809f168e 0x67c3a488391166)) (q (w 0x10643b381950f0a 0x2bc41581290fea 0x2dc036895e816f 0x2ebc4ed84fd075a) (w 0x6543c2819f0e92 0x4a43fa84190ece 0xca641c80af1056 0x2dc036814702d9))) (q (q (w 0xca4282841b08be 0x67c3c28749175e 0x1fd420c8767032a 0x20e4057882b0252) (w 0x2de10689b4815f 0x1d5a094c38908dd 0x16f43fb43298326 0x117655f846e8833)) (q (w 0x117e08981111195 0x15ca36cc1d114e5 0xf841e748b397d6 0x2c0038b4887c3) (w 0x2636565890e92bf 0x2b0a539c2bd0fbd 0x8244594a758c1a 0xaf437f48b38422))))) (q (q (q (q (w 0x8dc19146ff83b6 0x255c4844b49847e 0x71c0e58a749733 0x13441b14a75839a) (w 0x318c53a8b9917d7 0x2f4a5ccc9291212 0x242453a8bd39186 0x24266318b991252)) (q (w 0x241e1fb89071399 0x6022b4c1dd0ad1 0x1c0439249298106 0x88c6484a758b6a) (w 0x317e37c85fe9733 0x1f9a631c371138d 0x1be444d4c7d85f2 0x2f8244dc5ff0ad2))) (q (q (w 0x197c4d84be18436 0x277e4ef86588cbf 0x32be04e8033017d 0x311a316c62d0bfd) (w 0x13da65ccb2713b6 0xa40964cbb8962 0x27b603d89ec997b 0x107603a841d0181)) (q (w 0x17fa65fc0e702d9 0x7743914cc18dce 0x13e2301c55f0c06 0x123447f4723882a) (w 0x33165de88d31987 0x13ea33ac2cf0ce9 0x273c2cd4cc7880e 0x282a4e7c4150e46)))) (q (q (q (w 0x332610c8ae905b6 0x1ca2343c2890d0d 0xef43164ccb8d76 0xcb43b6832a8c5b) (w 0x333635b835c8edb 0x15622f7ca330bdd 0x8244a045598406 0x6041918049002e)) (q (w 0x231c394864d13ae 0x21448343239362 0x101420086a8920f 0xd740fc8c089283) (w 0x2cc0c04a3386be 0x2f4c5f589569813 0x15661d98558999f 0x1c722f7c3390bdd))) (q (q (w 0x107c3594cd18b7a 0x17341de890699a7 0x241e3a3883f101e 0x26c266acaf11415) (w 0x33042a74cd79212 0x336617c87ce9983 0x1f7a66dc66f0cb1 0x1faa66ec81d0282)) (q (w 0xf742b74c15982a 0x3386113832e99bf 0x338e484890b1235 0x7244874ce59982) (w 0x16d406881d499cf 0x225c2de804b12fa 0x17cc08288d9105a 0x11844d885ff1502)))))))))) (q (q (q (q (q (q (w 0x1fec11881c919c6 0x1f5c1068ce51046 0x9b4123824119ce 0x20aa0eac82b104e) (w 0x209c3e081d50a16 0x8c61208ce683ab 0x20b42de83390c05 0x1f5c41584610be6)) (q (w 0xa3441487eb0462 0x72412381d50522 0x14fc3e041d5904e 0x229c2f982650aba) (w 0x16d42dd85bd105a 0x2a8a118c1051312 0x142c11842418406 0xaf444f823183a2))) (q (q (w 0x338c32c86831362 0x11863f5882703aa 0xbbc54182bd0461 0x1964341846106b6) (w 0x209c0ea8ce31362 0x8c467387d68463 0x142c3df854a8463 0x2d7c4d889891232)) (q (w 0x338c11882030486 0x75441381c30392 0xaf44da41d59056 0x95613c82548463) (w 0x2a02230c2fd0e59 0x180e3f08841041a 0x2edc19083350c3d 0x2eac5ed47c182fa)))) (q (q (q (w 0x1a7c3e089d7136e 0xd1c48486590c62 0x1f0611d8cde8d3f 0x240b087a3126d) (w 0xa841538aaa8f47 0x7e416f8aaa8ff7 0x2d6a453c35f06ba 0x253c2134b5b8996)) (q (w 0x2f3c0fe88aa884f 0x22ae135827283fb 0xcbc1ae89431465 0x26341ae494f8292) (w 0x337e4b4879697b7 0x2f3a671c4d50a09 0x7f666f81fd1392 0x32624e4c0ef0b9d))) (q (q (w 0xeb435f49e593ca 0x5aa35fc12b025e 0x12342be4c99829a 0x89c55d448d8916) (w 0x17dc1f085528afb 0x1b522bec57d0aea 0x21445e046d5880e 0x1c9e14887269577)) (q (w 0x325253ac50b14e9 0x65460a4bc1909a 0x305662b875d0ef6 0x206a14fc3df053d) (w 0x10fa1efc81f151a 0x2c4c3bd445788ae 0x31ee63d88249627 0x17362e68a871051))))) (q (q (q (q (w 0x224a64ac2230aa9 0x182c3eb40b38166 0x300a61fcc3f1127 0x18043da4ce58c12) (w 0x33ae300884899d3 0x1fd2676c60b0e7d 0x29d648487f114ea 0xb2a4f1c15f13c5)) (q (w 0x2f5c567497992f2 0x131e2638362959f 0x2f5e25f89571611 0x2cce5998ce70b0d) (w 0x21fa273c4e70a05 0xddc2bb487f8a3a 0x2a6e10f8a9a8aef 0x2dfa45cc6071171))) (q (q (w 0x183c39146118c22 0x2dfe3028cba8e47 0x191265dc60f198d 0x2cfc55d46458c1a) (w 0x269e4fa89a69577 0x284a42ac9f510a9 0xdc43894a1391e6 0x22560d688948e27)) (q (w 0xfa5f3c60917cd 0x434094403f86e6 0x109e1b98426998f 0x285258fc60f163d) (w 0x6b445946138c26 0x23ee30588fa9167 0x332250ac4551899 0x18340524c4d8446)))) (q (q (q (w 0xd1c4848354814b 0x18363048c3686ab 0x3342389c3790e25 0x181c2f74c378c02) (w 0x181e5b58c0c8bdf 0xfa307c60f1865 0xddc213403f8846 0x109e27e86f68847)) (q (w 0x1a27ec9091905 0x62a37bc30b0612 0x9b45da4c0d8296 0x30ce08082c2976b) (w 0x29c2641ca551465 0x10e45eb4a71867a 0x90e121891897af 0x16c624c85b11699))) (q (q (w 0x2b02664c6011041 0x1f8a668cc23010a 0x23cc6104cef8c02 0x3ce02a80f29843) (w 0x13341af85cf1869 0x18243ef4cf191ae 0x1396272878699e7 0x1d6a62dcc5b0fad)) (q (w 0x3f44db4cf581fa 0x33de3bd875d05fa 0x33e60b1805702e5 0x21ba67dc2f70ea9) (w 0x5043e94cfd85fa 0x2ad267fc777100a 0x1740b1421b8436 0x1400480a69a03)))))) (q (q (q (q (q (w 0x3416589862e9a07 0x341e0cd84090c5d 0x3426392885d143d 0x246c41485311459) (w 0x342e17c87f2945b 0x18a62fb862906b5 0x2164686c8bf0e51 0x343e17c88b890b3)) (q (w 0x2a1e1fb8aa1150d 0x2742632c10918c9 0x34143bd4d1190c6 0x1f3c04280b29a0b) (w 0x24243f487e70e6e 0x2e1c3bd4d138ee6 0x34562588812970f 0x345e3c18095101d))) (q (q (w 0x1b52686c9091a19 0x33e40b746d585fa 0x345668a880499f3 0x155a14bc2970e4d) (w 0x21fc2ad472794aa 0x31743d8487f8aa6 0x21523d8c47308f2 0x3d44ae4c5d9456)) (q (w 0x22aa68cc19117c6 0x1f9a455c1d103b6 0x1f7a68dc7f3080e 0x100c5ca4d1d880e) (w 0x225268fc4f709f6 0xc8418f804d0466 0x22562388c928643 0x24fa64cc0e71931)))) (q (q (q (w 0x24fe26a8c93123e 0x169c297855d1289 0x294456049458b52 0x1dfc4ed4d219652) (w 0xeee1dd87f09a47 0x724692c5cf0be5 0x91e52d84cd048e 0x2a7a52dc3bd07ed)) (q (w 0xb740964a9f8abe 0x1fbc4694d278266 0x34ae10687c49a53 0x192446289bb16d1) (w 0x1fa40cc873c8c93 0xdcc2e785f49a5b 0x17fc37385489a5f 0x24243f487f1077a))) (q (q (w 0x34ce13c859a9a63 0x2d82010c0210a4d 0x2d863f98737109a 0x19b269ac2df0be9) (w 0x152269bc20b011a 0x14a269cc3d307b6 0x1c720f7c1ef03d2 0x142c3ee471d8c0a)) (q (w 0x34f6106888a9a77 0x28ba69fc3970189 0x2e945228ab3020e 0x199410b4a2f968e) (w 0x350666186b2948b 0x27ce2ba89f308cd 0x2d3402683830cfd 0x34e41c68433085e))))) (q (w 0x124c2858b0f07f6 0x1b9c35c83bd14b6 0xe3639486cd0bfe 0x5e41fc838f09e9) (w 0x1ca431786b9117e 0x1aca33fc4030bfe 0x6a1c7c3164e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,886396503889432470876431417416),(21,128104917229738),(28,7969898747490334834823),(31,72845750544066088493457553),(41,129660024460957366941220875),(44,792727552393306248),(51,15906463915),(55,95118091780235),(64,1504246261308596231),(82,1139531657909903416),(87,933921),(88,114910240563337),(89,4722776342873476685838),(91,4722848400468722704410),(98,16617236399593237087901235419493253126),(100,589390329183402365469699661432475378507790),(109,128657558593683),(113,64383048328715367900954771),(117,1135035757280256099),(121,6641521504450736414859),(130,3416435),(144,87421241925746),(148,972892981655945350),(161,222849156487367540645478612998),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(194,576477796478664718),(196,87421241925771),(212,80273610948643),(217,8412526042313250930856),(218,94018043199622),(219,842266598605668486),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,1139540462862491827),(234,128657894252640),(238,3383424),(240,792729753027199111),(241,11275657350),(247,196819158507561),(249,96218677174414),(250,12416508038),(254,76473450479729097831727248),(256,65289669010057027776749704),(265,10994520702001000833034),(266,10994736874783114616842),(267,10994736881380184383498),(269,1058442681200779432),(276,837765199746654346),(277,1053937981860438154),(278,1053944578930204810),(279,117581687070618017579352148),(280,576523978181787674),(288,770184260119650354),(289,1085464278830768296),(291,139103321858221),(298,11142342363015744405542),(313,1425454),(325,2271877479334687806636249575604240),(331,8892357563211104788655),(335,129206643695786),(343,8855504605810728960144),(353,11289920815357093109778),(355,106115355795602),(356,12483723443),(357,12081062034),(383,96718788228419618550841369),(391,128655746220089),(393,12416557208),(400,52174349017582079009859655311515041832),(401,11693206324639258850398830625206598190873434079250),(404,7084234306634415071249),(417,307039355139028688265558687778),(424,2535581005131877314506286954930210),(426,1441187618913386528),(433,139104395952333),(439,14794739153262386675778),(450,1468216364308684806),(454,21269980674612468855732192019950616590),(460,206715971444761),(463,7416487435122425118868),(464,1058466873409265803),(466,1139543212648243401),(467,132506990485680),(469,131957033476264),(472,1008889889078911009),(474,2332724719933924086383570313297926),(476,901257829322032526695904673803),(477,96722699510158334359896096),(481,262473514573395310948597170186),(482,555396320233978627924627152200630601793546),(483,1139539913509396685),(488,91280983642259673844105254),(495,13651644576712425685042),(496,121510666264714),(506,1504246261309063238),(507,1504246261309063182),(508,1504246261309030414),(509,1504245711217672206),(524,1135012667066310720),(525,1026944424327389329),(526,1085480221950484616),(529,131955892592849),(531,1139536065151574225),(532,1008927826593251472),(538,1522266157712302098),(539,4624936612328326437093035213947016),(551,15302664337),(554,16913399937),(555,134704805863570),(557,995412625906122888),(558,995414278193504406),(559,864778549764112448),(560,83572547854352),(563,9335137998015014060236),(570,123314123386405014953541657),(573,10671472754),(582,9335110972568892022937),(585,4722848418613416312911),(586,57491443542417847953778846112267059206),(587,1558296054712582170),(588,1558295504352788506),(589,14698373298),(590,111833755868118620042059826),(592,539798077492276666531037044758),(596,87421308977176),(604,307039356319764441765379637314),(605,810742502202212376),(609,139102919499930),(611,139104395944141),(622,563013731606028348),(623,12322861933837510909966),(624,1288082821822488590),(625,1058470167917576331),(626,9297870661063897899023),(627,1139536065151598811),(629,15839617226),(632,15772115083),(634,12987084341976316444752),(635,12987084341976316444704),(636,12987084341976316379168),(637,12987084341976047943712),(638,864777994169081898),(646,10551893412126692392977),(671,13355929156955920621615),(672,15638003880),(674,129207784169611),(680,9298140877039728304144),(683,1008893188151312417),(684,129758143275051),(692,576496490189815840),(693,13577366650333038387277),(695,277331515939561726010775109666),(696,307042076882487431396084695084),(697,13429788193594314162220),(699,1085496718383653069),(700,132506923172013),(701,139103993299149),(702,76473450479738995181314207),(703,1139536065151607001),(704,16980517037),(706,1008911880251097121),(707,1080994218401956012),(708,1135037413930541228),(709,9298240006267967209642),(716,202317723697200),(728,60154584807748857885839356254906302490),(729,11031603344631304355874),(741,931043344366755119139970809908),(742,131956428898385),(743,16443408564),(749,8634085138376321482785),(756,4237315833064222388369022851401518292576829506),(759,563009333223759931),(766,8265123235304366096417),(767,3473536),(769,70729023212774654361329702),(771,13873032535990797680696),(774,7584022584),(775,508960090113040416),(776,11806425149670160719904),(777,4169401058205087760416),(778,14351864145614343323654),(779,14698143886),(780,14499438098204019736582),(781,716154810164428846),(782,282270278373146871828672757766),(783,14315123789751604543522),(784,1053962719663906954),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,911200341589567195945001427024),(789,1008911879311573025),(790,4722852930459380867114),(791,576514084792041504),(792,3547451),(793,1135039063399211201),(794,123616834470152191827386402),(795,3350797),(798,8560226104488653357120),(800,3514649),(801,3547417),(802,1441187617638187025),(803,3383583),(804,10589300389802106380310),(806,3514655),(807,576478346570022926),(809,563012083009732650),(810,307039355139028687715802873890),(811,14499591248083033849922),(812,3539072),(813,3187015),(814,96217939001483),(815,576524531696025650),(817,1085492869623152852),(819,1080943079768596527),(822,70371898638350),(823,3547439),(824,24025776169),(825,3186995),(826,2312442301262406305528384630046738),(828,684627416971264024),(829,170435509944342),(830,8043645186437167136801),(831,38689205310393034570194971),(833,3547447),(834,2629947),(835,111225787599529899735916561),(837,1711436585595797564),(839,129205167063215),(840,80273610948709),(842,8634085111984552419361),(843,1085492869623161048),(844,3449191),(845,3547457),(846,14647165200672710262850),(847,1115127105272572521701011130259565041342824454),(848,3318099),(849,14942313105852063088706),(850,711649014735487006),(851,80273610948722),(852,15052993570294320398402),(853,1080944184179867760),(855,12953518129),(857,1026944424931451080),(858,61147003104703472063191119724500549698),(859,139104060121269),(860,3481935),(861,3514703),(863,68916926097749931902288020),(865,1053922586415644778),(868,316941969902793790644325449754),(869,3416411),(870,3514715),(871,111838108835827811588194388),(872,130307833077937),(874,508960089508675609),(875,1008912431483453486),(876,788223402808057895),(879,8892357570357997478059),(880,1135030266232520905),(881,132502963200105),(882,2973999),(883,3481963),(888,13577668425045861343312),(890,7464508634274631352189177108955216),(891,8412584594056007590023),(892,3481969),(893,96218677100678),(894,14698143891),(895,35063091961346401560289322),(896,3449203),(897,2515308503280075497729613917339700),(899,563003285842886688),(901,129207784136843),(902,76171219020309195453202601),(903,1053947873639292992),(905,16175046861),(906,1396217599444803643),(907,4612208498113818460225),(909,68727195009084),(910,563013732344275036),(911,508960090381549647),(912,138546317779022),(913,12987016787981905428497),(914,3440768),(915,8265010639266368323617),(916,3506304),(917,2329668603827925542803029412029136331589442111276283396130),(920,31737402160198258094604322),(921,562985691509030944),(936,12953485464),(950,1053945129088696492),(964,1085495067505197165),(965,576493741612089370),(967,837749804301860922),(969,1085492869623087313),(971,1139543212648317098),(973,981864992377716826),(975,1008908578830680115),(977,128657558823059),(978,125903880405126),(980,4722659247634904252433),(982,563012083009585200),(984,4237311748180376987190259328016845738881646626),(986,1135006073687965820),(987,129205167038618),(988,139104396075228),(990,20804083734),(991,9298240005718076661856),(992,277331515939638287204775952418),(993,132506453811420),(994,576493741612023834),(995,125359158419656),(996,139104596926637),(998,309520375071023889232731373602),(1021,1085473625149415538),(1054,1135006073687965813),(1061,1080987619922960528),(1062,1080969473349263407),(1063,24025825315),(1064,125359158403281),(1065,9335137994166656245968),(1066,132506990543048),(1067,576496490458251296),(1068,8855121772899199582240),(1069,12550815771),(1070,3449209),(1071,3088705),(1072,8264979067335235330075),(1073,125358889861273),(1074,3023151),(1075,206715971575896),(1076,1080983763846643793),(1077,1697920285397155862),(1078,9298240006267967611082),(1079,70376529526840),(1080,576514084792107040),(1081,576514084523606048),(1082,8855148803293056737310),(1083,2028448957264014187371642338213922),(1084,3481959),(1085,576523981403242534),(1086,7785554008),(1087,1058470170803470504),(1088,8264857500385557954656),(1089,106114617516185),(1090,12550660243),(1091,4722875446807444709393),(1092,3547423),(1093,166029477404714),(1094,2515288693821595256373964144181282),(1095,11806425149669892284448),(1096,8670739917045080899614),(1097,123157785616442),(1098,16980385881),(1099,11142315338119512449038),(1100,1008911880251637793),(1101,38689795592693143612817440),(1102,124523528821360612035919904),(1103,170428664791078),(1104,9298244509318241714380),(1105,1711436585125765173),(1106,123617277192009961460531234),(1107,134703127822450),(1108,8154325639884241059904),(1109,11409670183),(1110,125359426855066),(1111,1139543212648317130),(1112,9298244509314483323048),(1113,20605305834445075151186452002658992134),(1114,10671571097),(1115,10671562894),(1116,11806479192865622130720),(1117,109412398870107956041179215),(1118,76168193357941247314985006),(1119,3514721),(1120,132504104665257),(1121,132506252411081),(1122,3449143),(1123,3416379),(1124,1134987379708313724),(1125,864771402066083904),(1126,1008886590141939808),(1127,837756952268292154),(1128,15101296793),(1129,1139536065151606984),(1130,87421510361227),(1131,139102986444973),(1132,3481903),(1133,7822338331537795268742),(1134,5801323809674264364125649811922976),(1135,13872528067409711112248),(1136,16980418780),(1137,2547999),(1138,70371965788174),(1139,12953444525),(1140,1414199006430928938),(1141,3416445),(1142,123158187999289),(1143,14315123807345938333762),(1144,9334921798841869369497),(1145,2072805),(1146,869297542688546940),(1147,10671562899),(1148,16980344949),(1149,911200040096166680829572685872),(1150,1134993975368638494),(1151,123709555286161),(1152,132504104665263),(1153,15101264077),(1154,9335137992517120303182),(1155,4868357704340248473414348109504538),(1156,1572993),(1157,16174817453),(1158,196820165247014),(1159,12550832298),(1160,80273610948686),(1161,1053929181941620766),(1162,37783101309046414865981457),(1163,1053965465825337440),(1164,132506990280872),(1165,16107962497),(1166,132505715417264),(1167,15101296841),(1168,12953526441),(1169,139102986444952),(1170,864777999538044961),(1171,10671497351),(1172,10551749296938616569873),(1173,96718788228417968880746513),(1174,118757322809415),(1175,14698143897),(1176,170426852646934),(1177,115462009700441),(1178,1666400589322010674),(1179,1053962723422060682),(1180,8265127720761850642528),(1181,1302675),(1182,70375724220472),(1183,1139545411201802444),(1184,123314603015258981840576578),(1185,102816753819802),(1186,596749969572003696643790307384),(1187,2170465435547780508135207559380998),(1188,16174817425),(1189,8633913992245169733770),(1190,1053941280395296874),(1191,125357279109279),(1192,9335137998015148269772),(1193,247605539200129040543652315146),(1194,8892393616199057277072),(1195,125359426838732),(1196,105563719933982),(1197,87421510336535),(1198,170428060786710),(1199,8412526041763293757582),(1200,86871619608606),(1201,125359426765004),(1202,10671472775),(1203,196819158614063),(1204,227),(1205,1666395090623021115),(1206,837765199746654367),(1207,1085463728604979342),(1208,15101173905),(1209,1581113),(1210,16980385972),(1211,8412661165696778182803),(1212,139102986330258),(1213,12550815787),(1214,576524531696156754),(1215,131957099675753),(1216,1053937981860438159),(1217,8633913992245169840270),(1218,16980344941),(1219,1414193508939948058),(1220,3416427),(1221,4722848401019082522671),(1222,12550873258),(1223,1026919682631098536),(1224,132505110683753),(1225,8634121175970641477738),(1226,139104597319899),(1227,123709823754385),(1228,68727194976312),(1229,576511335945879578),(1230,1053963273782313164),(1231,2066260533831104929806),(1232,7505387856700126030729720984199195),(1233,13356005721448725102666),(1234,1026944424662892697),(1235,9298244509318241820880),(1236,911194901644447085988177117259),(1237,13577312604388730871887),(1238,7453250302387439124619),(1239,1585320400450560032),(1240,3408000),(1241,4362469408),(1242,576493191252230170),(1243,70372502683670),(1244,98967590600782),(1245,12953452601),(1246,130307229155533),(1247,196820165476422),(1248,94904624852840169098043423),(1249,12765561280205473407007),(1250,1630361895557636173),(1251,1062978719844090060),(1252,134704402735253),(1253,10671538315),(1254,10551893412126692425745),(1255,7464798320400752589794369830387729),(1256,118757524660360),(1257,120960976576539),(1258,12885835833),(1259,576478346570055702),(1260,1581105),(1261,125359426871496),(1262,132502963167313),(1263,576496490458316832),(1264,869297543963680892),(1265,986391134678147231),(1266,1139543212648333488),(1267,111225787599529900205940815),(1268,125359426871513),(1269,96768768565387),(1270,653098920910135311),(1271,1396179110765961254),(1272,1026942225639629000),(1273,9335137998015014084826),(1274,16175112400),(1275,1612342548104814662),(1276,2535581007851665260734022372622370),(1277,563012083009781840),(1278,13355924648406880313355),(1279,96217938993297),(1280,1080950778497736734),(1281,7383693401798483610300883088785451),(1282,12550619187),(1283,1801502528748806162),(1284,16980475997),(1285,1139542662825017516),(1286,3894655970672827581642032573849633),(1287,1085496717980950733),(1288,139103523545288),(1289,16980476104),(1290,138554571948088),(1291,1657395039200477232),(1292,307042983687456028022492430370),(1293,132504104665233),(1294,13873608931871713525801),(1295,1693423836421038136),(1296,129758144446668),(1297,1657430774335283280),(1298,1008911879848984609),(1299,1139543212648251593),(1300,8043753310218397859986),(1301,123709823779017),(1302,13873032530498339897440),(1303,1085463728135282833),(1304,309519165997612314212440637474),(1305,125357279051947),(1306,123615100291544634567647238),(1307,1441220604597805088),(1308,117269494144196338226946082),(1309,13429788193594314203180),(1310,122105197422654854925770786),(1311,139104060448981),(1312,14698373290),(1313,792729753027223687),(1314,14905446625006609326090),(1315,129205167055002),(1316,15772237994),(1317,120960977551507),(1318,12550660238),(1319,1058470171877130378),(1320,106114684625049),(1321,106114214731921),(1322,12953493657),(1323,12953428113),(1324,584374197506495571929278431372),(1325,12322906976431257542670),(1326,15101239436),(1327,940940819941187561208723243088),(1328,12550750355),(1329,96218677100583),(1330,1666395641519816763),(1331,16443138194),(1332,121510196142230),(1333,139104395583661),(1334,896344759033901351275193958474),(1335,98416425255046),(1336,114852675792886373519155245),(1337,1080966172868739123),(1338,1053947873706115122),(1339,102816082509963),(1340,788210208669253766),(1341,972878684850667667),(1342,1008926170479853643),(1343,120407194738827),(1344,576487143736950822),(1345,1396179110363332646),(1346,29922832695026112912244742),(1347,100953570727747032017616910),(1348,123152886276113),(1349,139102919409818),(1350,1666395641519890482),(1351,129207784546474),(1352,86871082655759),(1353,111225898279992691517685777),(1354,4722722293080878473238),(1355,87421443252359),(1356,12550660246),(1357,1085496717980688557),(1358,554660008826812758685718421535),(1359,13577366650333239771216),(1360,12322934001327489499150),(1361,562985691509047338),(1362,864777994169081871),(1363,163425616307353245215308726278),(1364,797233348962942992),(1365,98967590600818),(1366,8412584591307564245127),(1367,837768498281513018),(1368,96217938968711),(1369,96217938993287),(1370,96768768688296),(1371,842269899086995624),(1372,102816418185362),(1373,132505983983792),(1374,102816149790890),(1375,14832787611),(1376,810742502202261534),(1377,864790096045736000),(1378,58034896418080613427060769),(1379,9298244509318241452204),(1380,129207247388810),(1381,102816753819818),(1382,871585958027008477621142691872),(1383,72846193360505497414140073),(1384,833262699832230047),(1385,12322906976431257542726),(1386,1396207701423775800),(1387,120960306487444),(1388,15101173908),(1389,788217355763310608),(1390,986391134476787871),(1391,16912392270),(1392,138548129734672),(1393,102814673133707),(1394,12550660235),(1395,11745353863),(1396,1139544862251368620),(1397,9335133471323024957615),(1398,8670987648018593210506),(1399,106115422920874),(1400,1139542662825058485),(1401,15101296729),(1402,6457072074813548388382),(1403,96768768532615),(1404,1085496717980590253),(1405,120960977551499),(1406,12987016787981905813536),(1407,8633913992795529773222),(1408,8892141388778314014750),(1409,7969898747490334834833),(1410,4722848418062922276878),(1411,1896078671618916402),(1412,8892357587952868196564),(1413,139104597450987),(1414,8634058098081557733406),(1415,12765628834750780792858),(1416,1085492868750647441),(1417,9298167939323516395550),(1418,986405426718515340),(1419,16913268865),(1420,53330676416537),(1421,711652310518538270),(1422,131955691233424),(1423,563012082338562127),(1424,96768768655499),(1425,76473561182725834091962540),(1426,941344690761965702),(1427,132506252288153),(1428,8892199937224012447774),(1429,8892344068353730928655),(1430,842269347921715334),(1431,896308694488260742),(1432,564568667813847565138505597096),(1433,1080994218401956027),(1434,134703127896240),(1435,1612351895698735142),(1436,79172488405073),(1437,130305752514731),(1438,96768767614991),(1439,16175112368),(1440,10671472779),(1441,11745353867),(1442,8707921672960638042284),(1443,96217938968721),(1444,1414190210337841178),(1445,8412584591307564245134),(1446,13355924648408021327914),(1447,14295818374),(1448,8117540284313809715264),(1449,124806650757288),(1450,79172488536145),(1451,138554572185712),(1452,247606446115881703097323814922),(1453,139102919409851),(1454,153824247165813226898073070772647151149090),(1455,16980476084),(1456,7464521003396424265348751385165871),(1457,9298240006267967250602),(1458,8855148803289835233310),(1459,120410617364555),(1460,1396179110363332630),(1461,131957099864170),(1462,79172487995407),(1463,53332488618016),(1464,1008905284121591904),(1465,990904079751479440),(1466,53332220182560),(1467,15033442382),(1468,477896845173195353846318374943),(1469,28455182449),(1470,87421510344839),(1471,12987070831177367224352),(1472,777516413555760094553181634604),(1473,1819518574713471015),(1474,94018513068170),(1475,1008893184392421391),(1476,76170591758967937220903057),(1477,109412398870107956040917039),(1478,12953444497),(1479,4612194984014454849553),(1480,122408351372412926619615298),(1481,747805852612901954708832616486),(1482,123315045737123898500644930),(1483,1058470171944280203),(1484,792352656434416219274722344992),(1485,102816485163155),(1486,1012665177457881444316610887714),(1487,1842027227001487394),(1488,123617277250580948489543714),(1489,1532063),(1490,96217939001489),(1491,1085497267669303441),(1492,10671497355),(1493,117570471193471488694116358),(1494,1008905284121591937),(1495,125359426830481),(1496,125359426314385),(1497,16174817455),(1498,96218407903247),(1499,14351864145615215845386),(1500,1085473625216540847),(1501,97318390153364),(1502,1026944424863801489),(1503,206715971575864),(1504,91282754682837882812882986),(1505,170427658133545),(1506,767614100101202774585883484187),(1507,16616688732437931716369072554770653190),(1508,21270183481367067735304609252541480991),(1509,30225580726323877744304167),(1510,122406174417886809864421391),(1511,1139543212648169648),(1512,132506252443793),(1513,1139543212178546904),(1514,86441553765684210439553055),(1515,76473450448213248101212364),(1516,1441187618040840209),(1517,12953542826),(1518,4722722284834474082321),(1519,1135039055009611832),(1520,1058442131310518414),(1521,12886147129),(1522,508942496047685664),(1523,7583957040),(1524,9335119933581074186256),(1525,139104395993293),(1526,4722776342873476685846),(1527,120957890150545),(1528,20771215915288153484462613428554760226),(1529,1103507265045233832),(1530,981886983952621703),(1531,62126769430560),(1532,1008909131271159904),(1533,7464236253308889878523228207841314),(1534,576523978249035802),(1535,455616342465271694048118317170),(1536,1135039063197065294),(1537,1080962878159519856),(1538,594245071879327059109264850984),(1539,170436315103254),(1540,576478346570055694),(1541,1612351895698735151),(1542,14698143894),(1543,113647882318670430227349560),(1544,1080963428250927248),(1545,837756396002205711),(1546,1008911880251703329),(1547,711652310518341665),(1548,981883686357368922),(1549,54408192786748712834834463),(1550,83569393999950),(1551,106391080584874496673677344),(1552,1139513522142937256),(1553,810742502202146832),(1554,1134990677303369817),(1555,837753100084912186),(1556,128657893892202),(1557,869293696008462448),(1558,76170370100764090078830625),(1559,106115221528721),(1560,76473450479738993033724076),(1561,92487031319405306755407895),(1562,1139544862251368625),(1563,68727195140188),(1564,9298240006262598221958),(1565,13651725653608265285682),(1566,12953395353),(1567,8634085135078860529707),(1568,1000289707918863523600560095266),(1569,8264857497636711743584),(1570,1026944424058912921),(1571,1085492869623152793),(1572,123159933100122),(1573,557138306461838821665126088838),(1574,9335133468023953154219),(1575,259992798496344135259270774818),(1576,8265010635967833505825),(1577,8633913992243559088167),(1578,15100682354),(1579,864778000075071521),(1580,7084198295981418356761),(1581,8265006138415116664865),(1582,1085497267669663952),(1583,3022976),(1584,8892339555958011396129),(1585,1062978719844090057),(1586,101165338615944),(1587,76472970499561371976474761),(1588,72541378924527372957245482),(1589,139102919475354),(1590,58034269170230913495998497),(1591,626470506071744877758308794508),(1592,14027382918),(1593,9335137998015013798062),(1594,104580717184511244448808986),(1595,13355960682152842616874),(1596,109414870742821031905853482),(1597,1031447472856350753),(1598,12885540921),(1599,972892981723054215),(1600,44131105699797613446176793),(1601,125357278978201),(1602,12550660249),(1603,990912328639283339),(1604,15101198489),(1605,96768768434215),(1606,827016490425324027076103684110),(1607,842269349062525062),(1608,792338148881836467957459779616),(1609,16980386008),(1610,1062978719843836079),(1611,9731719264),(1612,102814606057612),(1613,139104396075208),(1614,1085491220087177392),(1615,1085492869623054512),(1616,12322785372643577421855),(1617,106390194929469433955590176),(1618,123709018407026),(1619,132506252443762),(1620,544759209186050283942486155409),(1621,869296444452053106),(1622,99516138332300),(1623,7674638264415126954119),(1624,8302007695911230292104),(1625,869291496649728114),(1626,1013395138578399368),(1627,106114416058482),(1628,132506453811353),(1629,12987016787981637378080),(1630,7969682571958972121223),(1631,990876590685708428),(1632,576519582752784426),(1633,123708548259985),(1634,1139536065151049873),(1635,7969939305726108442758),(1636,138553095888986),(1637,2744448),(1638,139104060186805),(1639,139104396017889),(1640,54408008319311277428695055),(1641,8892357587952935330001),(1642,1139542662825058476),(1643,3408064),(1644,105565598990393),(1645,2482304),(1646,8855419042361449373723),(1647,139104396075178),(1648,129205166882955),(1649,16980386000),(1650,1080962878159519873),(1651,12550774954),(1652,1135006073687965825),(1653,16912490610),(1654,123154967044112),(1655,138550948405306),(1656,76473413581746696701247661),(1657,131953878638650),(1658,981868287690530839),(1659,8264852997334478094386),(1660,8117549279416155275410),(1661,837753097937174585),(1662,70376529526809),(1663,981886983951990811),(1664,8043618172539877081231),(1665,86871284777103),(1666,623989487689222133035544346654),(1667,4722803382616336883729),(1668,70376529731640),(1669,131954281152569),(1670,2891968),(1671,1441220604597854240),(1672,1026932875495366792),(1673,65893541556477996263014432),(1674,1135026959375114318),(1675,1080950779504091151),(1676,93698835286015078856507439),(1677,1080969470195408960),(1678,8855274878243026100282),(1679,67797767510161627584789409332214644768),(1680,72844901885736361194102814),(1681,1013431425616298014),(1682,139104060342452),(1683,972877035583225992),(1684,9335065932722649694272),(1685,4722848401019082498074),(1686,8043645186436696907807),(1687,139102986510516),(1688,70730204092622452745166912),(1689,111225898279994890608189487),(1690,139102986379445),(1691,576504186972528651),(1692,1630361895557537869),(1693,1053944575104409658),(1694,1360145915297792047),(1695,136128400686889749762659555718424179056646),(1696,8412728729038446862481),(1697,1085492869623144601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8343f48a410f9d 0xecc2ad87f1077a 0x2424336820312d2 0x14c431e4d458fce) (w 0x258c3f5463d8a5e 0x351e1fe87ef1a36 0x175c23884ed16a1 0x1fdc61b85bd0956)) (q (w 0x2a3c2ae8d470f2e 0x18f460587f10aaa 0x25a46a283f707fa 0x2394101826d0fea) (w 0x21e435c87e70cda 0x24240ee87090bfe 0x62c0a288ca8c7b 0x2d4607a818e828b))) (q (q (w 0x34626a2c2bd05da 0x35143e788b70292 0x1fd431e807b154a 0x242432c868303b6) (w 0x346603d88b68c7b 0x1f124d4c9a907ed 0x296a6a2c78b1796 0x6643c14d478d76)) (q (w 0xca26a4c7f30e8e 0xca63f787371972 0x66439687431971 0x22d2194c329032a) (w 0x1b40b84d4b828e 0x10240d088729a9b 0x52c5be86169a9f 0x354662f859c96fb)))) (q (q (q (w 0x354e13b80830191 0x29b2229c4530259 0x29b64148827122e 0x287a696cd2d0ef1) (w 0x9e45f34d5591fa 0x1e0c0ce88289aaf 0x354c32c4d579aae 0x92c1f581709aa7)) (q (w 0x1164229424b80ee 0x18bc2c985ee88a7 0x9e42b44d598e66 0x35761f7854c9ab7) (w 0x226e13c889b16e9 0x1caa6afcb9f143d 0x175618083050baa 0x1b4c27a858f186d))) (q (q (w 0x27ec3c144f583ba 0xa243f8458f8f0e 0x684007472b8e8a 0x358608881130952) (w 0x63432e80a30f1d 0x26461fe89909ac7 0x6b40d88b4d0f4d 0x2ade0e18ab69acb)) (q (w 0x2eaa121c2430055 0x1fe0c1817f00fe 0x334e3e18cd312c5 0x634089815b0d4d) (w 0x15f44c04d67831e 0x33ac422890b0656 0x19b22bec0a30c12 0x1f2c03d857d12f6))))) (q (q (q (q (w 0xc9c577457d8146 0x1a9c4b4857d0596 0x359c0c5815f02b6 0x2b8c353415f910a) (w 0x359c0af81870052 0x317c5fd415f910a 0x2db466d82568afb 0x29740398b2292f7)) (q (w 0x14144b8841b127e 0x994139493f89aa 0x260629889fa92e3 0x2d5252ec44f0e91) (w 0x24ec3534ae398aa 0x2bbe3c289271752 0x1a3a591c2ff178d 0x25a45e3c22316c6))) (q (q (w 0x28c05086a697f7 0x2b7656e832e98ab 0xd7262fc8850595 0x317e62f8cdb85b2) (w 0x267a66dccdb0595 0x7ec1b04d6785fa 0x4bc1d680411ad3 0x351c40f43ad8256)) (q (w 0x1e8c3048b550e52 0x242c3db88451082 0x359c3b383ad1956 0x1d240418811015e) (w 0x317c3c282b10f96 0x35406c80dd000a 0x1e8e52b8caa875b 0x1d443d18c2f17fd)))) (q (q (q (w 0x36416280d5075a 0x182432c40d999b6 0x9b444543ad9112 0x23c410187a386b6) (w 0x3643e5832b1216 0x1962325c64b11b2 0x211432588490c02 0x32da1d6c889075a)) (q (w 0x2bc494464b94ae 0x1f2c1d6864b0e92 0x1e121d6c0d910b6 0x5aa1d6c3ad190a) (w 0x216c4eb464b85ba 0x1e1405780fd01b2 0x57e1d6876702be 0x1d9a1d6c8450c12))) (q (q (w 0x25445e947b788fa 0x33ac4858beb0eda 0xeb40af860b1056 0x17d206cc83901b2) (w 0x33ac48584d5114e 0x21120afc60b1056 0x57e0af83ad8c12 0x1f841af826d1a79)) (q (w 0x2ca42dc6590cde 0x207c3c28083015e 0x25cc4db40838e92 0x19bc12b82591796) (w 0x293a453c9d90cb2 0x51c4b4866d0406 0x200c45380f50316 0x11ea4a8c083106e)))))) (q (q (q (q (q (w 0x2104041895100f6 0x3640af87e110b6 0x2bc5ea40838f96 0x11ec090878488f7) (w 0x254577412181ea 0x48441b8803114e 0x207c3f087290c9a 0x3643e580831022)) (q (w 0x1fec1b0408382be 0x57e47b86a68243 0x21cc3db892f0105 0x211223dc60b015e) (w 0x1ede2038b391292 0x65c327447b88f6 0x1fee04a860b01fa 0x11241ea838f11dd))) (q (q (w 0x183c5508afd1942 0x48242dc095080e 0x21144858a551956 0x40c0c08bab10b6) (w 0x193c32686bb117e 0x1fec3b380af0e52 0x182c23d8785012a 0x1f8441b88030f5e)) (q (w 0xfda090c7cb01b2 0x1ae4420897b0ab2 0x2dec48a863304f6 0x141c3a48b6d16aa) (w 0x2694661884919d6 0x234425e86b3097e 0x1f8441c8d43108a 0x20e425f84e688f7)))) (q (q (q (w 0x15f413d8a5c8ab3 0x11c467e85c90b8e 0x1ebc282850307fa 0x156467588491006) (w 0x20ac23d87671072 0x1f2c06c80830242 0x48441584c1108a 0x12f466940d98106)) (q (w 0x3643e1883904f7 0x20e404181211056 0x36668680839022 0xb5c11c844d0e61) (w 0x277c2b4886f127a 0x36427b84fb07b2 0x68c48488030f5e 0x11f404187f5060e))) (q (q (w 0x100c35440d98ece 0x11d44388873095a 0x48639488bf1946 0xc0e13883030ad1) (w 0x67c48487a90f95 0x1d2404187f50ece 0x20c3fa876705ee 0x11ee484856888eb)) (q (w 0x1fd225ecd5b1089 0x11ee057808308f6 0x327a2accc9d0a09 0x9b406c882b1072) (w 0x364415842508f6 0x24243e584bd08ea 0xbdc04187f5015e 0x36604187f50ece))))) (q (q (q (q (w 0x20e44958bb10e91 0x1a4c06c87f50f96 0x2bc041890903ba 0x11d404189d488eb) (w 0x275c066849888eb 0x32404a881088f7 0x200c3d782790cb2 0x2bc48487cb106e)) (q (w 0x11ea25ec0830fea 0x11ee39486cd0276 0x9b441c8ca910c5 0x1ebc32c88030192) (w 0x2540c08137106e 0xff406c864d0f96 0x13dc255881110e6 0x242439488bf1056))) (q (q (w 0x20c3fa8475015e 0x1cc01f8aaa8afb 0x2fc060837d005a 0xfe41c8033083a) (w 0xdf4555858307d9 0x304030803d0076 0xfc353806d017a 0x5bc07380f101de)) (q (w 0x13dc1fe84ab0afa 0x2114415883910e6 0x32413688bf097a 0x20dc3d786591006) (w 0x204404a8181026e 0x1fd423a80af0f96 0x20c48487290c9a 0x92c55543ed81b2)))) (q (q (q (w 0x17c01e803b06fa 0x1a9c03680bd0182 0x3c40778b11007e 0x1aa201fc83901ce) (w 0xffc4528b890882 0x277c317867f1092 0xbbc25587c71422 0xfc581812f02de)) (q (w 0x36441c83ed08e2 0x3d425e88451056 0x324138826d152a 0x20dc3d786591006) (w 0x204404a8181026e 0x1fd423a80af0f96 0x20c48487290c9a 0x200c3d78d52807f))) (q (q (w 0x1fd40578909106e 0x1f2c01f87490106 0x2bc4848856807f 0x18ba125c0830fea) (w 0x24242ba85f70956 0x20c23a80af1056 0x226c42243ed87fa 0x20ac48487cb07da)) (q (w 0x20c3fa8475015e 0x321430143ed87fa 0x1f2c041890903d2 0x7a606c803f0f0a) (w 0x1ebc31384790d51 0x11d441588371006 0x1f820f4c1e905a6 0x12bc0f483371746))))))) (q (q (q (q (q (q (w 0x1ea431788730892 0x1f2c13b824b07da 0x1fd4057882b1212 0xfc3c284750106) (w 0x57a0f4c84907fa 0x1e1406c8a971752 0x7a43a4824b807e 0x1e1449780d883d3)) (q (w 0x7a440f83ed807e 0x1ccc64287e083d3 0x1f2c125874904ee 0x36404187f5015e) (w 0x7a401fc03f0f0a 0xfc4c2884881b3 0x2db452d41e98956 0x11d441588111672))) (q (q (w 0x1ca435d824b103e 0x20c48483ed0f96 0x7a469943ed9082 0x10540ee862f0de6) (w 0x1d241f681fd108a 0x36401f88490496 0x1fd423a882b015e 0xfe3e580831212)) (q (w 0x28411280030df5 0x3661ed888c8107 0xfc5598b4302bd 0x7a6596803e82bf) (w 0x7a20fec1090ecd 0x7a2125c6a701ae 0x1d220f4c24b02a2 0x2042125c03f171a)))) (q (q (q (w 0x3d4394864d0a1a 0x92c05781130f0a 0xa6c1d6424b83d2 0x7a4125803f15ee) (w 0xf6e13689b28497 0x92c3fa803f15ee 0x2a7a0f4c0af03d2 0x2604420424b8a62)) (q (w 0x101c571882a87db 0xfb6424881107da 0x33f220ec26d0b31 0x22dc3b3444188ee) (w 0x14e451887cd0882 0xb343c2859b0a76 0x2d2c286840b1526 0x20e440187af1552))) (q (q (w 0x193442480af007e 0x7f2220c7f50e52 0x1a9c0fec2eb05fa 0x99c134822503a2) (w 0x2bc399844115ee 0x21245bd86f901ea 0x7a43f086590d06 0x3d40fe4441807e)) (q (w 0x9a411281d10d4e 0x11041368af704ce 0x7f601f86590d06 0x193c3c2811118a9) (w 0xfb440881fd00f6 0x7f607a80af007e 0x284a1f6c1371409 0x8646734441874e))))) (q (q (q (q (w 0x98e101826288eb 0x17c435485bb1abd 0x165c2ae85630ac2 0x200c3d7853108f2) (w 0x1bcc392885d106e 0x18bc22484ab03ba 0x2104057860b10e6 0x12f44c08848897b)) (q (w 0xcec3f044bd9082 0x17ac11c868f0376 0x20dc3d781ed0b22 0xacc5184539807e) (w 0x15b45fd87e11702 0x200c3d7859b0bce 0x774379803f049a 0x150c2c689b1118e))) (q (q (w 0x174429c453b9092 0x11240ee87190a76 0x2e4433284bd10e6 0x182c057862f1006) (w 0x2e0229cc849106e 0x9345fd87e10566 0x26c44638543007e 0x14ec50e86268a77)) (q (w 0x16742f3823b0bc2 0x2e5433285390b2e 0x20dc40187af1722 0x774379872510ba) (w 0x163430580af0c5e 0x21cc23c8849097a 0x1ad229cc60b015e 0x77437988371006)))) (q (q (q (w 0x14e423c85df0a86 0x21cc3178449097a 0x1f8225ec0af0c16 0x2bc01f8b991172) (w 0x32cc3fa453985f2 0x25a457c85390a77 0x1a4c01f847d0ece 0x182c057887303ba)) (q (w 0x21222bec4bd108a 0x18bc255857d0f72 0x12f4422860b015e 0xbe447c85d88afb) (w 0x160e2978cb30fea 0x148c1ea8c4f113d 0x227a2e3c54b0a9a 0x2af40e887e1062e))) (q (q (w 0x17642e3820304ca 0xd4c11c85f50b76 0x200c3d782f91366 0x231442e80af007e) (w 0x1b9c0ee86930e4a 0x157429d84ab0bfe 0x1c9442e85830b4a 0x210431784490956)) (q (w 0x1d9c25e88450afa 0x2bc305887308fa 0x12f4422803f14d6 0x229417c89de897b) (w 0x22e461982e68a77 0x14ec17c87bd03ae 0x2bc41b87af146e 0x7743498725118a)))))) (q (q (q (q (q (w 0x1fd44738cb28afb 0x57c33b87850afa 0x11e43b38b91172a 0x200c25e884908fa) (w 0x18bc439803f106e 0xf6c0afc60b015e 0x285c42244bd815e 0xfc25e87f50536)) (q (w 0x9b430581dd0de6 0x2bc4d9415f82be 0x15f62038810897b 0x2042130c2611569) (w 0x98413382031aba 0x1b9c01f81f70a56 0x14bc2d3855d0bfe 0x1a642be88450b52))) (q (q (w 0x57c1fe860b0e4a 0x160e1f7881084c3 0x994101854d0a56 0x17fc373803f04c2) (w 0x2f3c42085a70aba 0x15f442285a90a5e 0xff430587250d32 0x98625e826d02be)) (q (w 0xe4c23982d710ed 0xd4c49e85d90472 0x774349872510ba 0x15341e982f90b8f) (w 0x7440f382650406 0x1574420852f04c2 0x21142d38bcf0b52 0x20dc40187af0afa)))) (q (q (q (w 0x17fc37380af007e 0x9b40af83fd0c16 0xef40a14261897a 0xbe408188411172) (w 0x2bc40187af0a72 0x30c0c0864f009e 0x2044353878507f6 0xfc04c809d013e)) (q (w 0x1ae40ee8693015e 0x182c394864d0bfe 0xf4e03d82611092 0x2e44351847310e1) (w 0x9f4209840f0376 0x7743498a370c8a 0xa2c0f6852a84fb 0x74417c83530472))) (q (q (w 0x1a6412683d304d2 0xfc2c6826d0e4a 0x1d240ee8693146e 0x12f4130884904fa) (w 0x20dc057860b02be 0x2a9a1e9c7af1006 0xfb42a681810092 0xbac08181010bc6)) (q (w 0x79c3c285d9113e 0x7a41458a9903da 0x22e41a987e10472 0x1ebc29c82f91082) (w 0xfc12688371006 0x1b9c39288c510ba 0x28dc394864d0bfe 0x160c0ee8693015e))))) (q (q (q (q (w 0x1ebc2c6827d07a6 0x182c05788371006 0x98442484bd02be 0x7a42be884483d3) (w 0x1edc40841e982be 0x57e0af81e90fea 0x1f0a0f4c2031491 0x2aec34b426193b6)) (q (w 0x277c18c89b684fb 0xf4e1a3890913ae 0x57c415883913b5 0x1eb4509884887db) (w 0x12f43fa829b108a 0x210401f826d0da2 0x140a1fdc35f07fa 0xfb60af882b07da))) (q (q (w 0x2112125c3fd0495 0xfb4428824b0f86 0x21040af882b1072 0xfec48481dd0de6) (w 0x57c653882a8497 0x14c45f1893c8827 0x24240af882b0916 0xa2425e448b88e2)) (q (w 0x2114245841b0e92 0x212446985030826 0x57c41588390496 0x20aa125c3fb0fea) (w 0x92e125815f194a 0x26ca1fdc15f192d 0x2bc1fd87490512 0x1e4c26a8a2a87f7)))) (q (q (q (w 0x92c1b983fb108a 0x104e41c815f1056 0x26cc13682431161 0x1e4c20988a10a7a) (w 0xfc41c83fb108a 0xdc40af882b015e 0x2112057c24b06e6 0x20ac1fe841f1446)) (q (w 0x774379824b02be 0x258a057c0af0fea 0x20e40af882b06e2 0x2be12580af0487) (w 0x1824422829b1239 0x20ac484803f0a0e 0x107c1d6403f82be 0x2bc125803f075b))) (q (q (w 0x20aa01fc15f1056 0x62a057c15f075a 0x12fc43681fd093e 0x21144b4815f1056) (w 0x77437986f483fb 0xdc44b4853103fa 0x2bc20f884507fa 0x7f60af882b123e)) (q (w 0x1ca437986bb1351 0x21141fe896903ba 0x57c4158811083e 0x107c4228531015e) (w 0x1e14042815f1056 0x10843a4881103fa 0x90c01f815f1056 0x183423883ed007f)))))))) (q (q (q (q (q (q (q (w 0xfc41c8260815f 0x2bc422815f1056 0xbe41ae87f4807f 0xaa01fc03f05de) (w 0x130428140af8b3e 0x7f60c9850c82bf 0x2682079c0f30319 0x10b425382438766)) (q (w 0x16e2125cc6b0996 0x185434e82b90862 0x15cc50c86e90dd6 0x6c11d81ed0b22) (w 0x96c54083910096 0x21e432c866f166e 0xf5c4d881050bfe 0x1412130c50b1982))) (q (q (w 0x16f43b488d3084e 0x1d84242847110fa 0x214a15cc03f0eca 0x1d8424082b90f26) (w 0x18045f1886e875b 0x21c47243ed8ed2 0xd6c136829b0ea6 0x21bc1778a1b0e5a)) (q (w 0xae43ac847107da 0xae61d687690c02 0x1da415c85bd007d 0x1d8434b42b9875a) (w 0xeb615c85030572 0x301a1f6cccb15a5 0x9643358333118a 0x16f464987688667)))) (q (q (q (w 0xae4392885d143e 0x1d945f1803f1212 0x142c45d43fb875a 0x27643048a168827) (w 0x141c1fe81dd0de6 0xeb43b286090572 0x12bc47743ad87f6 0x24ec33c4427895a)) (q (w 0x305c218cba9124e 0x5c2240c3b10eba 0x274c32f448b8996 0x306a25ec2bd0462) (w 0x17d429cc2df054a 0x14f6265835d06be 0x14e61ae853906bd 0xfc17785bd1a11))) (q (q (w 0x1d743b4860506ba 0x153624087570eca 0x13bc2398a3114bd 0x16f44cc85d909e6) (w 0x77438c87090da6 0x14f42a645738c0a 0x25243ae84310e9a 0xbb229ec4810eae)) (q (w 0xaf4341854d83b6 0x18143aa86590afb 0x122c3b4803f065e 0x197402a80f50ea6) (w 0x52c33c805f0316 0x155c5be86fd0c2e 0x27b2245c75d0a7a 0x95c33c859b006a))))) (q (q (q (q (w 0x5342ae8a1102ce 0x1adc2fa84f10406 0x1d94565826d1286 0x1d4429c875315d2) (w 0x295c4a4835d06be 0x182c3b0855718a2 0x273a01ac1750eba 0x1d720b3c6f30da6)) (q (w 0x30443a844f1875a 0x182c27d453986be 0x209c4188cce89f7 0x210a29ec83f0c16) (w 0x14f629e85838c02 0x14f629e858d16d5 0x33ca2cfc24d187d 0x14f410687db199e))) (q (q (w 0x178e101890917b6 0x179e0e681c719d1 0x24222f8c6011025 0x251a300c20317b6) (w 0x33ba301c2bf056a 0x14f410685e30c02 0x2b2c0fc8c208a7b 0x242c58b835d06be)) (q (w 0x14f42cf891b1212 0x9c020453d8406 0x9e2378131073e 0xb22098c51f17e5) (w 0xa841ae82d91842 0x33a2164c909054e 0x242415082a705b2 0xb2648482c906ba)))) (q (q (q (w 0x11521cfc0fd0759 0x2eec672451f8592 0xb640fc80dd01aa 0xb24484835d058e) (w 0x1d4412388f081ab 0x30d416d890906ba 0x246c28f82c901aa 0xd7c48440d58592)) (q (w 0x129206ac0d5058f 0x142c01f42c9897e 0x9ec3e142d9969a 0x26242f882d91992) (w 0x2c5c136888b0cd2 0xb1c15085e70a7a 0x2f4a13dc5831212 0x24144fa827b0afe))) (q (q (w 0x238466742d984f6 0x5fa16cc27b05b2 0xb645bb42db8c92 0x147e485876c85b3) (w 0x15fe373850b0a95 0x142c12d86e50a95 0xa9c163458383b6 0x14f42c1459f9212)) (q (w 0x33b22c1c03f1852 0x242404382c70556 0x1db437f88928bc7 0x93428585f30b76) (w 0x14f41368c2901aa 0x160c2ae82a1007e 0x9ec48482d90bc6 0x17cc59a8bac81ab)))))) (q (q (q (q (q (w 0x157406a89091216 0x9ec2cf85e30b06 0x147466740d585b2 0xd7216cc27b01aa) (w 0x33342e7453d85be 0x9ec06a8a3f0be6 0x339206ac2d91212 0xb66484827b8a7a)) (q (w 0x35448d81c512e9 0xb6416f8cf08a7b 0x30d448d890906ba 0x35429e890906be) (w 0x288206ac0d508aa 0x1c4c66989630b42 0x73406a84550f86 0x234a16cc90906be))) (q (q (w 0x7343dc84bf144e 0x258a16fc2d901aa 0x72426884cd1662 0xb64163824d039a) (w 0x140c4cb895685b3 0xb7c60881cd05b2 0x2e9a16cc2c7049a 0x156216fc9090556)) (q (w 0x91c1ad44d1884a 0x242416c831119ca 0x2d4c6108c30848f 0x2792188c0d5049a) (w 0x91c18881cb0542 0x91e16c80d51212 0x115467482a10af1 0x35448482d9048e)))) (q (q (q (w 0x9f613e87c2848f 0x91c0e287511211 0xb6626a88d0848f 0x179a29ec24708aa) (w 0x16841af45798396 0x160e2bc8909188a 0x312a2cfc2a714a1 0xc240978135004a)) (q (w 0xb7c231890919d2 0x160c62389a506fa 0x2424593859f0af2 0x9452a8310804b) (w 0x2c9c2a085771216 0x91c29e859f01aa 0x125c62440259212 0xcb43658137093e))) (q (q (w 0x222c0988b450cd2 0x12ac13682a1054e 0x23cc2fb89e51616 0x80c2ba8909049a) (w 0x246c45783b30f2e 0x25a406a8025162e 0x9cc5d9891a804b 0x9ea06ac909004a)) (q (w 0xb1c14d828d0526 0x4c6484802504e6 0x35409884d50be9 0x2c5c2bc827c81ab) (w 0x9cc06a84550536 0x1972012c909004a 0x17844be40d582ba 0x17fc37385490926))))) (q (q (q (q (w 0xfb2098c025077a 0x19841c1869d13ee 0xef46608213154e 0x84e01287250d32) (w 0x3022123c2fb13f1 0x1d5a13dc025012a 0x2de4560427d8902 0xb7e0128d50858f)) (q (w 0xc4639781950e59 0xc440cf81990e99 0xaf417883208623 0x2644d6432183d6) (w 0xd5e012835688ab 0x1772249c02509ed 0x942eb4497804a 0x14f601285d889ef))) (q (q (w 0x165a2a0c0250b35 0x942f54577804a 0x13e601284f88af3 0xd4a2c1c0250bd9) (w 0x942ce4353804a 0x166e012864e8b2f 0x21c22cec02511bd 0x944db45a1804a)) (q (w 0x175e01286c88b9f 0x21ba0eec02503b9 0x9432c45d9804a 0x178601287248bbb) (w 0x1ca22f1c0251361 0x942ff45e7804a 0x17b601289b48bd7 0xbfa2f8c02513ad)))) (q (q (q (w 0x9458242ff804a 0x1806012887a8bff 0x2a4a302c02512f9 0x943c54609804a) (w 0x18be012898a8c17 0x172a319c02510ad 0x945e445cb804a 0x19260128a808c8b)) (q (w 0x17a2327c02511c9 0x943e245e9804a 0x19760128bdc8cb3 0x303a330c025183d) (w 0x945fe4669804a 0x19de01288868cd7 0x24f233fc0251599 0x943d44697804a))) (q (q (w 0x1ade0128bec8d4f 0x3242336c0250cd9 0x944cd46c9804a 0x128601284a08d97) (w 0x328a368c02518d1 0x9406446e5804a 0x15a601285688193 0xc8a118c0250461)) (q (w 0x946604323804a 0x18b6012862c8deb 0x197a0c2c0250309 0x94538465f804a) (w 0x1bfe01288588df7 0x2512392c02513bd 0x9405b4729804a 0x1cb60128cfc816f))))))) (q (q (q (q (q (q (w 0x2ca3a4c02519ed 0x9468f40b3804a 0x1d9e0128d048ea7 0xeea314c0250c51) (w 0x9469b43bb804a 0xc0e01283028edb 0x34aa3c2c0251aa5 0x946a2478b804a)) (q (w 0x1ebe0128d5a8f53 0xe3227ac02509e9 0x946ac438d804a 0x1f160128d068f6f) (w 0x3552090c0250241 0x9459147cb804a 0x1f8601288a68f9b 0x11ea3fac0251a9d))) (q (q (w 0x9429d447b804a 0x171e01285c68a77 0xfb2130c02504c1 0x9425e43ed804a) (w 0x960128166897b 0x1e3a0b3cd411779 0x17412d86c3041a 0x1fee0c5818f00f6)) (q (w 0x10fa401c1a318b1 0x31e43f448119096 0x16c61de85b0903f 0x88c0ab815b036d) (w 0x55e5738223065e 0x20b20dbc1c30e19 0x29f4536470d984a 0x296c4f1879a9057)))) (q (q (q (w 0x173c20586bb0562 0x1b0c48886ab0bce 0x3d425482fd001e 0x62c03d80a1110a) (w 0x55c573818d174a 0x2ecc57541579766 0x55e0a48156906f 0x80c01f850b0de9)) (q (w 0x24440a483bd065e 0x2b743cd483995ce 0x20e60a48ae71072 0x2b9c41c8a470d85) (w 0x14f241cc8850292 0xbdc39248418b7a 0x52453b8838908b 0xa54147800a9073))) (q (q (w 0x1f9c2048b6e852b 0x15fe2bf85ea9093 0x244c29f484b901a 0x14c459b48538f02) (w 0x216660587dc90af 0x120242dc41116b9 0xaf453a44818346 0x21c649388cc90df)) (q (w 0x1fc2439c9271885 0x183c3e948779816 0x173a43dc7df0fae 0xaf405b4887857a) (w 0x13d627a84f6816f 0x1afa446c48511fd 0x1402231c37708c6 0x7e406048938836))))) (q (q (q (q (w 0x49c449489b861a 0x49e01e89db01e2 0xd7a092c12506b9 0x12c45b74893848a) (w 0x21e043864e9143 0xd4a452c07b0c9d 0x217e17c853d10be 0x227a453c383128d)) (q (w 0x76c28586710c06 0xd941c18c0b0a26 0x142c0ed8b4d0a5a 0x178434c85dd0d06) (w 0x1802301c5eb0dce 0x76c5a68671114e 0x12ac31448a78a16 0x22ee2f58b6f0df2))) (q (q (w 0x344246fc7271131 0x31ec50884d9007a 0x302472cc151132 0x32478c2a300e6) (w 0x241635f83090616 0x39c0b580d711e6 0x16044a4855700f2 0x35e00484d911ca)) (q (w 0x2396184830b0015 0x66c007490986c2 0x23040034915919a 0x5ac07789150dee) (w 0x35c0b1894900f2 0x177c4f084d90996 0x23941ae40798b02 0x31842c0807902c7)))) (q (q (q (w 0xa42448b0280f3 0x2fc0b4806d18da 0x305401e80d7153a 0x122460a48c19132) (w 0x2476341895c9237 0x24ae07a891f8bba 0x246c09a812d05de 0xaa41398ac301de)) (q (w 0x23c40ce88c1053a 0x230644c8c15007a 0x1b4096810f1199 0x2fe4680493d82d2) (w 0x3bc693816b021e 0x2a7463782a916e2 0xf447884cb127a 0x226458888c1182a))) (q (q (w 0x135c26c80d706fa 0x30541be848900f2 0x1e626c84d700f2 0x135c26c891b06f9) (w 0x2bd465e80aa8553 0x30405f816900da 0x349c4ac892a8157 0x2ac14e8b0104e6)) (q (w 0x3054588803d0552 0x1e41be80d71132 0x2ca2055c4d709b2 0x1bdc35240bf94aa) (w 0x160405f890906b2 0x35c03c80ab18c2 0x2dc418407991e6 0x2fe4418ac08157)))))) (q (q (q (q (q (w 0x2e3446f88e718a2 0x25cc54140d78ede 0x1a0c26bc1db0553 0x1dbe3b884d98bba) (w 0x9b44c682031115 0x19bc3b7835f06ba 0x35e01f80d70bba 0xd742ee82ef1239)) (q (w 0x3054628827301fa 0x1d8a3b7c17509aa 0x270411883b303d2 0x1d5415e81411386) (w 0x18c437986cd006a 0x17740ee85e70cde 0x132c255876f0eb6 0x135460a8c5104e6))) (q (q (w 0x249c46541e982ea 0x200c3b7c93b1752 0x135460a827d0fd6 0x23060ed8a829007) (w 0x1e3c478c5dd0d06 0x249c13987a5129e 0xbbc49d8b8d1752 0x193c13947a586ba)) (q (w 0x97c5278af09213 0x9b403d89090536 0x3584466491b8ea2 0x246a48ec965031e) (w 0xd7c26a891d12d2 0x1e941ae84cb1276 0x15432580f28f4b 0xd743d281471682)))) (q (q (q (w 0x13540f480d71276 0x62407a85ce81af 0x1e96088888083d3 0xaf40f4893b10e1) (w 0x2e8c62d81a305ee 0x305413e88030762 0x23d206bc4d501ae 0x9d412c41e98bbe)) (q (w 0x5ec5db861f03a6 0x9d62be85dc82f7 0x82c0bd82d31181 0x5dc3358231040a) (w 0x1774337868304ea 0x28c56288cc82f7 0x12ac33042758142 0x15f638085e08763))) (q (q (w 0x3c46681a51195 0xde01b812a8cc3 0x1e3a1a9c2f906a5 0x1fba0acc15902ba) (w 0x1fbe17782f906ba 0x20e43bf4803977e 0xce44d987db0652 0x71c0e68ac3055a)) (q (w 0x9ca156c26d0396 0x202c156829b010e 0x2cfc212826d0e86 0x2174401883510aa) (w 0xfc41e871b0bc2 0x71c3da851d06ea 0x21e25581cd0396 0x73441e8af310f9))))) (q (q (q (q (w 0xab604381cb038e 0x1f6c3a1c83904e5 0xfdc25e888b19a2 0x15544e383b30406) (w 0x14741bc851910fe 0x71c0e5803f1016 0x1ae42ee866f039a 0x1d0c66848038bd6)) (q (w 0x1f6c40c8a5b114e 0x34415a82bd133a 0x142c30285b5085a 0x262435c88031062) (w 0x178c2f586990e02 0x202c01f883d0bc2 0x2cfc21283fd04da 0x21c15688350b46))) (q (q (w 0xde40e581c7039a 0x1ff428e851b0a1e 0x21c26a88e0810f 0xab62af857e810f) (w 0x1a2c38e82d3048d 0x23ac2768473177e 0x17842f1887d10ba 0x1ed43fe87a1107a)) (q (w 0x7340e581c711e6 0xff44fa88350822 0x91e01f8087104a 0xfd429087ef0a79) (w 0x20c443f83b31016 0xdbc36086cf0a16 0x217438086b908f2 0x17ac5ba84b5096e)))) (q (q (q (w 0x146441e8b6f0bc2 0x209445087fd0a1e 0x91c47987b5010e 0xfc0e681c70396) (w 0x143e29b853c848f 0x62449d8a9711b5 0x31ec0d2810d1846 0x71c1ba81cd1586)) (q (w 0x20941bd83790396 0x2ac139451b810e 0x2acc3ed8137138e 0x146464288b516fa) (w 0xe643b0851d06f2 0x21c41285e110ba 0x734479803f107a 0x30aa055c1c70396))) (q (q (w 0x7341af87ef177e 0xe643b0851b16f2 0x21c41285e110ba 0x72c0e688f3107a) (w 0x236a123c247038e 0x22dc45a80ab00ba 0xdd4123877f1276 0xe643b0837b06f2)) (q (w 0x21c41285e110ba 0x72c0e688f3107a 0xff42bb4087838e 0x71e35c85ea8157) (w 0x33120e5c85b16dd 0x31b446641cd810e 0x16c032816c848f 0x1960ce87f280b7))))))))) (q (q (q (q (q (q (q (q (w 0x1d521bac9150d49 0x2c1a1bcc771032e 0x1e3c28585e1057a 0x1c943e7437b8d86) (w 0x146e106866c8a33 0x21c52b8a550015 0x21c641832e8a3b 0xc09281148a43)) (q (w 0x4d403788e4824b 0x11a40018115024a 0x2a44327406f810e 0xa34617812584e6) (w 0x242209ac35904da 0xa4c092446984da 0x4d40058a53024b 0x3bc091835904da))) (q (q (w 0x21c001811500de 0xd64136812480df 0x1dc2091c30b14a6 0xfc0c285cf057a) (w 0x4dc1ae80f505de 0x58a092c06f02a2 0x4d60438267051a 0x4d41398a910249)) (q (w 0x454037805d00c6 0x21c22740638006 0x48c28e806280df 0x6ca031c003022a) (w 0xdf208ac08711ce 0x21c4694123810e 0x4d60438862824b 0x255a0b1c08712ed)))) (q (q (q (w 0x21c3c941b3810e 0x36043800c86fb 0x1a005c0870015 0x21c3e14007810e) (w 0x14760438662889f 0x1f1a2d1c08710a1 0x21c5084663810e 0x1c760438aac8d17)) (q (w 0x2c2220dc0870835 0x21c4f84761810e 0x1e4e0438b4a8eff 0x263a3d0c0871761) (w 0x21c35947c3810e 0x1f1e04389e88d67 0x276a36fc0870dbd 0x21c58847db810e))) (q (q (w 0x10de04384368fdf 0x2eba3fec08712bd 0x21c4a74803810e 0x20660438cb89017) (w 0x22b2412c08712c5 0x21c5194831810e 0x1afe04386be906b 0x320a41ec087159d)) (q (w 0x21c2734851810e 0x1236043848c89cf 0x1bda431c08717ad 0x21c14b46f7810e) (w 0x21c6043893e852f 0x59a43fc087199d 0x21c4f24167810e 0x229e0438c449103))))) (q (q (q (q (w 0x319a14ac0870529 0x21c23148ad810e 0x49e043812688c7 0x2412469c0871a21) (w 0x21c47248db810e 0xdc43ed851c810f 0x7545b8451d86ee 0x23960ed864891c3)) (q (w 0x9b414d8273041a 0x9ca475c7d7104e 0x26ec54148f383b6 0x178446288f3007e) (w 0x17c4ad867a91eb 0x8b611689eb1642 0x9940e88a83007d 0x7542f088c5045a))) (q (q (w 0x23ac3eb88f505de 0x29f2116c8eb06c2 0x27c54388cd0dfa 0x1aec03d80a10146) (w 0x28640388270bce 0x260c0e88b5105d5 0x20a233dc5e1118a 0x8b433d80a18142)) (q (w 0x8b4050467b82ae 0x25cc33d818d02ae 0xfc41b879e8143 0xd7c20e882882af) (w 0x1d2437981570f7e 0x2384050830903ba 0x2865d9835d1242 0x2a1a0abc1b71161)))) (q (q (q (w 0x6de403873f010a 0xf6408e8d3f023d 0x239c52a80be883b 0xac42be85b4817f) (w 0xfc195850911fa 0x1eb43c08891178e 0x1dc43c1824d0f0e 0x237c0ee80248a13)) (q (w 0x21d4560872f0a12 0xa4c14c828d0f06 0x963bd826d0536 0x4564418a550229) (w 0xbe41ab826d1101 0xda41b5896a8a13 0x15f601f857d06d3 0x15a40cc8ba30ee9))) (q (q (w 0xa6c14e87e50e72 0x325405785a904da 0x25a42be87d10446 0x1fe40e383f4815f) (w 0x71e1fe836706ca 0x21e42f540af815e 0x19ee0ed852d0afb 0xdac1b280af0f76)) (q (w 0xdac1b2867a815f 0xac0e385a88cf7 0xbe43f2402b8446 0x19ec3dd802b0536) (w 0x24043f2402b815e 0x2be05782ef05f2 0x1b740828369007d 0x2bc3dd81db0a5a)))))) (q (q (q (q (q (w 0xdac1b2802b0fa2 0xfd44c885488057 0x1a6435c86e70a4e 0xd9c1b285e10bd6) (w 0x1fe401587ff06d6 0xd942be89be8057 0xae015880106d6 0xdcc25f83a50ec1)) (q (w 0xd5c5da8182815f 0x6020e3c69b1112 0x1bd21b2c08b027e 0x15a21b3c5430e1e) (w 0x16e21b4c2890332 0x23221b5c527125a 0xc421d2c1130222 0x38a296cc1500de))) (q (q (w 0xbf450a40e38876 0x1ec427a467b88fa 0x30dc19d857305f6 0x1d3c3b285bd0e36) (w 0x19ec3aa875b0ed2 0xac0ee87090e32 0x70e0e1821a8677 0x1d5c39b81930ee5)) (q (w 0xd340e5421b8622 0xa141a141cb8056 0x12b4381431184fe 0x1ed21a6c02b095e) (w 0x13d652b8a5514a6 0xc0c13782cf0c4d 0x2c6409085cf0e4a 0xc0e01581a305ee)))) (q (q (q (w 0x1d2a33dc9970365 0x65c0c9882d00de 0x343c3ef46b98f0e 0x1c9236ec8470fe6) (w 0x77434986111a16 0x203c63e87ae8e07 0x24c04686148e73 0xcac3ef47498056)) (q (w 0x1d2412d8203062e 0xac406582cf1472 0x342c17582e71366 0x2fdc41987ab03b6) (w 0x23642f088c50e72 0x1c0e1a387030bd6 0x14d4293838f09ed 0x14d60a588308a4f))) (q (q (w 0x1ee2273c4bf09cd 0x89c3cb473993e6 0x1dd603385f68e93 0x100c1b28bb7084d) (w 0x179c5ba85a10c9a 0xe3c1f6479f8056 0x1ebe01584ed084e 0x1ec617488e302fd)) (q (w 0x1ed652a8851121d 0x121c4e881ff025d 0xa643f941ff81ce 0x1eee6858bde8f73) (w 0x300a3e8c50b107d 0x20923f2c30b0612 0x7fc02083710752 0x1e84243810913a2))))) (q (q (q (q (w 0x197440747f9800a 0x1d943a38193073e 0x1bc49d87830ff2 0xef45018b4c8cbb) (w 0xd9403e84168ff3 0x109c34e8bb70d7a 0x251a20bc02b095a 0xac00046bd8056)) (q (w 0x188e01586228003 0x1ad2312c02b0c49 0xac25c46b58056 0x1a76015869c8973) (w 0x1a8a1b7c02b06dd 0xac47746a38056 0x1aa601586a88fff 0x185232bc02b0cad))) (q (q (w 0xac30c46158056 0x20060158a348c33 0x1cc241bc02b154d 0xac5c847318056) (w 0x22460158b9490eb 0x19121e2c02b0789 0xac5e646458056 0x23860158bb691bf)) (q (w 0x15c2471c02b1755 0xac0a145718056 0x17a601585e88287 0x32230ec02b0c39) (w 0xac1a840c98056 0x22ce01588b286a3 0xc8a062c02b0189 0xac34f43238056)))) (q (q (q (w 0x23ae01589408d3f 0x1d4a42dc02b10b5 0xac3c247538056 0x1ea601587a88f0b) (w 0x17521c6c02b0719 0xac09045d58056 0x1f3601587cc8243 0x1fa3f0c02b0fc1)) (q (w 0xac2e3407f8056 0x98601582608b8f 0x2fc2109c02b0425 0xac21348ef8056) (w 0x15ce0158572884f 0x10720bdc02b02f5 0xd04398402b8056 0x18e0048062883b))) (q (q (w 0x23ea240c4e90901 0xc5425048f58b1a 0x3ce00480f28943 0x1f7247dc66b0f9d) (w 0x241642187f11a1e 0x1ffa48ac0b7007d 0xba42ce82bf0c2a 0x1da424389028b3b)) (q (w 0x13d43b4491b8d72 0x6740cb874b0fee 0x1e1c48d882d0336 0x674401882c9237) (w 0x4d43c384f50fee 0x13d648d86b90ed2 0xea41ce89d11451 0x229c26087db099e))))))) (q (q (q (q (q (q (w 0x1d2c0cd882d0a06 0x1ae43b4813509ea 0x20da27ac7871236 0x2d342a488a7846e) (w 0x15f459b491b877a 0x9cc05188bc8afb 0xd04182861e917b 0x1a4c51b86330ad2)) (q (w 0x2d8c132492183ba 0x24b62de8bbe9257 0x1aaa49ec3c113f9 0x1d9445a81471566) (w 0x18543c180c301f2 0x1f7c19a861f11c2 0x1d9249fc7ab1066 0x6740ca88290f42))) (q (q (w 0x25063f987831a92 0x31214accad0529 0x13ec1cb8013095e 0x22fc08f811d0926) (w 0x1ec402386810c82 0x3f40cb899f05d2 0x4c09f802a818b 0x5fc270849309f6)) (q (w 0x190432688bf023e 0x175a009c0fd032e 0xb0c09f84af0b5e 0x18ec339861506de) (w 0x31c22880e50c72 0x47c08e839b002a 0x187200ac2d1032e 0x6425783950b3a)))) (q (q (q (w 0x138424984fb027e 0x190c32386db02fe 0xbac16880150c7e 0x1c443408399092e) (w 0x65c07e80c50026 0xbf43ac401388fa 0xae30a861e802b 0x1ee2062c35f04f9)) (q (w 0xa6c08a40c7853a 0x29542cf82c6822b 0xb0e27485571216 0xb1e3a3819b0f05) (w 0x9ca0a2cab30289 0x1943c142d193fe 0xe5604e8a0c80cb 0x11463e7819d0ee1))) (q (q (w 0x6763c3819d0fed 0x2f4657806d18d9 0x13a444c839518ae 0xe5627488990fde) (w 0x15fa270c85d0bc1 0x12c461b459d84c2 0x16be29185b48b3f 0x175e4c3868506a5)) (q (w 0x99417781d105cd 0x1a24192820306b6 0x292192c2bd0d02 0xf545b746398956) (w 0x179c35d83ff07ee 0x60404884948c83 0x15062b88540892b 0xfe6646886907f1))))) (q (q (q (q (w 0x15c63f481410f9d 0x17c40c084170929 0xe3c30a8426882f 0x12441fa83f70036) (w 0x1ffa1fac3650276 0xd94470879f08e6 0x105a213c5e70c9a 0x19341ff8403080e)) (q (w 0xa2a201c5e70d9a 0x227c19a833703ce 0x226220bc3531366 0x2fa147c28f051a) (w 0xd7c14c828f16f2 0xcc693428f9106 0xa741ca4491821e 0x35c47c872c872b))) (q (q (w 0xfc17e89990d72 0x1e6a0cbc1971636 0x2ea449388c90962 0x1d4224ac93b0aa2) (w 0x35c49146439a6a 0x2b8423e872c8c8f 0x1a062de872c8ce7 0x249c5d488c908fa)) (q (w 0x68449d86470ce6 0xbb20cbc03f032e 0x46615e8a830232 0x68615e89730b9d) (w 0x19ce0c78b411ac1 0x612342c68305d9 0xc4c617468981ea 0x12ec152835e8627)))) (q (q (q (w 0x13a42ab81970626 0x9cc14c80c4854b 0x155c3a7875f02f6 0x65c3a684e9007e) (w 0x3144a48764818b 0x3160cb84e90aae 0x1bcc33780350ed1 0x1d940ee85dd0ae6)) (q (w 0xbbc06283791292 0xfc15282cd06ba 0x65c3a785570e9a 0x2e8c19d403589d2) (w 0xa6c48440c58b1a 0x3143b2835f04da 0x13a42458647185a 0x65c218867300f6))) (q (q (w 0x21ca01ac03f006a 0x192c07940c59276 0x62c0c687a500aa 0x46401f40f386ba) (w 0x9cc0ed85dd0d06 0x1f5c466891d0146 0x24ec2788149028e 0xd40798035018a)) (q (w 0x185428b861e81e7 0xaf4102820b0b6a 0x185208cca85035a 0x68410580ff01f2) (w 0x6a4328803f0462 0x4dc49d88cf034e 0x5d401a84f1068e 0x173a0cbc927015a)))))) (q (q (q (q (q (w 0x1e3c01f82bd05fa 0x62c07a8111034f 0x249c01a84f1032e 0xa960da832e832f) (w 0x65c0a48927110a 0x68401f41979752 0xcee23085ce8627 0x14e21bcc7c702e1)) (q (w 0x118612681b30a3a 0x141c267837d0a71 0x93407984610a06 0x11c44cc40f3832e) (w 0x2a40c3802d08de 0x3d44434187849a 0x2b9c0e08750832f 0x9cc230cb431276))) (q (q (w 0x2f9a079c0f30917 0xb7456c882507fa 0xa4c14d8c230e8e 0x64c1af835d04da) (w 0x1bc01a84f111ce 0x135427087ca899f 0xb7456c8b73007e 0xa6c1778ac10f06)) (q (w 0x239c1af835d0526 0xa4e079806f099e 0x3f434783130fad 0x155c3bd80a10532) (w 0x3cc01a84f10526 0xb7646f81ba8527 0xc4e0ed86850bb9 0xbf43bd80fd123d)))) (q (q (q (w 0xa4c139806f09e2 0x265a267c03501e6 0x138624281b31a46 0x138428188ff1a45) (w 0x147633d850289c3 0x1f6c3e388c30a71 0x3cc14984cf0aae 0x14e630c86ac8527)) (q (w 0xbf40c9860d0e8d 0x64c30687828327 0x140c227847105fa 0x3cc26785570526) (w 0x22aa01ac03509e2 0x18c17580a7036a 0x1a0c23780f5021e 0xd742ee881105de))) (q (q (w 0x1f6c1ce83a913a2 0x140c26085071032 0x1e8401a80f3890e 0x23840c24193806a) (w 0xbbc4788aae830b 0x2e341ae890f04e6 0x295452b8a530f86 0x612149c035007e)) (q (w 0x74c0ec861f11c6 0x95c12c820b040a 0x1c9a0c2c5dd0cde 0x1a0e9c1930526) (w 0xde08786f7006e 0xd4084806306e9 0xda031c1930526 0x35a409541d99126))))) (q (q (q (q (w 0x2cbc0b144cf8616 0x133c006807711a6 0x764031837501be 0xd40b7817300ae) (w 0x15e0e981930526 0x1de0a9814f06e9 0xe6244810f0071 0xd7c1ba8bbb010d)) (q (w 0x4b41d1846f087a 0xe403180770d7e 0xd433184c90912 0x1de02b81930526) (w 0x349421f824911b5 0xe8c22e846f02d6 0xdc41b984890dc2 0x21c2678040810f))) (q (q (w 0x74c0c98293006a 0x106031807700ae 0x2f7c56f871f1059 0x16ac01f85d91332) (w 0x168c23882ef0956 0x4d41f584890d16 0x1040958057025a 0x21e01a819300c6)) (q (w 0xc2c04385a70755 0x4d41f585a30256 0xd40318041025a 0xb0c5b8408780ae) (w 0x183441441738542 0x5cc096847105de 0x104095830b010e 0xa4c0e9803500c6)))) (q (q (q (w 0x1c7c40941d98326 0x764163803f1332 0x1224345808702e6 0x4b4177830b08e2) (w 0xd403180410256 0x12ac0e981930526 0x1ed45fa404180ae 0xdc03b824502d6)) (q (w 0xde01a804103a6 0x18e0ee8709177d 0x1de414803f0b7a 0xbbc03b8063058d) (w 0x1a2c27a803f0b7a 0xd6408780570072 0xa4c01a8041006e 0x10a439440638326))) (q (q (w 0xbbc01f85bd00c6 0x1a2c27a803706b2 0x12ac020810f0072 0x64c149803500ae) (w 0x1061538172806f 0x15e003800b06e9 0xa4c0e9804106bd 0x66c3c340418326)) (q (w 0x6ea031c82d0e96 0x13cc5f3407790ea 0xfc1af899904da 0xd741778041058e) (w 0x21445b140878526 0x21c4b481d506be 0x74c073830b00ae 0x64c14980410bbe)))))))) (q (q (q (q (q (q (w 0x15e01a803706ba 0x3084290816511ad 0x5ec01f4087987a 0x1dec3eb88230f3a) (w 0xdc02b8063010e 0x20a4149803503a6 0x74c36b81930082 0xabc69240878326)) (q (w 0xc2c043828f06be 0xd7407881d30082 0x64c149805700c6 0x193a01bc035006e) (w 0x32020c27313b2 0x10202bc0d3099e 0x21e45b806380f6 0x156a069c035006e))) (q (q (w 0x17fc54386c30766 0x179c4ba8a890d76 0xd7408a8c190fca 0x1f0c5a9807b181a) (w 0x295447388831846 0x239c55980571222 0x22dc02e810d01a6 0xd401b8a55116a)) (q (w 0x34e136864e80af 0x43402b8b470081 0xd401b88b700f6 0x15e52a80348083) (w 0x24443f28b8f1299 0xa3414d8adb1256 0xd7c136864f04e6 0x78c03d81b51192)))) (q (q (q (w 0x1744b488f70616 0x15c1ae88b5116e 0x10601a80370082 0x10445b80a300c5) (w 0x10fa01ac035006e 0x694416403788a6 0xbe401b81870e96 0x1400180350c7a)) (q (w 0x26c55982730226 0x30340c5803f0046 0x9dc32740418226 0x9cc03d873f0fd6) (w 0x180c34a4057806a 0x8a466f803f0c7a 0xc452884d0b02 0xd433e82730c56))) (q (q (w 0x3034642804100ae 0x8c04d8ab3196a 0x44c0c781130316 0x11bc53485028007) (w 0xfac27540238226 0x1060d984850efe 0x95c101829f0a09 0x19bc020844f109a)) (q (w 0x28940d9807b0bba 0x22941394041806a 0x1acc227884d0146 0x8c0518273090a) (w 0xc04d8a25005a 0x180c3a24057806a 0x18f40cf873b0e7a 0xeb4011804100ae))))) (q (q (q (q (w 0x28c0168a2504e6 0x63c00180350136 0x802001c03f0226 0x1cc0918007070e) (w 0x226c099402380ea 0x43c01a80330922 0xb42838898805b 0x3052016c003006a)) (q (w 0xd401680418a0e 0xd4020402d8006 0x5a401c40418006 0x8a01cc5010fb6) (w 0x1244099812d01e2 0x43c01c88990066 0xc01a802d0082 0xb622887d68047))) (q (q (w 0x30403d809d08d1 0x226401980750176 0xc01a8487026a 0x1bc10d40238046) (w 0x8c020cc150073 0x140a011c003006a 0x86c44c84870fb6 0x8c1d48003006a)) (q (w 0xcc0378c1480af 0x15e001803500ae 0xe202ec7cb0f05 0x31fa031c003006a) (w 0x140c26087db087e 0x43c096800501e2 0x18e02b8063090e 0x290c1398d570c79)))) (q (q (q (w 0x12441fe830d03f2 0x4b407887ef0266 0x226460a8057021e 0x8c01a800300c6) (w 0xb7c1a787ea80af 0x13d42988b1f0c1a 0x11c408783fd0bee 0x16143f7894107ce)) (q (w 0x4d42d188990906 0x18c60a80570046 0x91a001c0350006 0xd40018a4b15f6) (w 0xd3c0c282728047 0x160c443845505aa 0x1c640bc81770406 0xaf40ee860b1546))) (q (q (w 0x208c3bd87eb0672 0xd444c802d0f3a 0x9cc03d80d280af 0x1fbc1ca80bb0182) (w 0xf4001824700da 0x18e01a8899182a 0x1a204dc2790c79 0x193c03d8aa50482)) (q (w 0xd444c806d0136 0x115414a805880d3 0x18c032806904e6 0x1b401682bd00ae) (w 0x305401e8003048e 0x131425580351132 0x54c011803f0cc6 0x15e01a8003048e)))))) (q (q (q (q (q (w 0x39c33181351605 0x132402b80638212 0xd444c8c150046 0x53c63584f48047) (w 0xd460a8109087a 0x1a60ce882c80af 0x15c12381531516 0x8e01a80030046)) (q (w 0x2e40fc846d0265 0x4d4091800b007a 0x321c07780f117de 0x16c0a980610792) (w 0x1a412384cb00da 0x226460a800300ae 0x250202bc023006a 0xff43f7826d0f5a))) (q (q (w 0x48c01e80bb0172 0x1841e48b150bb6 0x226460a806d079a 0x1324031405b806a) (w 0x16c12380e702de 0xd444c8c150006 0x54c0a7824680b7 0xd4011805700b6)) (q (w 0x121c0af40238006 0x232c352819507f6 0x20c202bc003006a 0x15e011805702a6) (w 0x10f4260814f0949 0x3032011c02300ae 0x233446581a30952 0x14d437e8003006a)))) (q (q (q (w 0x29fc51240578046 0x14d401a8057125e 0x245413940238046 0x4dc46782750d86) (w 0xd40c5818f1276 0x120422f40578006 0x293a02dc035021a 0x331c21d81b9036a)) (q (w 0x1861b980030906 0x15c03084810edd 0x314011803500b6 0x7ec02140579752) (w 0x3532021c0bb017a 0xf940214061828e 0xfc06b84db0dc2 0x16c04b806d00c2))) (q (q (w 0x1fea021c003021a 0x17743378a4f03b6 0xc0da81b90046 0x62449d8b4704e6) (w 0x31401180570086 0xc49d86608087 0xd45128d4b006a 0x67c3e740438086)) (q (w 0x1c6c01f40578e6a 0x12ac0cf874b0672 0xde202bc03500ae 0x232a02dc14700e2) (w 0x121c15c805b1902 0xd4269893b0a02 0x32c202dc8250006 0x121c45a88b70162))))) (q (q (q (q (w 0x6f40cf83fb0952 0xc01a88cb001e 0x15c31e40619276 0xeb41bc8c9302e2) (w 0x2d0413988b500aa 0xd40308b43028e 0xc3202ac04300b6 0x10ec097803b0382)) (q (w 0x106c663845908a6 0x121c00180350842 0x15e2438507021a 0x10e02a806f0085) (w 0x4244e881ff1649 0x232a02ac4870006 0x16e352800f0332 0x18624389030855))) (q (q (w 0xe741d4803708dd 0x221a01bc48700c2 0x3d401f866b0696 0x66439a8141006e) (w 0x15440c80231a5a 0xd4021806f0436 0x18634d85dc806f 0x13541c583510f0d)) (q (w 0x240c281842b0956 0xdc3be876b0ee2 0x86c40c8d49090e 0xde01a804300de) (w 0x10fc1ce868908dd 0x21458e89030856 0xdc3b985710e6e 0x15440c84870046)))) (q (q (q (w 0x10c03789250436 0x32fc21f4037806a 0x18e1bb83e507d2 0x1c64e880df1159) (w 0x18e03180df087d 0x31c2032c0651051 0xbe450a40978006 0x1fbc2d184710bee)) (q (w 0x4d41f384831132 0x10c01b8035182a 0x9cc04c896e8137 0x1a0c44f81d103b6) (w 0x226401f82bd0bba 0x65c237409d806a 0xfc211843f05f2 0xc123809d0046))) (w 0xd401680970136 0x4ec043006e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1105953),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,247617327665770370719444885529),(10,10201186361),(16,886396503889432470876431417416),(17,14698364961),(18,67706967138865037586153502),(19,534853572365972554773314044048),(21,247603725516224686323537100806),(22,8265006138415519318049),(26,1581089),(27,123709085401121),(28,1013415479879073825),(31,114),(32,105563720712225),(33,12483551265),(41,129660024460957366941220875),(42,8301976169613924368417),(43,8301750989632421576737),(44,792727552393306248),(45,58034269170234212299620385),(46,113648325283739071741886494),(48,321),(49,8043735295270871212185),(50,8855446067260836151329),(51,15906463915),(52,9298167925029865488417),(55,1843345),(56,9335025394825290735761),(59,2535548817784198423388617124937762),(60,9335137991967364071457),(63,963203790936997240536834424849),(64,1504246261308596231),(65,129204361617547),(67,106114550325401),(75,14027382817),(77,977396030587281441),(78,941354586500243489),(80,1053965471060451424),(82,1139531657909903416),(85,1657439569421631592),(87,9335137998014946959561),(89,409860003831472142),(91,517972784979501082),(95,869290945954390046),(98,123155973808224),(99,797233351043711040),(100,8782530966035846037480816169443342),(105,11878653966),(106,120408268595339),(108,2515288693821595278891962281033762),(109,128657558593683),(113,7859114700806605160595),(117,1135035757280256099),(121,1013416029634896016),(130,3416435),(138,132504104591513),(140,503637011892219260677503533414140478570502),(144,123314123386406114666217497),(145,14228750536),(146,139103322218696),(147,1013394038798295177),(148,972892981655945350),(152,37783175096033157212422223),(154,14564294809),(161,27202970916778938684489734),(162,58034896418084462187855936),(171,9298244509315087335596),(172,8080511661237051899962),(177,945868085222645907),(179,123709756219537),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(208,106110590083094),(211,6862846396840844402710),(212,80273610948643),(217,15101272268),(218,94018043199622),(219,100953570727747033158467615),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(225,129204428857517),(227,1072108970650359255324858507286),(229,18777373921610477886369351150615273506),(230,139103321661585),(231,1139540462862491827),(238,413),(240,792729753027199111),(244,1139516821147426961),(247,196819158507561),(249,96218677174414),(250,12416508038),(254,10551893411576533925905),(265,1193225997353045569094503711557484119368810506),(266,10994736874783114616842),(267,10994736881380184383498),(277,1053937981860438154),(278,72846414716920335732826208),(279,117581687070618017579352148),(280,63225878364186),(289,7505387883296789250697935456788507),(291,67706930159792552986853409),(293,61484137663792735275636012979342237723),(298,11142342363015744405542),(304,20605366681673886991663950783471468578),(305,792729752825872427),(313,1425454),(317,355810211233259546),(318,1008911879848075288),(325,2271877479334687806636249575604240),(331,1085466478256726191),(338,842257802512646278),(340,1396221995074936870),(342,563013182924087338),(356,1139534415481421978),(357,12081062034),(360,87421443252270),(364,16980385945),(365,477898052143236696720227385366),(366,2028369720335754596056372753874959),(383,11806208973589042167833),(385,2028481148238765680724331976663062),(391,128655746220089),(392,2515298595527229470358364567773218),(393,3355828246),(400,52174531574135881825911143057185972270),(401,145657469609199642671983077534381105168402),(402,129362183934707522983125018),(404,8892344059006942453791),(409,463040959721879217877926723598),(413,684626311553138704),(417,307039355139028688265558687778),(422,2515308503280075556285756197109812),(425,175926223011872),(426,1441187618913386528),(427,1441187618644951072),(433,139104395952333),(434,10551947481160811274251),(435,7084067697090454093866),(436,508942495779119121),(437,916183835901705955752018722866),(439,1805998431794724936),(445,70729023293852647565451346),(446,132506252378321),(450,1468216364308684806),(454,284758551491075350497931313166),(460,206715971444761),(463,123705258926103),(464,1058466873409265803),(466,1134994527406342268),(467,132506990485680),(470,15100739608),(472,12987503206981721399328),(474,2332724719933924086383570313297926),(476,901257829322032526695904673803),(477,11806970155047147929632),(481,262473514573395310948597170186),(482,67797402372311844229080462915116040202),(483,1139539913509396685),(488,91280983642259673844105254),(489,2398342472748729884694),(493,11878801440),(495,13651644576712425685042),(496,121510666264714),(502,481935193277063238),(506,30512035821975053840924863109280808301809214152731),(507,1504246261309063182),(508,827016490425868965929550397454),(509,123707944271896),(513,19109680920556404512522970366168260634),(521,109412398879118454434783311),(523,435612939515515381987260193317015376887824),(524,1135012667066310720),(525,123709286916241),(526,309516747223505266433723891746),(531,16617317566371968862434687165588037655),(536,87421376143384),(538,1522266157712302098),(539,547222695745580433061920735368),(544,139104396083376),(551,16175079644),(555,134704805863570),(557,995412625906122888),(558,995414278193504406),(559,864778549764112448),(560,106114617434264),(561,995412627986522262),(563,9335137998015014060236),(570,12550791341),(573,409868250168680467),(581,106113543634990),(582,1139539913442271385),(585,1585320401323098144),(586,9298140885286065512464),(587,206715166064696),(588,1558295504352788506),(589,14698373298),(590,111833755868118620042059826),(592,8043428966921446613014),(596,87421308977176),(604,37480390175752495332687944),(605,810742502202212376),(606,8117553744529989263402),(609,139102919499930),(611,139104395944141),(616,132506252083345),(619,1396221995074936879),(620,106110590083119),(622,563013731606028348),(623,12322861933837510909966),(624,123705662513182),(625,1058470167917576331),(626,9297870661063897899023),(627,16980386011),(632,10201333784),(635,206715971502168),(636,1585320401323032608),(637,1585320401054597152),(638,864777994169081898),(644,11807055750386760032288),(646,10551893412126692392977),(647,206715971108905),(652,7084387426824400338976),(653,58827831894030),(654,15101296785),(655,8892384591956231471278),(659,1693550280258109513),(662,864778000074809377),(668,1472695771055865862),(669,123617277192009960051195936),(670,206715971502136),(671,13355929156955920621615),(672,61147003104703471804896168096360169516),(674,129207784169611),(678,170427658133526),(680,9298140877039728304144),(684,132506252345520),(692,35737886392352),(693,13577366650333038387277),(695,277331515939561726010775109666),(696,8043645209524696244251),(699,1657386792527921232),(700,1711436585663037500),(701,139103993299149),(702,63229100097574),(703,63229167231018),(704,16980517037),(705,1711436585662906428),(706,1008911880251097121),(707,1080994218401956012),(708,1135037413930541228),(709,9298240006267967209642),(711,76171181784504590567866398),(715,1657386792259289136),(716,202317723697200),(717,17594266599438),(718,2515303549404298113320173177192482),(719,563013182588461147),(720,53332488683552),(721,14832836817),(727,13651113095330808610855),(728,7343088965789655503642497999257626),(729,11031603344631304355874),(739,141574081956652013061740298643342526529568),(741,113652751979875015265288244),(742,131956428898385),(743,3758506006),(746,4237642504136466491768013975001586379323285538),(747,4243043903918284472346),(748,7785349176),(749,8634085138376321482785),(750,432),(752,420),(753,416),(755,428),(756,63140865388219903370051416335550390344),(757,424),(758,32438948806682),(759,563009333223759931),(760,17594266632214),(766,8265123235304366096417),(767,481935193277063182),(768,63229099819046),(770,63779392733266),(771,13873032535990797680696),(772,13577312602188029493265),(773,32989308665882),(774,7584022584),(775,508960090113040416),(776,11806425149670160719904),(777,4169401058205087760416),(778,1751918947952836614),(779,14698143886),(781,716154810164428846),(782,34456525915544701768908806),(783,14315123789751604543522),(784,1053962719663906954),(785,1823976541990764550),(786,1841990940500246534),(787,15089887040847405711394),(788,111230510447945214348632144),(790,486447589735653418),(791,481918149437308975),(792,3547451),(793,35738154827808),(794,123616834470152191827386402),(795,3350797),(796,1139461838921539640),(798,12885426223),(800,436892599731879950),(801,1139531664957317272),(802,309515235143776440974586429471),(804,26391433527334),(806,3514655),(807,3221610510),(809,563012083009732650),(810,307039355139028687715802873890),(811,1769969634775760968),(812,32989308600346),(813,3187015),(814,131956496031856),(815,63779392602162),(819,1080943079768596527),(820,13873032509602518220856),(821,63225945612314),(822,3154460686),(823,3547439),(824,24025776169),(826,2312442301262406305528384630046738),(827,508963937799495697),(828,684627416971264024),(831,106394770266968808303108128),(832,68727194976281),(833,3547447),(835,111225787599529899735916561),(837,16980353224),(840,80273610948709),(843,6980042808),(844,3449191),(845,3547457),(846,1787984033285242952),(847,136123747942612255256235573757686520561670),(848,3318099),(849,1824012830304206920),(851,292764765259038737),(852,1837523629186318408),(853,1080944184179867760),(855,12953518129),(857,123709890977992),(858,7464233777429623054588759731994696),(859,409860003831472150),(861,3514703),(862,264949393471234821048244518918),(865,1053922586415644778),(868,96720965439677298989531168),(869,50583642456090),(870,3514715),(871,111838108835827811588194388),(872,8855148785699662454826),(874,508960089508675609),(876,788223402808057895),(878,96723363809152959758860320),(879,1085473625149415595),(881,132502963200105),(882,12986944727088460570656),(883,3481963),(888,13577668425045861343312),(890,58830449360938),(891,869296444452053127),(892,3481969),(893,14020088509751536082989),(894,14698143891),(895,1080947479962943520),(896,3449203),(897,131945757794336),(899,563003285842886688),(901,129207784136843),(902,1135030261601239129),(903,1053947873639292992),(905,16175046861),(906,1396217599444803643),(907,4612208498113818460225),(909,68727195009084),(910,869293696008708231),(911,508960090381549647),(912,138546317779022),(913,12987016787981905428497),(914,35738154893344),(917,8633940996796946661425),(918,7785349145),(920,3874194599632636837922),(921,562985691509030944),(924,1139543212648317146),(929,12550660142),(932,9335137998015013806219),(936,12953485464),(937,1010265462141132823407404638240),(944,1085491220020134100),(947,76170591758938245439946782),(950,43434669105163),(951,105563787763776),(954,139102986526891),(962,30225543778783187941187601),(964,1085495067505197165),(965,481918149437284378),(967,837749804301860922),(969,869293696008708238),(971,1139543212648317098),(973,981864992377716826),(975,2028481148239097785160906572029975),(977,1360193202686386218),(980,3689619063158300008474),(983,960673812940915499691307376719),(987,37783101264017565820608544),(989,1135039060378517592),(990,20804083734),(991,9298240005718076661856),(992,277331515939638287204775952418),(993,98967590625448),(994,436899746691670033),(996,139104596926637),(997,113648324914420262663290910),(998,3568255355512842314900971159197495528282857478),(1000,1080992561147805795),(1005,15101305032),(1008,7120893604853371289614),(1015,132505379938449),(1018,436897547668365329),(1020,7383693401798483610300884095459404),(1022,810744151738220686),(1023,1747451636638908488),(1024,15089702383366206349318),(1025,15101264017),(1029,12953542815),(1036,16175079577),(1039,109415830320294435230318634),(1042,15101198540),(1045,7342856270845887787157871693488224),(1048,15101288602),(1050,12953485483),(1051,17531121683048928624328710),(1052,12550791327),(1054,8892344070006086434985),(1056,1693422187086413880),(1058,35738154696729),(1060,7083986624050152865809),(1061,1053905541971689514),(1062,1080969473349263407),(1063,24025825315),(1064,12953411737),(1065,896339316432751875460639875102),(1066,132506990543048),(1067,1612351896101412902),(1068,108207494769468566795665455),(1069,2292159902540046377447467346436130),(1071,522474735742189600),(1072,8264979067335235330075),(1073,9335137992516986101964),(1074,3023151),(1075,206715971575896),(1076,1080983763846643793),(1077,1697920285397155862),(1078,9298240006267967611082),(1079,8633940981403917746235),(1080,1139542662825386129),(1083,108207494796490164559937583),(1084,3481959),(1085,8855446063957603205152),(1086,7785554008),(1087,16980517089),(1088,139104396075184),(1090,12550660243),(1091,63225878478870),(1092,3547423),(1093,166029477404714),(1094,15101141137),(1095,11806425149669892284448),(1096,15053106169082507141192),(1098,16980385881),(1099,11142315338119512449038),(1100,1008911880251637793),(1102,124523528821360612035919904),(1103,170428664791078),(1104,563003285842821152),(1105,1711436585125765173),(1107,32945368614000418885812230),(1108,8154325639884241059904),(1111,1139543212648317130),(1112,9298244509314483323048),(1113,2515296122368783587787465577086982),(1114,10671571097),(1115,10671562894),(1116,11806479192865622130720),(1117,76471679362562207540445216),(1118,9297875165764312334382),(1119,3514721),(1120,1396179110363332655),(1122,3449143),(1123,3416379),(1124,1134987379708313724),(1125,864771402066083904),(1126,1008886590141939808),(1127,837756952268292154),(1128,15101296793),(1129,112160454893704),(1130,87421510361227),(1132,3481903),(1134,5801323809674264364125649811922976),(1135,14942074387581001416719),(1136,1751918948825358346),(1137,14351832620417824284678),(1138,3221610538),(1139,12953444525),(1140,1414199006430928938),(1141,15053052125886106181711),(1142,123158187999289),(1143,2535548817784198423395765091368994),(1145,1425447),(1146,111230473617480518912974896),(1147,10671562899),(1148,16980344949),(1149,7084387457061372788762),(1150,1134993975368638494),(1151,123709555286161),(1152,132504104665263),(1153,15101264077),(1154,96723363782131361994588192),(1155,4868357704340248473414348109504538),(1157,16174817453),(1158,196820165247014),(1159,12550832298),(1160,80273610948686),(1161,1053929181941620766),(1163,1053965465825337440),(1164,132506990280872),(1165,60149737269758787654810196241998233606),(1168,117270416639033157420859424),(1170,864777999538044961),(1171,10671497351),(1172,10551749296938616569873),(1174,1693422187086487608),(1176,170426852646934),(1177,115462009700441),(1178,1666400589322010674),(1179,1053962723422060682),(1180,8265127720761850642528),(1181,1302675),(1182,13355924648407215857675),(1183,326701980344701923074022155716087414603782),(1184,1080969474289303585),(1185,102816753819802),(1189,8633913992245169733770),(1190,1053941280395296874),(1193,247605539200129040543652315146),(1194,8892393616199057277072),(1196,105563719933982),(1200,86871619608606),(1203,196819158614063),(1204,227),(1206,837765199746654367),(1208,96768433111086),(1210,16980385972),(1212,139102986330258),(1215,131957099675753),(1218,16980344941),(1220,3416427),(1222,12550873258),(1225,8634121175970641477738),(1226,139104597319899),(1228,68727194976312),(1230,1053963273782313164),(1233,13356005721448725102666),(1235,9298244509318241820880),(1237,13577312604388730871887),(1239,1585320400450560032),(1241,4362469408),(1244,98967590600782),(1245,12953452601),(1246,130307229155533),(1247,196820165476422),(1248,94904624852840169098043423),(1249,12765561280205473407007),(1250,1630361895557636173),(1251,1062978719844090060),(1252,134704402735253),(1253,10671538315),(1254,10551893412126692425745),(1256,118757524660360),(1260,1581105),(1262,132502963167313),(1267,111225787599529900205940815),(1271,1396179110765961254),(1277,563012083009781840),(1279,96217938993297),(1280,1080950778497736734),(1283,1801502528748806162),(1284,16980475997),(1285,1139542662825017516),(1287,1085496717980950733),(1290,138554571948088),(1292,307042983687456028022492430370),(1293,132504104665233),(1298,1008911879848984609),(1302,13873032530498339897440),(1303,1085463728135282833),(1307,1441220604597805088),(1308,117269494144196338226946082),(1309,13429788193594314203180),(1310,122105197422654854925770786),(1312,14698373290),(1314,14905446625006609326090),(1315,129205167055002),(1318,12550660238),(1319,1058470171877130378),(1320,106114684625049),(1321,106114214731921),(1322,12953493657),(1324,584374197506495571929278431372),(1325,12322906976431257542670),(1328,12550750355),(1329,96218677100583),(1330,1666395641519816763),(1331,16443138194),(1334,896344759624742161511382515786),(1335,98416425255046),(1337,1080966172868739123),(1338,1053947873706115122),(1339,102816082509963),(1340,788210208669253766),(1341,972878684850667667),(1342,1008926170479853643),(1345,1396179110363332646),(1346,29922832695026112912244742),(1350,1666395641519890482),(1351,129207784546474),(1352,86871082655759),(1356,12550660246),(1357,1085496717980688557),(1360,12322934001327489499150),(1362,864777994169081871),(1368,96217938968711),(1369,96217938993287),(1371,102816149790893),(1372,102816418185362),(1374,102816149790890),(1375,14832787611),(1376,810742502202261534),(1377,864790096045736000),(1379,9298244509318241452204),(1380,129207247388810),(1381,102816753819818),(1384,833262699832230047),(1386,1396207701423775800),(1387,120960306487444),(1394,12550660235),(1395,11745353863),(1396,1139544862251368620),(1398,8670987648018593210506),(1403,96768768532615),(1406,12987016787981905813536),(1407,8633913992795529773222),(1409,7969898747490334834833),(1414,8634058098081557733406),(1415,12765628834750780792858),(1417,9298167939323516395550),(1420,53330676416537),(1421,711652310518538270),(1428,8892199937224012447774),(1429,8892344068353730928655),(1433,1080994218401956027),(1435,1612351895698735142),(1437,130305752514731),(1438,96768767614991),(1442,8707921672960638042284),(1443,96217938968721),(1444,1414190210337841178),(1447,14295818374),(1451,138554572185712),(1452,247606446115881703097323814922),(1453,139102919409851),(1455,16980476084),(1456,7464521003396424265348751385165871),(1458,8855148803289835233310),(1459,120410617364555),(1460,1396179110363332630),(1463,53332488618016),(1466,53332220182560),(1469,28455182449),(1470,14698143879),(1471,12987070831177367224352),(1473,1819518574713471015),(1474,94018513068170),(1475,1008893184392421391),(1477,109412398870107956040917039),(1478,12953444497),(1479,4612194984014454849553),(1481,747805852612901954708832616486),(1483,1058470171944280203),(1485,102816485163155),(1486,1012665177457881444316610887714),(1487,1842027227001487394),(1488,123617277250580948489543714),(1490,96217939001489),(1492,10671497355),(1497,16174817455),(1500,1085473625216540847),(1503,206715971575864),(1504,91282754682837882812882986),(1505,170427658133545),(1506,767614100101202774585883484187),(1507,9298240006267967332527),(1512,132506252443793),(1516,1441187618040840209),(1520,1058442131310518414),(1521,12886147129),(1522,508942496047685664),(1524,9335119933581074186256),(1525,139104395993293),(1531,62126769430560),(1536,1135039063197065294),(1538,594245071879327059109264850984),(1541,1612351895698735151),(1542,14698143894),(1545,837756396002205711),(1546,1008911880251703329),(1548,981883686357368922),(1550,83569393999950),(1555,837753100084912186),(1557,869293696008462448),(1563,68727195140188),(1564,9298240006262598221958),(1565,13651725653608265285682),(1566,12953395353),(1568,1000289707918863523600560095266),(1574,9335133468023953154219),(1577,8633913992243559088167),(1582,1085497267669663952),(1585,1062978719844090057),(1586,101165338615944),(1589,139102919475354),(1593,9335137998015013798062),(1594,104580717184511244448808986),(1595,13355960682152842616874),(1598,12885540921),(1602,12550660249),(1604,15101198489),(1605,96768768434215),(1607,842269349062525062),(1609,16980386008),(1612,102814606057612),(1613,139104396075208),(1622,99516138332300),(1629,12987016787981637378080),(1635,7969939305726108442758),(1642,1139542662825058476),(1643,3408064),(1644,105565598990393),(1645,12953477266),(1646,8855419042361449373723),(1648,129205166882955),(1649,16980386000),(1651,12550774954),(1658,981868287690530839),(1660,8117549279416155275410),(1661,837753097937174585),(1663,981886983951990811),(1665,86871284777103),(1669,131954281152569),(1671,1441220604597854240),(1673,65893541556477996263014432),(1674,1135026959375114318),(1675,1080950779504091151),(1676,10671562767),(1677,1080969470195408960),(1678,8855274878243026100282),(1680,72844901885736361194102814),(1683,972877035583225992),(1684,9335065932722649694272),(1687,139102986510516),(1688,70730204092622452745166912),(1690,139102986379445),(1692,1630361895557537869),(1693,1053944575104409658),(1694,1360145915297792047),(1701,10671562891),(1713,6862977012776253407290),(1714,1630431714076123171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf421d80630245 0x27408489d108de 0x305401180970136 0xd402180371132) (w 0x5b406f812880c7 0x2c0c05a812307ca 0x39c084800313a2 0x4d42d18ad68137)) (q (w 0x226460a80e70136 0x26e0218035006e 0x1a467c89c90bf5 0x1fac2fe871f0962) (w 0x10c60a84710046 0x18c3f787f3006a 0x168c44c809b0b0a 0xdc60a813507ce))) (q (q (w 0x7ca04ec0350086 0x11bc10182730132 0xfc21f82310c7a 0x26c123809d012e) (w 0xdc01688990006 0x18c3b980230ae2 0x176a04bc043006a 0x5ac255870b161e)) (q (w 0x2264004806d19f2 0xd42c280230bfa 0x10ec0b140998086 0x179c3668099048e) (w 0x15c4001838912d2 0xddc1b987730046 0x10c01a8c1501e2 0xde01b8063012e)))) (q (q (q (w 0x10602180350081 0x18e02080371911 0x16f42cf87170fd5 0x91c5c28a7a812f) (w 0x154c4e385550796 0x2efc17780970aba 0x25a402080030a62 0x8c0ee87090bfa)) (q (w 0x10c01a80630b7a 0x2666318854812f 0x167c2bc83390fd5 0x2644a0409b8b7a) (w 0x15744b48037012e 0x77438c80690136 0x10c01680230bfa 0x14f204bc03500c6))) (q (q (w 0xc5c39884dd11da 0x4c42da842f056e 0x142c2b2856718ee 0x4144c485db1aca) (w 0x26601a85bd19ae 0x16ac14e82a31689 0x13dc43e852f1282 0x25a401b809708e2)) (q (w 0x2642ae85bd1132 0x1c2403487190136 0x8c2fe858503ba 0x10c0318035005a) (w 0x25e31386a880d3 0x19c42da85c10b7e 0x158c4df8381057a 0x14c4427850b0ac2))))) (q (q (q (q (w 0x26628a85e10d32 0x2e141c4807108dd 0x15541e58371048e 0x22640018553138e) (w 0x2642a44071806a 0x1b1a04cc50b077a 0x14f4225847f0cae 0xd3c20084050c1a)) (q (w 0x16642bb88230fd6 0x176c038855d1356 0x25a408b85310132 0x77438486f30bfa) (w 0x161466b81051312 0x18c01a802d00d2 0x19401180430082 0xb60318043006a))) (q (q (w 0x142c1de89850a91 0x1e41b184670bb6 0x335c4c485fd12d2 0x157452c40658b0a) (w 0x176c28583bd0a92 0x226403a85850bfa 0x122409a868b0af6 0x26240348065005a)) (q (w 0x8c01a806319ae 0xfc02080370086 0xb614e82728047 0x91c0a8821d065d) (w 0x8c00180731932 0xde01a8899182a 0x8c0a8832f0045 0x9cc13688e48083)))) (q (q (q (w 0x104101822100b2 0x544656800b0076 0xd444c8c150046 0x7e421b400b806e) (w 0x5b4006803b18ca 0x53408480e7195a 0x8c001800b048e 0xdc01a8899182a)) (q (w 0x3416280e28017 0x39c581803b0246 0x4d4469814d0212 0x2c0368075048e) (w 0xd460a8899006e 0x173a005c0230006 0xe2422e400d8562 0x8c00189430a06))) (q (q (w 0x3a4693812f007a 0x121c00181c10212 0x6d455c40378016 0x424231841a807b) (w 0x140c283830d007a 0x121c0118003006a 0x106a020c0370016 0x141c01e810908b6)) (q (w 0xdc01180030a06 0x2c24380410076 0x16c02a8506806f 0xc01a8487006e) (w 0x2c01a80390016 0x2c08b8038806f 0x1bc0054039806a 0x2f044328b60807b)))))) (q (q (q (q (q (w 0x88411382730fe2 0xca4492832f0406 0xb643fb81510ee6 0x2c01c83fb007a) (w 0xe601a8023006e 0x19bc1018bc104e5 0x1bc2ee832f14ee 0xd429681511032)) (q (w 0xe401b800b0046 0x9cc0ed83328017 0x3d40c6807b1072 0x17c00580230316) (w 0x56c46a818d109a 0x2c41c8273006a 0x22dc25d40378046 0x7040de81bf033e))) (q (q (w 0x232c41c800f0152 0xd4011800b110a 0x15c005400f8006 0x9cc13c864e8073) (w 0x293403d86ab1072 0xc01a88851196 0xe01b800b0046 0x2f8c54c89990749)) (q (w 0x141c26a803f08e2 0x3c212803917a2 0xc011800b006a 0xe011800b15ca) (w 0x289406281a30edd 0x2c0018c8504fa 0x1e6a001c0350046 0x2ea4152400b8606)))) (q (q (q (w 0x2a6444281490226 0x3d40d384a8801f 0x8e493893b1752 0x14c32c823d00d5) (w 0x18dc312820b077e 0x190409080ff01f2 0x22842a040358bce 0x2bf43d4823508e6)) (q (w 0x225c12b860f080e 0x1bcc1368c2b04b2 0x26bc2ee866f03ba 0x29541af85e7117e) (w 0xc3f080350862 0x2ea40d48691015a 0x1e6c13989271276 0x52c03d809f1222))) (q (q (w 0x8c0c5818f026e 0x249c49d8ba90f1e 0x3d400584a88047 0x6a4348818f0c2e) (w 0x343c464400b9276 0x83435586c30f2e 0x193c336869304f2 0x6d40dc800303ba)) (q (w 0xd403d800a806b 0x9cc49d89110f1e 0x249c5d480230ede 0x1a0c36c82ea8017) (w 0x177417b8b1901ea 0x27fc04f8431031e 0x6d4011876f0016 0x249c49d80c51752))))) (q (q (q (q (w 0x3242ee400b801e 0x172403b400f84f2 0xd65d982728047 0xc2c303890b1299) (w 0x29541ae803785de 0x77438488430b7a 0x25342dd87c88073 0xd741af830b006e)) (q (w 0xe40ee870914aa 0x1adc3728426806f 0xfa01cc1dd0da6 0x2444004037806e) (w 0x1ec62982ec807b 0x1062ee859b0d06 0x10e01b847d0ec5 0x20fc3a2841516e9))) (q (q (w 0x14e001829b0532 0x20fc5ba89dd0d2d 0xbf400180530c1a 0x10e02180370ec6) (w 0x1962029c0370ea1 0x81407285cf019e 0xdbc01185e50c76 0xf6422681f10972)) (q (w 0x124c1cc8497072e 0x1c2408e811f09f6 0x11f417e863f0da6 0x20bc3d3848f03ba) (w 0x1d8c02182730006 0x8e02982cd006e 0x125c1cd88870699 0x47c5bf84930732)))) (q (q (q (w 0x77431f86d30e12 0xc41780231036 0xdc3b1847d05fa 0x1e02011c053059a) (w 0x1e9c40d80131016 0xdc3b182fd105e 0x3424d40138fba 0xbf401187dd0026)) (q (w 0x2032006c0370ec6 0x1e0400587450fea 0x11f4274800d01fa 0x210a006c0370ec6) (w 0x12ac2dd85bd0bea 0x1b3c2918a828027 0x1a8435184af0686 0x16bc44f40238376))) (q (q (w 0x7b44778023056a 0x20bc3d380130a7a 0x178c08281dd0e12 0x11cc23c85dd0d06) (w 0x4e11c800d0fe2 0x14f429785951325 0x14a2011c3fd04da 0x1774341889f0b5a)) (q (w 0x343f885e10d32 0x76c14540378ba2 0xdc0f385c7081e 0x8c2e885c10396) (w 0x1c9411c801316de 0x3423987f10776 0x1c24349882f0f4e 0x6c300401383ba))))))) (q (q (q (q (q (q (w 0x13c37a40238032 0x8641394037809a 0x14e31c85a08087 0x9ca02ac6c904e5) (w 0xa340e14057948e 0x16e430881480b3 0x1cd2031c3490641 0x5345cd40658a1a)) (q (w 0x2564309878280d3 0xa4455b406b8ee6 0x1c62088b7480db 0x1a4c39980631171) (w 0x18e2f188c703ba 0x1ce0d681ab04b5 0x109a03ac2d50af1 0x1b943ec8077935e))) (q (q (w 0x20ba03cc5e7117e 0x26637485110ff2 0x26203cc0790fad 0x1b944d7803911c2) (w 0x17c41b28d65117e 0x281a01cc5e70c9a 0x84434f40998002 0x2a0c081833703ce)) (q (w 0x2cc2eb89b30462 0x33fc4068c7d0d6e 0x1f9c40487950fa6 0x26e2ee868302ea) (w 0x1f9c3e98d0f1025 0x33644cc87e2813b 0x2b6470861e8153 0x2c614484151139)))) (q (q (q (w 0x2d61ff84b709f1 0x2e610a86230cc9 0x1f5c3ef840716dd 0x2e1c00740bb8fa6) (w 0x144c28a89aa801f 0x1aa42398752817b 0x60a05ac0b5135e 0xf42f840c18206)) (q (w 0x404312403d8b36 0xbb201ec03d0206 0x21426f40c5863a 0x18603085088193) (w 0x19c42e782330ca9 0x1e44d9835318ee 0x1f4c3ee8cd91a76 0x1a4c3ea87d90f1a))) (q (q (w 0x26242f0869903ba 0x50401c407999ae 0x1f1432084b88073 0x105c4d785bf010a) (w 0xe43cc881707be 0x23140ee86d30d26 0x33e15e85e10e02 0x146a04dc09b1009)) (q (w 0xe4067881b012a 0x23744e684168073 0xe402d879d1046 0x1a4c03c82bd0136) (w 0x23142f3864d03ba 0x5d466b89890bc2 0x170416785b48073 0xd4c33882390686))))) (q (q (q (q (w 0x1f643c68d3b1366 0x1a640ee86930bbe 0x16da03cc5e10e02 0x1c044ce842d11f2) (w 0x1e415e84cb0bc2 0x177c0308039098e 0x11ec45940398b1a 0x2cc00b86f50a92)) (q (w 0x15244e183dd0d6e 0x26e131827280f3 0x2cc4e0823100f6 0x177431882bd0282) (w 0x33e26585f68167 0x92a06bc42d0485 0x170418840e3826e 0x33644d983530cd2))) (q (q (w 0x1f7c0ee86930e12 0xe42ef87d90f1a 0x238c40b861e81cb 0x94404d40e78282) (w 0x39c0c0823100f6 0x7440d5801d03ce 0x9b41e98335066e 0x26cc17c8353113e)) (q (w 0x19340ee8693057a 0x3942f088c50bce 0x11cc23c86b4803b 0x2ec30780e58de6) (w 0x1f4c20387d903ba 0x150c2ef80e78fbe 0x4f449f40e98072 0xcdc08181d7139a)))) (q (q (q (w 0xd4c1e98a83082e 0x1c0c6858a7304e6 0x1a4c40787ab1066 0x23142f3864d03ba) (w 0x11cc35a40ef8bc2 0x101c3078afd135e 0x216c35a40bd817a 0xcd423984790396)) (q (w 0x31f44d983530c26 0x14c442780bd1012 0xe42a185df01de 0x77437986d30d26) (w 0x3a607485e10d32 0x208c3ce8175001d 0x15744758576801f 0x17042df85f90c6a))) (q (q (w 0x28b44d984cb0b76 0x14c4411879d100e 0x1bcc01c8829003a 0x3a607481dd0e12) (w 0x2714077c4730971 0x1f4c05d887b135e 0x1b4c3ec87dd1a76 0xcdc49f40bb83ba)) (q (w 0x1c94338893d0206 0x20fc685850b07a6 0x26242f08699101e 0x3c6381827319ae) (w 0x11c4009850b06d5 0xbe4174861301ea 0x2ec0788531057a 0x1c0434c88c50bbe)))))) (q (q (q (q (q (w 0x3a466b89890bc2 0x2ee00e848f0072 0x165c2a7826d04c5 0x3c1f883f304e6) (w 0x1ec0ee86f3100e 0x215c298818103a2 0x1f5c41480e3137e 0x7405d8917104e)) (q (w 0x193434c87011312 0x3a42f385e119ae 0x143c29d400f8072 0x1f4c2de80b519b2) (w 0x1b4c3ec878d0fc6 0x7600781dd0e12 0xa2c30f88e31399 0xcdc0ef81e703b6))) (q (q (w 0xaf41a9889f066a 0x26cc687883b0f66 0x1a4c2c6801d013a 0x23142f3864d03ba) (w 0x1f0200ec00f0bc2 0x28dc2c18579060a 0x16f419c88b90e66 0x743eb879d105a)) (q (w 0x3c0ee86930e32 0x17a200ec58d0a86 0x2284383847308f2 0xe60ee87190962) (w 0x11cc23c85d50a79 0x21f437987090e32 0x1f8c29885bd03ba 0x2763ec878d0fbe)))) (q (q (q (w 0x1bcc05dc0bd1025 0x150c42381dd0da6 0x3a617c872481c7 0x27407180f18672) (w 0x217a04ec01d001e 0x20b42de85310672 0x7404e87d71052 0x34e45b7401d801e)) (q (w 0xd0447784730e62 0xd4c33880a90a7a 0x262451b852705f2 0x335c34d87090d32) (w 0x17742de81dd0bc2 0x1e343ee87e31a76 0x1b1421a409d8fb2 0x40422386270166))) (q (q (w 0x16d419a833703a2 0x19c413685cf0b72 0xaf417c83531506 0x1a0c34c87011366) (w 0x177428585e10d36 0x27441d87b31086 0x152a059c00f003a 0x2ca071c2090ace)) (q (w 0x3c00e809d01e2 0x3d42168932813b 0xbe42e785b90c26 0x142c4df837f057a) (w 0x1c0434c8843108e 0x111404b40b38bc2 0x149c37d81eb138a 0x2624392871b146e))))) (q (q (q (q (w 0x1a4c38487190d32 0x335c19c87330c0a 0x20b42de81dd0bc2 0x209c3eb879d1046) (w 0x3c00e809d122e 0x82411d854a801f 0x17dc05783e0803b 0x22bc11285751936)) (q (w 0x2764b48c730f2e 0x1f40c040af801e 0x3ec07b87cd0c46 0x6ec30f828b00fe) (w 0x1d2c238880280fb 0x14dc141869700ff 0x3e6268874a81ef 0x9b407b807d0f0a))) (q (q (w 0x20643b483070ad2 0x1f8c2c68335066e 0x77434987b31076 0x1da207bc5e70c9a) (w 0x3dc39283071032 0x3ee1cf8b6881ef 0x2be00780af01ed 0xe7c1a182cf0b9d)) (q (w 0x1f642f086990ce2 0x15a411c8d3b0f1a 0x267207bc81919f6 0x3fe26384bf10c6) (w 0x1c92082c06f0e69 0x2bc00780f719b2 0xc1c40c83fa815f 0x231407d40f7801e)))) (q (q (q (w 0x3c07b88190bc2 0x8fc06c40af815e 0xc141a485990b2e 0x183206cc5310602) (w 0xda408240f7912a 0x2bc00787df05f2 0x1d7c3a780d881f7 0x324a082c3070eca)) (q (w 0x4162a18105091a 0x29626a88950149 0x4160ee86f3020a 0x1414055c55d0155) (w 0x1d9429884d50bee 0xb6418381dd0de6 0x3c05781050e4a 0xc1c16c83fa820b))) (q (q (w 0x1d1c141807c8213 0x20cc3b288710cce 0x2ac2fd407d8f56 0x2efc23885bb09fe) (w 0x135403e85310c1a 0x77438486f30d26 0xcdc19a85e70c9a 0xd4c16c81090ad2)) (q (w 0x2bc00780fb020a 0x1fa03ec1dd0d26 0x1bcc06c8a1506d2 0x211c3d9883b03ba) (w 0x1a4c00783530a86 0x1fe057807d03ba 0x2ae69c85610aed 0x18d4225838f0d51)))))))) (q (q (q (q (q (q (q (w 0xbe42b48a15177e 0x1f8c0ee8709066a 0x142c4df87b31076 0x211c2f086991086) (w 0x210c28580ab06a6 0x1f4423853100fe 0x335c34986f31312 0xfda03ec0af03ba)) (q (w 0x15740428c3707aa 0x169439a83fd0fa6 0x14bc39888030b52 0xd04136847108ee) (w 0x1c942b489990a7a 0x1c240078cfb0eaa 0x28dc2de85e70d76 0x1e3403e81dd0d26))) (q (q (w 0x213a03fc00f1032 0xf742d2856f0a5e 0x9b40f5855d0476 0x1ccc45c871b0af2) (w 0x16f451b807f0672 0x178434987190d32 0x150c2c6807d03ba 0x2be40c8cfa80ff)) (q (w 0x1cc42b289c5186d 0x266429e83410886 0x262451b80af0e4a 0x335c30286930e12) (w 0x1e343ee8d3b03ba 0x23441fd40af8b7a 0x1c9438d83070956 0x3c03f80af0672)))) (q (q (q (w 0x336429e400f80fa 0x1f7c0ee85310e12 0x1f400780f10b7a 0x12ac4248736801f) (w 0x163444085f7018e 0x3c4b48c730aea 0x8d405685f080fb 0x15242bf80510636)) (q (w 0xb4c2f0869903de 0x34e41ee8b6e80ff 0xb4c03f823f1432 0x26243e787ed0f22) (w 0x178434c81ef19ae 0x174c43740ad801e 0x15c2057c7cf0b42 0x23ec063c137094e))) (q (q (w 0xecc05780d98956 0x1c3c66b89890a92 0xecc06340fb8fe2 0x1f3c11b8b4906ce) (w 0x170415b8a74820b 0x12ac4e281051432 0x7bc05680fb015e 0x1e4403e870f0fe2)) (q (w 0x1a642c687f70f9e 0x26242ee86310bc2 0x17da056c00f19ae 0xf5c4e180af9152) (w 0x157411f8a1907ba 0x1fb43c882d300fe 0x26242f386cd0fee 0x178434c81ef19ae))))) (q (q (q (q (w 0x15c425f80c680ff 0x32c15b832281f7 0xb22084c5f10c16 0x4dc2b880fb01ae) (w 0x7bc03f810901f7 0x1fac04e870f0fe2 0x1f3c3f68791015a 0x1c0434c858d0fee)) (q (w 0x3c66b89890bc2 0x1f404e87ea80ff 0x19c40dd407d801e 0x5c2e080cd0c46) (w 0x17c40c08a750b72 0x14418d8235062e 0x1fb43c885490afe 0x1a642f3864d0f9e))) (q (q (w 0x335c4c485e10e02 0x1bb204ec7f10e1e 0xe4c51d84730d46 0x2b65b785a11a72) (w 0x2742ae823f1412 0x26243fb858d0fda 0x2763f8870f19ae 0x11cc3ff88e116d1)) (q (w 0x2dbc2d08d390726 0x178446287ed0f22 0x26242a480510f9e 0xecc06c857f19ae) (w 0x1c3c66b89890a92 0x132c2b840d98fe2 0x4163e78b49020a 0x2b425585f70fed)))) (q (q (q (w 0x27406c855d020a 0x1774318858d0fda 0x1c3c03f8cd71312 0x3c3fb807d0fe2) (w 0x265469887e680ff 0x15fc18b8a750b76 0x1fda04ec7f10e1e 0x151c40f40af815e)) (q (w 0x1574057848f00f2 0x1b342c687cf013a 0x1c3c66b89890bce 0x1fac3fb807d0fe2) (w 0x1f3a03cc00f00fe 0x26242f0870101f6 0x298c2be409d99ae 0x9cc101807b0a6e))) (q (q (w 0x1e2c32c81810212 0x1fc3f58079013a 0x193403e870f0fe2 0x1f3c3f687910bce) (w 0x1a7203cc00f0fee 0x2f43f3407d895a 0x1bcc36987f30fd6 0x3c2a1807903ba)) (q (w 0x3c67187f680ff 0x9ca04ec3fd00fe 0x2742bb40d984d2 0x77437987f30a62) (w 0x17da04ec00f00f2 0xf0a07dc571097e 0x10bc02583d7076a 0x34a436589c30716)))))) (q (q (q (q (q (w 0x1e4405785f70956 0x179c36687f70fda 0x60400b855d09d2 0x2742ae80fb0be2) (w 0x1fdc3e7854300fe 0x1fe00785e70c9a 0x132c63580d7018d 0x1c043e781370ae2)) (q (w 0x27666b89890bc2 0x1fb43c880770fcd 0x1fc405581dd0da6 0x7743798cd71312) (w 0x3ba03bc5310e1e 0x1f9c3078afd135e 0x2ac36980770fda 0x7743798cd71312))) (q (q (w 0x2742f887f30a62 0x1de3fb870f0fe2 0x14fc2bf826d0135 0x7341cf409b8b32) (w 0x2742f881751a26 0x2ba055c70f0fe2 0x26c2ae80ab091e 0x60403d80770fd6)) (q (w 0x1fc429481d1013a 0x1a644c4807f0e1e 0x335c29886f30c9a 0x1fcc0ee85e70bc2) (w 0x3c3e787f700f2 0x12ac18c849c80ef 0x4dc2de8c370af2 0x1f9c01e80b480f3)))) (q (q (q (w 0x1f3c3f68791027a 0x3c0ee86d300ee 0x11e45cf889080ff 0xcf4398853d09ee) (w 0x15e445184b7096a 0x1f3c3f68791186e 0x77438c87090b7a 0x22c16086248137)) (q (w 0x80c3f385ed016a 0x5c04d855d0aaa 0x25a403f85f10302 0x1dc3e787ed0f22) (w 0x179c32681dd0da6 0xff462e407f801e 0xecc3f3808507ee 0x2f44253855d0e6e))) (q (q (w 0x4dc2b884c100f2 0x1aec0ee87190f9e 0x1e62f087010bce 0x2162f88819073d) (w 0x1dc03f87eb00f2 0x2e7c3544079801e 0x15ac23984790ada 0x1bcc3f687910136)) (q (w 0x7743848bbf0a62 0x1dc2de87f310fa 0xaf449a407f801e 0x15c426084a5085a) (w 0x178438087cf026e 0x49c689409d8fd6 0x1fac0ba812f0266 0x232a055c5f101ea))))) (q (q (q (q (w 0xcc20d8ac301da 0x4cc2808be10076 0x9cc39b8b97025e 0x5d43f38aa5139a) (w 0x2ac260818100f6 0x17c407a811b0eae 0xbbc03f87eb013a 0x1fcc43e8bbf08e2)) (q (w 0x1dc2de896900f2 0x179c32681dd0e12 0x1dc2de886f001e 0x3e01f800f0f9e) (w 0xce20383f515f9 0x172a01dc1d7113d 0x2f8a03bc6270e0a 0x12cc04c4079839a))) (q (q (w 0xef4587847b0932 0x60400b86cd0116 0x1fe2f885e70c9a 0x2663de867505d1) (w 0x238430e803b0c3d 0x4fc09d80990206 0x185451e89208077 0x1a4c51b808911be)) (q (w 0x3945b7409983ba 0x1ad204ec1dd0c1e 0x3a055c36d07b2 0x241c40e400f8006) (w 0x1eac4198402815f 0x31e4348cdd101e 0x1f8a06bc28506ad 0x1f4a072c7d51142)))) (q (q (q (w 0xbd406b40ed9a3a 0x24604880c081af 0xe0c23d83650c29 0x2dbc1de864d0f5e) (w 0x1f742f38b7507da 0x1f643c687d301da 0x3be25584a28183 0x210a07dc86d094d)) (q (w 0x16d2031c82f00c6 0x194c3d9410591f2 0x4260d681b10f4e 0x43e28188ff0d65) (w 0x44e2f881371061 0x1d3a08bc0a104e5 0xe6208dc7ab022a 0x20842de82fd10d6))) (q (q (w 0x197a08eccf50eb6 0x34413411f8b76 0x2dc0ed8bc4801b 0x1784462820d057a) (w 0x34093c5dd0cde 0x4ae4dd82ea8253 0x4a61398129007d 0x279a077c42d01dd)) (q (w 0x111c21a412d8a62 0x142c097c5b90b6a 0x4ce40086c50263 0x5042f087010206) (w 0x4d608482bd0272 0x2e0c2b182090afd 0x64311850b0b6a 0x4d42cd8b6905da))))))) (q (q (q (q (q (q (w 0x178438088c50212 0x30ec15e8139027a 0xfc2f08701057a 0x6c4864019801a) (w 0x6e08181df0b36 0x84400086c10261 0xfc15e8231035a 0x62f08701091e)) (q (w 0x145c16b86710c3d 0x8d410885b511c2 0x19ac15e82310a16 0x17c42f087010d32) (w 0x4c60068109007e 0x207445080c7007d 0x40c0008131108e 0x3400c85f10202))) (q (q (w 0x161a000c1290142 0x33c25383e311ce 0x2efa00cc1370996 0x17d431485bb05de) (w 0x1cf420a87230956 0x50400c8cdd171a 0x77438486f30da6 0xb5c34683448033)) (q (w 0x6b410885b511c2 0xaf4118850b046a 0x17c42f087010cd6 0x42ef8019007e) (w 0x4a4050800d068e 0x10b408f40018006 0x662658c6b0bea 0x2dd425e85e50e19)))) (q (q (q (w 0x2e3437f85cd0956 0xaf4101831f10a2 0x1642c585dd0c62 0x472063c00112d2) (w 0x402c858b10a2 0x31e0a080c712d2 0x6e2f086990035 0x2dba063c0c7007d)) (q (w 0x1ffc055c40d0156 0xb8c5df860d0896 0xe14097890d0a22 0x238440086b10d8a) (w 0x40c29880bd109e 0x177c09c813d0282 0x77438486f30da6 0xaf42f087010d32))) (q (q (w 0xa642e688ba823b 0x1ec17781d104d2 0x4742cd8b6905da 0xaf42f088c50a86) (w 0x2fa41d980c8823b 0x33c4078b8d094e 0x48c1c5811d0996 0x179c35d85430986)) (q (w 0x25a406383c7026e 0xc2c67a40c98002 0xbbc69a8b691832 0x105439188bb0956) (w 0x32466e8b8d0e7a 0x774369814100b2 0x406385e1118a 0x75c54140c7807e))))) (q (q (q (q (w 0xd64471861f05de 0xc7c14c8091067a 0x80c0db880711d2 0x20b407d858b0766) (w 0x20a43ce8823026e 0x25a415e8019057a 0x1aec326813700b2 0x18c42f088c50bce)) (q (w 0x31c02d803f0bba 0x8d405c40198002 0x8c408081ad0092 0x19340c080170cd6) (w 0x150c2f385f100b7 0xfc00c8001049a 0x665e1861e8003 0x5f417786af0c9d))) (q (q (w 0x9cc0ed82ed1506 0x2e615e85e1118a 0x2a0c1698bc30231 0x40c044820504a6) (w 0x60433582310202 0x9cc15e80b90be2 0x1c0446285e70c9a 0x601f80010bc2)) (q (w 0x19b2038c47900e1 0x205cc1db018a 0x46c09940018006 0xaf42c6810301fa) (w 0xbb2062c1390282 0x1c0406280411916 0xaf414d85e1118a 0x17b2020c001001a)))) (q (q (q (w 0x60403d82670406 0xaf402083250c9a 0x10601f80010536 0x15fa062c11519e9) (w 0x49c01f40c78dc6 0x106006804104e6 0x2cec37b83b1094d 0x7441348265014e)) (q (w 0x255448082ef1506 0x31414d8a0f172e 0x10402c800102ea 0x7743698141026e) (w 0x1664b485e1118a 0x23142cd8b3d05d9 0xbbc50d40a78bc2 0x29c5c68058818b))) (q (q (w 0xfc000829b057a 0xb6c02d832480b3 0xa6c12680410a86 0xfc02c80418002) (w 0x110c22285a080b3 0x6ec16a865f086a 0x193c541820503d6 0x4bc28881db0cda)) (q (w 0x1cc40086230d8a 0x50415e810302fa 0x1c044628139027a 0x16e2ee866f0bc2) (w 0x231402d854d04e5 0x16e15e82730bc2 0xd6c15587410031 0x94c54182ef05a6)))))) (q (q (q (q (q (w 0x814494818111c2 0x193446281ad0416 0x179c2f082310cd6 0x16c0008273057a) (w 0x16402d85f100b2 0x49c1394019807e 0x29a02cc00d0142 0xa6c08a875d01fa)) (q (w 0x187c2ae807480b7 0x81454181eb0aaa 0x231432782030636 0x2e1c47086450e32) (w 0x76c41681dd0bc2 0x16c1398c730626 0x1e744118175027a 0x6402c82bd12d2))) (q (q (w 0x10602080598002 0x24a454180c50e7d 0x179c2f0864d118a 0x164020827303b6) (w 0xc01f80190002 0x1f5c06081428003 0x34ec01b81010206 0x229a00cc78d0fba)) (q (w 0x16e437a8549057e 0x1294253842d0766 0x30457e87d50956 0x77436987d70fa6) (w 0x178c4c485e10e02 0x166c0118d3b0fbe 0xdc00c80010fba 0x93400087dd1a76)))) (q (q (q (w 0x1f7200cc03f026e 0x188c620404190ae 0x80c02282cd0afe 0x9a4135894b0f26) (w 0x1f6402081d103ae 0x178434c87dd0f1a 0x17c408081030fbe 0x193400c818100f6)) (q (w 0x6601f80010bce 0x40c08085390709 0xafc15a86bc808b 0x23142cd82ed011e) (w 0x1a6402040598bc2 0x9cc01f81db0bc2 0xc00087df0032 0xe342768a5a8033))) (q (q (w 0x5d43e98c130f3e 0x1f743eb878d0fb2 0x401f85e70d76 0x9ec01b81428083) (w 0x1f743c680410fa6 0x404081803f1a76 0x45413940418002 0x6407e87550082)) (q (w 0x5d460940418002 0x80c0638b3680b7 0xa6c134826703a2 0x166c03d805b04e6) (w 0x1a643ee803f0082 0xc00c80010bc2 0x8cc3118a448033 0x5f4336864f009a))))) (q (q (q (q (w 0xf12020c1010206 0xcc224804f0c4a 0x21ec57e8aa10c82 0x1e343ec817d0fa6) (w 0x1f7c00c85430fae 0x1aec32681dd0da6 0x408081030bce 0x189405a80e68067)) (q (w 0x6043e9808b009b 0x1f5c3c687d90066 0x77436980190a86 0x40408185e70c9a) (w 0x1bcc05540338002 0xafc026404f83ba 0x9cc39a8299014e 0x1f4c609850d0122))) (q (q (w 0xcc2f8859b008e 0x1f5c3c687d902ea 0x1b4c01f80190a86 0x42f3864d03ba) (w 0x1d5408a80338006 0x9ea023c00101fa 0x1f4c02382730082 0x642a180010f1a)) (q (w 0x9a40e8812a8033 0x178446280330536 0xce00c859b00f6 0x166c0198c1304e5) (w 0xc00081750032 0xe7c0b380f28003 0x9ca00cc00102ea 0x43c39a40339202)))) (q (q (q (w 0x64089404788e2 0x200cc0030002 0x3cc1cf404d80de 0x33fa000c00102ea) (w 0x40bf84a100ca 0x193400c8175009a 0x1d32000c0030bce 0x6647e8399017e)) (q (w 0x4dc0c5871506b9 0x9844b3404d816e 0x214c28581db00b7 0x178c4c485e10d32) (w 0x196106876b0efa 0xe203ac4d704e5 0x21c61340398b7a 0x2ecc639408796ea))) (q (q (w 0x1df42ef809c8117 0x7743848018814f 0x1a0c3b880750002 0x280405380010bba) (w 0x43bd87770f06 0x3b404e40198a86 0x177c3ec87d30fbe 0x2dbc4ff85cc80eb)) (q (w 0x42c60e40ab8dfe 0x1aaa05fc9110c36 0x11f42548ab1017a 0x1bcc2f388bf017e) (w 0x29e205fc24d03ba 0x2dd42e6809f124e 0x2e5c24786fd017e 0x23cc2ef89690a86))))))))) (q (q (q (q (q (q (q (q (w 0x177434180750552 0x24e203ac0190a86 0x173c07a818b1562 0x76c139835d05de) (w 0xaf42ee86830552 0x1d600c80750fae 0x2e5c37e8ae71871 0x1bf45be8c38817f)) (q (w 0x31626b878e8183 0x30600c80750181 0xe8445a84ab0dfd 0x30600c80c102ba) (w 0xaa40ed80bf04e5 0x177434180bf92d2 0x6403a80c10fae 0x242c52a8d208033))) (q (q (w 0x1c2447e83990e9a 0x43bd807583ba 0x6d2045c9690116 0xa6c1b08ad116fa) (w 0x2df406240c1972e 0x1a0c37e80c104e6 0x138a060c9690bba 0x22c4b480c102ba)) (q (w 0x29c3b340198032 0x1dec3bb87831402 0x6d2045c5430002 0x2b9c52780a79276) (w 0x25b2060c9690106 0x21ea062c8350392 0x151456440c7984e 0x25a406080c9818a)))) (q (q (q (w 0x22843cd408b8116 0x125449d84091192 0x31456440c19a2a 0x22e00c808a818b) (w 0x2332067c0ed01c9 0x1d2072c08315ce 0x2ecc06440e78002 0x25a439c80e712d2)) (q (w 0x24ec07282728193 0x177434182a903b6 0x4064877b0fae 0x56200cc0190116) (w 0x2dba045c18b1562 0x19fa064ca011626 0x189a072c10d0016 0x26ac35485c10ac6))) (q (q (w 0x19c44e285b50892 0x183c57e853100e2 0x1ddc3c182bd1226 0x22fc3be876b0ee2) (w 0x1a640ee86f30bce 0x178c4c485e10e02 0x76c045827281cf 0x1f7c0638857021a)) (q (w 0x19e42388cc68117 0x10b436a860f1a5e 0xdec35581c11222 0x35405584ab15ce) (w 0x1a0c045804d04e6 0x39c2f086990bba 0x36c0008019001a 0x400c800d01ce))))) (q (q (q (q (w 0x31c68c8a5a81b7 0x31e3ea87d301da 0x12bc25680710041 0x2014407850b0a62) (w 0x862f086991012 0x9b41fc85250b2d 0x7444a58aff00f6 0x1bcc2f386bb080e)) (q (w 0x24ec35540fb83ba 0x40738ae701f6 0x272c07a81a081f7 0x239c055802101f6) (w 0x31c02682a904e6 0x177434185e70d76 0x36c000800d01ce 0x1c8454640c78032))) (q (q (w 0x2b9c09688c881b7 0x3ec026827281f7 0x77437985dd0d06 0x178438082bd01b6) (w 0x1ec05c80b681f7 0x3540c680f504e6 0x30ec07d815d1396 0x1a0c37e808b057a)) (q (w 0x178438086990bba 0x22e000800d01ce 0x2bf4060800501f5 0x39461d80db1396) (w 0x31c04580cf057a 0x22fc006800101ce 0x642f087010bce 0x2e2c02d853e8117)))) (q (q (q (w 0x245c13981db041a 0x1f5c3ce88290142 0x178434c800d1046 0x6404585e31312) (w 0x177c032803480b7 0x43b8877b00ea 0x2b9c0ac4065801a 0x1ffa03ac6fd1ac6)) (q (w 0x11242e889c5045e 0x17843808b7516de 0x1e22045c5e31312 0xfbc39a85490556) (w 0x14bc04583fd0812 0x1d4139885912ce 0x26242f08699091e 0x26bc69d87d90bc6))) (q (q (w 0xd82045c5e7117e 0x8b2050c29b15a2 0x34c2d54087810e 0x14bc04383fd07e2) (w 0x284139885912ce 0x31dc2a482030aba 0x3404587d5077a 0x178c4c485e10d32)) (q (w 0x34ec3e98065045a 0x21c0268034810f 0x1774341800d00ca 0x6601f805b0032) (w 0x1363a68b1b0d01 0x16e42168b670de9 0x1b8a02dc5e10e02 0x34f4605857f04da)))))) (q (q (q (q (q (w 0x16bc29e4065841a 0x21e15e85bd1506 0x3d41b5408b807e 0x1a0c48982bd16d2) (w 0x178438086990bba 0x2de52a89748143 0x2dc1ae84d50c85 0x14c442c40b78032)) (q (w 0x1a6426c80b98fbe 0x1bc07940c18bc2 0x1c2402e82fd0e9a 0x17601f800103ba) (w 0x16f433b804710cd 0x1f8c3e982730a62 0x1a0c05f87df00ea 0x1740ee87090bba))) (q (q (w 0x11e00c80b7007e 0x141c22e839d0855 0x121c45a85031206 0x1bc2308075821a) (w 0x76c49840bf80ba 0x272c07a810d09e2 0x13a405f8273018a 0x642ee868300ba)) (q (w 0x2992023c0b7008e 0x1763b8891311fa 0x163c20584e10e5d 0x1e0c3c087770a62) (w 0x31614c8272817f 0x22344938abf198d 0x1d424388b50a3a 0x122a03ac001017e)))) (q (q (q (w 0x1d400080bf0182 0x2dc00c8047007e 0x209420f87da8003 0x64023c44f0e26) (w 0x88c13940018002 0x1d605182728033 0x8aa051c29b04e5 0x88413940b7849a)) (q (w 0x27e04f82728183 0x9ca063c25f04e5 0x93437840cf84ba 0x35653b827281a7) (w 0x9ca072c71d04e5 0x2af413940e79566 0x3ee576827281e7 0x9ca086c79304e5))) (q (q (w 0x2d1c139411395ee 0x4660f08272822b 0x31ca08dcbb904e5 0x1ff4139411d849a) (w 0x48e6268272823f 0x9ca093c29704e5 0x2f1c1394129945e 0x4b65d282728257)) (q (w 0x147a097c47504e5 0x323c1394131849a 0x1b603682728267 0x9ca041c08304e5) (w 0x94139413595fe 0x4e60e38272804b 0x9ca09dc14504e5 0x2ac139413d927e))))) (q (q (q (q (w 0x600180008157 0x1a8c13f82d70375 0x35c29e8353009e 0xc239847906ae) (w 0x77430686930e12 0x43b9877d0ed6 0x25642ef87830a62 0x150c000800f0ef6)) (q (w 0x276001809c809f 0x1424440802d1131 0x25a408e81dd0d26 0x13c000800f0ee6) (w 0x1c942778998809f 0x1dc43c383390e36 0x1dec4ac804f0ee6 0x13e01f8001001e))) (q (q (w 0x15a40e8826d01b1 0x4fe2ee86831506 0x1fcc68d809d0fcd 0x50600087ed0fd6) (w 0x1f7c076809d0fa5 0x29a04ec7d90fae 0x9b409f897100ea 0xbe438189b30106)) (q (w 0x1774341889f03a2 0x50404e8003057a 0x1d62ef804f0a86 0x4dc44080c70321) (w 0x43e7845f0462 0x4743cb82030106 0xc030409d92d2 0x1d60278075013a)))) (q (q (q (w 0x309c5fb82d10e69 0x77430680030162 0x33643e787df0fae 0x1d401f40a78002) (w 0x9fc19a807680eb 0x26cc3928709050a 0x21a03bc2f903ba 0x22442bb803f1742)) (q (w 0x1be438486830e02 0x17742f0807116de 0x1fdc2988b7b03ba 0x1fb43f587f31a36) (w 0x1d400087cf0f22 0x211c05d882c8163 0x77419c86d30de6 0x2c417c80a70e4a))) (q (q (w 0xc03a804f0a86 0x41c08581b48163 0x1fa45f18c0d0aaa 0x26c01c80870aba) (w 0x2c42c6854312d2 0x77438487eb0fda 0x178438085dd0d06 0x43e780750fee)) (q (w 0xe601f804f0106 0x14ac33685371739 0xacc3128383002e 0x1a0c17382eb0196) (w 0x76c2f086990bba 0xaec312409b8eda 0xcf4336831f0126 0x1db404d8b9f040a))))))) (q (q (q (q (q (q (w 0x1b4c31880b50072 0x1fdc3f381dd0bba 0x1f3c3c887ed0fd6 0x1cd201cc0750002) (w 0xce4392409b8016 0x14ec141809a8163 0x26cc0ee86d3016a 0x1e343ec87e30fa6)) (q (w 0x4fc49d88bc8177 0x2ec01f80cb85f2 0x3c402780750072 0x13c03a80390176) (w 0xce4005874a81db 0x2ec07686a70e4a 0xe417c8075009e 0x1f5c058882c809f))) (q (q (w 0x1d401c82f9009e 0x3dc3c140398006 0x13e4ac877300c2 0xe402780b10f0d) (w 0x3c4ac87730ee2 0xfda027c0030002 0x1ec37786230772 0xa040c78b9f0376)) (q (w 0x30c08385770102 0x1cdc465840b0c12 0xbcc0e680e70fce 0x14c407b8be305f6) (w 0x150c3c887ed0fe6 0x77437980830bbe 0x292030c5e70d76 0x4030807585f2)))) (q (q (q (w 0xfa030c04f0072 0x1a4c0308509013a 0x1832030c04f03ba 0x1d43f980d300f2) (w 0x324c671847107fa 0x1d600081dd0de6 0xe403a89690239 0x41c465406180c2)) (q (w 0x22a03ac0e70276 0x177434181dd0e12 0x1fdc3e785e10e02 0x1d45f140798002) (w 0x13c041800100f2 0x4b408988ce8103 0x4fa041c735022a 0x14c43a58077013e))) (q (q (w 0x20c45c87b31076 0xbe44d9826d0512 0x18400086dd0102 0x11c02781dd0d26) (w 0x2fdc31e404f8072 0x2f8a03bc04f0002 0xe400080791032 0x206268873480f3)) (q (w 0x9b404088b901f1 0x1e417c86a71366 0x1a4c02780770dba 0x18401c800103ba) (w 0x14442da40398006 0x14cc04b404f8a2e 0x346c45087e880c3 0x75c31340778fee))))) (q (q (q (q (w 0x211417f8a83066e 0x774349812105ee 0x1c0402785dd0d06 0x1dea03cc2bd0bc2) (w 0x352c03a406b80d6 0x183c23e875700eb 0x2063f587f30fce 0x20e45a80e7119d)) (q (w 0x352c07388f71191 0x1de03b87ea8117 0x1e0c23885310141 0x3c3b8895900d6) (w 0x1ae00180390002 0x2f4406409d814e 0x1bcc3698827107e 0xaf4082409f83ba))) (q (q (w 0x142c26585e10e02 0xe404e85df013e 0x9fc19a802a8143 0x1c940d581df019a) (w 0x1a0c5418b690ad2 0x1c0415e804f0bba 0x77434980d70bc2 0x32ec49e85d3014b)) (q (w 0x16e40ee86d30042 0xaf42f087010b6a 0x8628585e31312 0x17044d7801d1809) (w 0x844d9880f0ce2 0x77436980ab138a 0x111c2f189890d32 0x1c0428585b50b72)))) (q (q (q (w 0x292010c2bd0bc2 0x20a440380a7927a 0x142c2dc802111da 0x26242f08701013e) (w 0x1732010c2bd0bc6 0x84040400b8016 0xe400085df0142 0x3ba010c09d00d6)) (q (w 0x2bf4040c5b90766 0x1f9c3f8870f1346 0x1b4c3f587f70fe6 0x26242f0870103ba) (w 0x21c05940a18bc6 0x1a0c0ee870905f2 0xe42f087010bba 0xaf4035814b0142))) (q (q (w 0x27401c80210002 0x29b404085ee810f 0x21c3df882d122e 0x1c04000814b0142) (w 0xe42f189890bc2 0x8404e82bd00d6 0x1e404587688103 0x4b203cc8131042)) (q (w 0x1edc2a8866b026e 0x42403c86870672 0x18c03581dd0de6 0x84000808100ee) (w 0x228203cc09d0072 0x1e4423881d0016 0x20ac010808100d6 0x84040807700c6)))))) (q (q (q (q (q (w 0x178c4c48001013a 0x139c005c0030072 0x1ae19f8b588043 0x18cc178827f12a5) (w 0x268c028806b0a32 0x35c01087e3055a 0x34ec3ee87cf0fbe 0x77434980010fb2)) (q (w 0x14601c85e31312 0x16d4000800f11f9 0x14cc4fd406b8a16 0xedc01e86a911d6) (w 0x21bc4d1893d0b86 0x1f9c3b987f10e1e 0x26243c887f70fe6 0x1c0415e804f0bc6))) (q (q (w 0x1ac031403d8bc2 0x17843808001007a 0x8402882bd0072 0x27ec1438060807b) (w 0x170c2058b8f076e 0x1cdc07189a30b8a 0x1f9c3f8870f10de 0x26243c887f70fe6)) (q (w 0xbe405340618bc6 0x16e42f1898901b6 0xaf42f087010a16 0x4b4030806380c6) (w 0xaf4027803d0296 0x8400085e10e02 0x8436e80510072 0x860ee86930002)))) (q (q (q (w 0x2c3c01ec4ab0bf5 0x10cc2dd8213006e 0x1b342dc85b5088e 0x15742f087010bce) (w 0xef42a485610ac6 0x23aa028c5e31312 0x2c3c24c83f7088a 0x254c31380370092)) (q (w 0x15242b18051056a 0x1aec3e98c77077a 0x178c4c485e70d9a 0x1f7469d87d90f1a) (w 0x1f7c06b80210faa 0x1f3c01c81dd0d26 0x104c3e940378002 0x1f7c3ea80370fc6))) (q (q (w 0xe42f189890fba 0xe0404b40378042 0x111c4df86710b82 0x34c42dc85630ac2) (w 0x1f9c3f8870f10de 0x13c34c87910fe6 0x1462f08701057a 0x41dd88710e55)) (q (w 0x18601c81dd0d26 0x77c1c7893d0709 0x215c4df860d014a 0x1a6430f865b05f2) (w 0x35c02785e31312 0x142c2dc81dd0d26 0xcd415e85e10e02 0x31dc3ca406b866e))))) (q (q (q (q (w 0x3a203bc1ad0f32 0x178c4c4807700d6 0x8401b805100c2 0x2e00080390016) (w 0x24f45b481df0279 0x19c417c8353113e 0x26cc40787d1003a 0x4028800b107e)) (q (w 0x177434181dd0d26 0x178c4c485e10d32 0xdc15e80210072 0x1fa420987f08017) (w 0x763fb87f30fce 0x178c4c4802100c6 0xdc01c800b0002 0x1a4c000800b0dba))) (q (q (w 0x2e2005c00303ba 0x2c01c85e10d32 0x34f42c8853e8043 0x1fcc3f8870f10ee) (w 0xdc5fb883e806f 0x178c4c4800b0042 0x177433785e10d32 0x2a0a028c0010072)) (q (w 0x18bc0ed8d3d0692 0xdc0288061857a 0x1a0c33780010042 0x26242f086990bba) (w 0xc00580390bc6 0x2f8c56a400b807e 0xe40168129026a 0x3c3b9800b0f9e)))) (q (q (q (w 0x1fd43f340218002 0x1cdc03a875708fa 0x16042ee86830042 0x4005800f0ee6) (w 0x21fc01f80010fd6 0x19bc03240218016 0x2c2f086990bba 0xe43f880210f9e)) (q (w 0x309a010c03f0002 0xa0c1a140378106 0xad407a81150e6a 0x4d40e882e705d6) (w 0x1c94341826d0472 0x177c2ee80031366 0x1e3400580210b02 0x1dc466c80390fb2))) (q (q (w 0x4d2028c001001e 0x227c4d981d104da 0x1a0c01085810072 0x2c02882bd0bba) (w 0x27ba028c03f0006 0x1e343ec834303b6 0xbe439285df1182 0x9c413785dd0d06)) (q (w 0xfc01080511366 0xdc3eb40218006 0xde01080010152 0x32a028c41914e9) (w 0xaf402880e90672 0x4007805d006e 0xe401085e10e02 0x1f3c5ec809a806f)))))))) (q (q (q (q (w 0x18402840638002 0x17401b8063057a 0x1a4c000800f120a 0x1774341866f03ba) (w 0xe401085e10e02 0x11c00540018006 0x1562000c03f0002 0x2005c425005a)) (q (w 0x27343a3400f862a 0x942e688bb101e 0xcb41ad8137018a 0x45c021812319aa) (w 0x86000800f0006 0x2984012ca6715d1 0x40108ce70656 0x31ac03381ce806f))) (q (q (w 0x5545ad849b0996 0x142c02d40398002 0xc3c42040478562 0x774384884312fe) (w 0x1763df857e80b7 0x2030ca410001 0xab43c34063865e 0x17602e882680cb)) (q (w 0x2033c2c50001 0x64000406b843e 0x1d60b080008033 0x203bc1550001) (w 0x5240004079864e 0x20e19580008103 0x2043c3310001 0x3c10b408b865a)))) (q (q (q (w 0x10e0218000812f 0x204dc0c10001 0x2984000409d9286 0x29606a80008143) (w 0x2053c00f106d 0x3ec00040a981e6 0x2c656580008157 0xd0a059c00f1725)) (q (w 0x15400040b9801e 0x2ee4c6800080ab 0x205ec90f0001 0x3384000405780ae) (w 0x30e59980008183 0x2065ca9b0001 0x4ac00040cd99ce 0x356097800081a7))) (q (q (w 0x84a071c1310001 0x4cc00040e7801e 0x1b6036800081d3 0x2076c1e90001) (w 0x1a400040ef8e86 0x63a4800080d3 0x102078c00f1235 0x3c01d4041801e)) (q (w 0x23b439287ea801f 0x1dc045403b822e 0xe42de80ea81e7 0x178432f87010b72) (w 0x26c00c8937085a 0xfc07980790562 0x3980c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139543212648317067),(1,33),(3,98967590600839),(5,132506251829294),(6,128657894416490),(7,3456770691148758342413399636505758832533954587),(9,70726403676027652705550368),(10,10201186361),(12,15771983918),(13,62124554706951),(14,896344759624742158218015170624),(16,5801395616848439405684690257166382),(17,63229099368455),(18,9335133493862476382354),(19,534853572365972554773314044048),(21,247603725516224686323537100806),(22,132503030603822),(25,132504104665134),(26,16174817326),(27,708178175884819263389244309550),(28,1794094),(29,8634085085593186189344),(30,139104597409885),(31,114),(32,3910921431502689624087),(33,11611234350),(34,23576710133406150403743754),(35,8080480133288196661290),(38,5829855743162773676062),(39,203417369485362),(40,9298212961023253020722),(41,9334489398843762212896),(42,11806681854848652394528),(43,15771844654),(44,19109822904837970723784270937030123542),(45,9298240005715929227370),(46,76171182126842484416577578),(49,1392794),(50,76168156324825016960368670),(51,12148170899),(52,1482899),(53,15772000427),(54,16174653486),(55,1843345),(56,62128917127200),(57,166029410197518),(58,14698111123),(59,1794203),(62,119989577382466984753070152),(63,2535583483127539207611893380538394),(64,1302683),(65,1458346),(66,1085491207402151962),(67,11946770586),(69,1458330),(72,1288072926284996615),(75,1342130966025822218),(76,20771215836046086921167016915661611014),(77,11476754478),(78,12416622746),(79,8855491120847014150176),(80,1392787),(81,132504104607790),(82,10335903790),(83,1697298636805591089158),(84,11812552750),(85,1058470171876868142),(86,492749472607353340171003205864823172988960),(87,4868357726706556795462998198312986),(88,12416622762),(89,91284894117780385517895718),(90,123323420671525002857275424),(91,1053936882281431087),(92,37480390031616413851254818),(93,1515690),(94,1474730),(95,9298240005718144172062),(96,15771844747),(97,131957302051020),(98,106114751537198),(99,97318255845422),(100,623994323614131752908215287838),(101,132506923581613),(102,1417386),(103,97318256042030),(105,1135039063265132590),(106,1417262),(107,1441214007527940128),(108,96768164479022),(109,13651725584880265445426),(113,1085496166010208303),(114,869293696008380462),(115,145657470380010445446106410095634743967754),(116,94018043166766),(118,139101174177937),(119,1302574),(120,7342497225312352008637223834566662),(127,1139543212581200091),(134,869293696008437806),(135,123709756735633),(139,1053965471059804206),(140,792726452680319022),(141,1085473625216540718),(143,810742502202130478),(146,139103322218696),(147,1085466478256726062),(156,1072106246840982281625681518614),(171,9298244509315087335596),(179,123709756219537),(192,1288047087694594062),(217,15101272268),(218,94018043199622),(221,14905419600110310195234),(230,139103321661585),(238,413),(250,12416508038),(254,10551893411576533925905),(298,11142342363015744405542),(317,355810211233259546),(342,563013182924087338),(357,12081062034),(366,2028369720335754596056372753874959),(391,128655746220089),(413,684626311553138704),(425,175926223011872),(426,1441187618913386528),(427,1441187618644951072),(434,10551947481160811274251),(446,132506252378321),(463,123705258926103),(467,132506990485680),(470,15100739608),(488,91280983642259673844105254),(493,11878801440),(496,121510666264714),(526,309516747223505266433723891746),(544,139104396083376),(555,134704805863570),(573,409868250168680467),(588,1558295504352788506),(604,37480390175752495332687944),(626,9297870661063897899023),(638,864777994169081898),(644,11807055750386760032288),(669,123617277192009960051195936),(670,206715971502136),(684,132506252345520),(702,63229100097574),(703,63229167231018),(708,1135037413930541228),(709,9298240006267967209642),(717,17594266599438),(718,2515303549404298113320173177192482),(728,7343088965789655503642497999257626),(729,11031603344631304355874),(748,7785349176),(750,432),(752,420),(755,428),(757,424),(760,17594266632214),(767,481935193277063182),(768,63229099819046),(770,63779392733266),(775,508960090113040416),(776,11806425149670160719904),(784,1053962719663906954),(785,1823976541990764550),(786,1841990940500246534),(790,486447589735653418),(798,12885426223),(804,26391433527334),(806,3514655),(807,3221610510),(814,131956496031856),(822,3154460686),(823,3547439),(824,24025776169),(833,3547447),(844,3449191),(845,3547457),(857,123709890977992),(862,264949393471234821048244518918),(870,3514715),(872,8855148785699662454826),(879,1085473625149415595),(882,12986944727088460570656),(883,3481963),(890,58830449360938),(896,3449203),(901,129207784136843),(903,1053947873639292992),(918,7785349145),(944,1085491220020134100),(954,139102986526891),(977,1360193202686386218),(989,1135039060378517592),(993,98967590625448),(997,113648324914420262663290910),(1000,1080992561147805795),(1020,7383693401798483610300884095459404),(1039,109415830320294435230318634),(1050,12953485483),(1054,8892344070006086434985),(1061,1053905541971689514),(1067,1612351896101412902),(1083,108207494796490164559937583),(1084,3481959),(1087,16980517089),(1088,139104396075184),(1092,3547423),(1093,166029477404714),(1095,11806425149669892284448),(1103,170428664791078),(1104,563003285842821152),(1111,1139543212648317130),(1112,9298244509314483323048),(1122,3449143),(1132,3481903),(1135,14942074387581001416719),(1136,1751918948825358346),(1138,3221610538),(1142,123158187999289),(1146,111230473617480518912974896),(1150,1134993975368638494),(1157,16174817453),(1161,1053929181941620766),(1164,132506990280872),(1172,10551749296938616569873),(1174,1693422187086487608),(1179,1053962723422060682),(1181,1302675),(1196,105563719933982),(1200,86871619608606),(1203,196819158614063),(1204,227),(1212,139102986330258),(1235,9298244509318241820880),(1239,1585320400450560032),(1241,4362469408),(1244,98967590600782),(1246,130307229155533),(1254,10551893412126692425745),(1260,1581105),(1271,1396179110765961254),(1285,1139542662825017516),(1302,13873032530498339897440),(1308,117269494144196338226946082),(1310,122105197422654854925770786),(1320,106114684625049),(1321,106114214731921),(1322,12953493657),(1331,16443138194),(1335,98416425255046),(1338,1053947873706115122),(1342,1008926170479853643),(1346,29922832695026112912244742),(1351,129207784546474),(1352,86871082655759),(1362,864777994169081871),(1376,810742502202261534),(1379,9298244509318241452204),(1396,1139544862251368620),(1406,12987016787981905813536),(1414,8634058098081557733406),(1428,8892199937224012447774),(1429,8892344068353730928655),(1447,14295818374),(1451,138554572185712),(1455,16980476084),(1458,8855148803289835233310),(1463,53332488618016),(1522,508942496047685664),(1525,139104395993293),(1536,1135039063197065294),(1541,1612351895698735151),(1563,68727195140188),(1565,13651725653608265285682),(1566,12953395353),(1582,1085497267669663952),(1594,104580717184511244448808986),(1595,13355960682152842616874),(1598,12885540921),(1642,1139542662825058476),(1645,12953477266),(1665,86871284777103),(1669,131954281152569),(1675,1080950779504091151),(1688,70730204092622452745166912),(1692,1630361895557537869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22c030c0671415 0x10c03080e880f3 0x2944b480ab0116 0x1401240618072) (w 0x2ac045804300c2 0x18c01c80a512d2 0x11cc69c841c80c3 0x211c45082b50a7a)) (q (w 0x342c61d87bb0fa2 0x1c243d5881d16ae 0x1c042f586e703ba 0x1a6c02d83530bc2) (w 0x31dc25c40eb8bba 0x15fc23983dd0abe 0x36c3078afd00e2 0x7743698c3b009e))) (q (q (w 0x178438085eb0dce 0x1c6158808a809f 0xc4b480d3009e 0x25a4069805d001a) (w 0x158c06b80b881e7 0x13c16781af0abe 0x177434d835301d6 0x14542f586e7003a)) (q (w 0xc075c05b0afe 0x34c101805d01e6 0x17601c896900c2 0x18a030c2b1010d) (w 0x2a1202ec03f00ba 0xd9423d80d705ae 0x45c3f5803b0036 0x21e2ee88890d36)))) (q (q (q (w 0xb942d888571039 0x15fc2f88c01009e 0x4dc010800d0192 0x1b342ee888900ba) (w 0x17ac37388790bce 0x8600c82030072 0x14f45b785bb0079 0x77438485910b26)) (q (w 0x31dc407403d8aba 0xbe401e404f903a 0x15fc40f804f1366 0x8407585df013e) (w 0x17ac37382030032 0x1c2c05540218072 0x31447a80ae807b 0x774379835f04da))) (q (q (w 0x222409b80370192 0x1744b4803d0bba 0x26cc3b940378072 0x2840128082809f) (w 0x8404fc0cd0107 0xe402e8969007a 0x8cc11a83548043 0x40c0248101014e)) (q (w 0x3ac00e85f10302 0xf401b80210192 0x17ac34d88890dce 0x4dc01c89690bba) (w 0x86001803f00ba 0x3c201bc9690079 0xd94516827f010e 0x222438486e706ae))))) (q (q (q (q (w 0x23b43f5847b0d36 0x17740ee85eb0036 0x20a4413811714fa 0xc01b8807102a) (w 0xe402e80210ef6 0xf405280aa8037 0xde600884a8043 0xe4010c9690041)) (q (w 0x28c0ab8032807b 0xb5c3d980b88067 0x79429e85170b7a 0x8e456388b10a5e) (w 0xbe44d9835304da 0x21e17c805480bb 0x1fa2050c53b0ee5 0x2ae00d8039006a))) (q (q (w 0x2a42ae82030afd 0x29a006c00d0882 0xd94048847b046e 0x1c3c1de8d3118ee) (w 0x222405587e70fe2 0xe42f586e70bba 0x4c02940a9807a 0x80c220855d0afe)) (q (w 0xbe42ee869b00aa 0xf400d800d0152 0x28c4d980a8801b 0x3600d800d04da) (w 0x8dc375807d0159 0xef437285490ff2 0x1ddc4898c77135e 0x343be87810ef2)))) (q (q (q (w 0x7742f586d30dce 0xf400d858d0072 0x1892006c03f0bbe 0x2d40488365057e) (w 0x1fb43f4879100a2 0x177444487f70fce 0x172009c1dd0da6 0x1c242ee869b00da)) (q (w 0x1b4019801303ba 0x2d433880a08027 0x1e1c3bb8913006a 0x6c009876b0efa) (w 0x17ac43c81dd0da6 0xfc01e8039001a 0xcfc007807e801b 0x18b42ae8441105a))) (q (q (w 0x9b411c80a718ee 0x1b9c4d9809106ca 0x23b423d88890d06 0x29f42ee85eb0fd6) (w 0x201c41381170076 0x1dec411879d102a 0xf400d8039001a 0x166a006c0ef0006)) (q (w 0x1884074400f873e 0x4e05280630032 0x6e25f8775094d 0xce08f80e50231) (w 0xe7c15881fd0675 0x193452a808b075a 0x1ec00740398bce 0xe40038033187a)))))) (q (q (q (q (q (w 0x1e00680bf021e 0x1c02d80470115 0x6c0218203006e 0x6449b8465001a) (w 0x1e00980a500c6 0xebc06380cf0061 0x1acc2c489a7074e 0x11ac003837d0ec2)) (q (w 0x6c021846d08ca 0x29400c89370872 0xfc006801300c6 0x3e40f87f0800f) (w 0x49c2378b4f1079 0x19c0708a6f0f86 0x1e45f581b30116 0x10c006805701d2))) (q (q (w 0x9404540138136 0xbc18781388037 0x15fc237878101ea 0x3c2ae8387087e) (w 0x46c2f98125099a 0x22c1658a6712f2 0x1400d8beb0366 0x17742f586e70026)) (q (w 0x80c006800700ae 0x1943c040138086 0xd6c0fa80d88037 0x2084156881a804b) (w 0x94034810c805f 0x1bc681402581d2 0x9600680e9004a 0x94018cc7700b5)))) (q (q (q (w 0x80c01b865d005e 0x15c2f586e70026 0x960748007001a 0x2b1c45881f701b1) (w 0xec0058d028077 0xd400783db001a 0x10c10180e9004a 0x15c2f586e70026)) (q (w 0x2741ad400b800e 0x2072019c033004b 0x10c019402f805e 0x43406280388067) (w 0x2fc10180370066 0x31c1af403380ae 0xdc01780310066 0x15c2f586e70406))) (q (q (w 0x1ddc63b8778805f 0x26cc00740318f02 0x22a007c5eb0dce 0x9b445881c50596) (w 0x140178035001e 0x80c02180130016 0x18c006800700ae 0x6c3c14005807e)) (q (w 0x121c39683ac800f 0x16ec06189bd08e2 0x2e25f8ae90bee 0x13943a382ad0e89) (w 0x27341cf8167001f 0x179c32681810be2 0x1e0058037000e 0xf6c3f389cd0e6d))))) (q (q (q (q (w 0x1ec01d802d0146 0x2e2f3864d0302 0x34415a83c10055 0x16d437a86710ace) (w 0x1ddc489857f0c0a 0x1df43c0878711fa 0x1c07f800b0ed6 0x3403a80e90022)) (q (w 0x140218203026e 0x178438085eb10f2 0x37c22b40078032 0x440e280268023) (w 0x335450581cd05c2 0x3a008c48715d2 0x4401b89cd00de 0x3d42f3864d0302))) (q (q (w 0xc409b85f1073e 0x2a007c5eb0dce 0x1c018800f10fe 0x6402185eb0dce) (w 0x1409b800d0406 0x2e03b8004800f 0x8400380d50105 0x295405e400f8016)) (q (w 0x21c00e4011873e 0x4dc00685f10022 0x7743498007000a 0x2c01085eb0dce) (w 0x3400780bf001e 0x32003c00b0042 0x17fa007c137010a 0x39c0248c5d07fa)))) (q (q (q (w 0x10bc219855d046e 0x12642a484ab07ba 0x2c340188c751226 0x1df43c087770ef2) (w 0x1b343738007001e 0x2c01085e70bd6 0xfc0028137001a 0x17c2002c0ef0006)) (q (w 0x179c3268181002e 0x2e41a8062800f 0x203a006c2791115 0x17ac46c800d0da2) (w 0x80c005800509fa 0x166c02081808017 0x2e0058062801b 0x3e11a85b30165))) (q (q (w 0xb2c4408009016d 0x18c045890b0dbe 0x2c2ba8b5e8013 0xad42e08a748023) (w 0x16408081030d7a 0x76c29b86010b3a 0x1e443f687f110ee 0x4e2f588790ee6)) (q (w 0x237a00bc1db0009 0x20bc51e889f057e 0x1e542ce40198f4e 0x64300857d0a26) (w 0x2364336888b012a 0x178446289ef0bd6 0x15f428986bc8033 0x34080810304e2))))))) (q (q (q (q (q (q (w 0x179c326859b0c9e 0x6b42f088c513de 0x7612789b28037 0x5c00cc0190036) (w 0x2d7a00bc0050bbe 0x18200dc57f0aba 0x76c00d82e70406 0x4c00b878112b2)) (q (w 0x177c00885e1118a 0x26002800b0012 0x1d6400a80fd05d5 0x25454889b914a6) (w 0x76c2f088c50cda 0x80c0314011800a 0x25a40658011002b 0x2cac2ac40118016))) (q (q (w 0x2a44529804d0ef6 0x2b0403182030cda 0x1400887871652 0x2c4b480cb0012) (w 0x1934039800c8017 0x362f588d90bce 0x18f4008c071113d 0x142f088c503b6)) (q (w 0x28e447082ea802f 0x20243ca89ef1366 0x17844628aa518fa 0x5a00dc089012a) (w 0xbcc173400b8016 0x144c0dd4017856a 0x142c60586230ce2 0x404081820f040e)))) (q (q (q (w 0x166c039866d001a 0x5c2f5887911b2 0x862f088c503b6 0x192411d879505b9) (w 0xafc33886bd0afe 0x203406d88090a16 0x5c010808f012a 0x1c0446285eb10f2)) (q (w 0x8600281db0bc2 0x8c2b3804b0055 0x8e336857f0dea 0x8c35e83830eed) (w 0x259c2da8017057e 0x1e1c48981db0ce2 0x1dac3be88fd0f02 0x23142f588790042))) (q (q (w 0x1400bc5e10e02 0xc004800b0043 0x17ac46c87a28013 0x2404e835c8017) (w 0xbd400782548047 0x3e13c8be5111e 0x32013c3910089 0x76c01185430036)) (q (w 0x443b9401b800a 0x23140ed80230036 0x84008c0050bc2 0x5600a88e48037) (w 0x167415f801f0d79 0x2564300889f05d6 0x643b5877d0f02 0x9b4012801304e2))))) (q (q (q (q (w 0x76c00d85df002a 0x17844628009059a 0x2600180050022 0x239410180b106b9) (w 0x3f43ac4011800a 0x2cac27f401384f6 0x17643bd84ab08e2 0x1e1c47e804d186e)) (q (w 0xbac101866d0026 0xbbc05d83090aba 0x44136835b1232 0x140ed85e1118a) (w 0x460e28009026e 0x1b7c3e18a510025 0x25a400880cb017a 0x2409b80050be2))) (q (q (w 0x4c594835e8027 0x24b43b440118022 0x4e17783090eca 0x7242c582030015) (w 0x1c244b480fd0026 0x4dc00885f103ba 0x1d32005c0050012 0x1e0c3e582fd14aa)) (q (w 0x440ee87090016 0xc2c49687648017 0xd6c185876905de 0x1ac3e188e504da) (w 0x77438480bd0406 0x442f8800b01fa 0x4e0028009026e 0x2d9452989610f95)))) (q (q (q (w 0x80c03588e50f86 0x2f40ee87090f06 0x14008800b0026 0x20243ca80988017) (w 0x1c0808813154a 0x1413d800d0be2 0x2c2a18009026e 0x156c03b83ce800f)) (q (w 0x1c2c3368203151e 0x3600289690012 0x28f417382bf0c45 0x234049804f12b2) (w 0x23144f78777001a 0x1df43b981db0bc2 0x2c00280070ed6 0x17dc24f83e0800f))) (q (q (w 0x25a42ba8001115e 0x2e05d835c8003 0x2c10189d911c9 0x8d404b400b800a) (w 0x3b455283d10c22 0x1d643ca88df0cca 0x2240ed8d170e76 0x3f408089290302)) (q (w 0x17c4326869311b2 0x42f381dd0bd6 0x2409b800504f6 0x1e0a000c0070a86) (w 0x23144f7800f0a12 0x17ac2f0869311b2 0x1df43b5854303ba 0x40ed800b0ee6)))))) (q (q (q (w 0x1802000c007000a 0x20343ca8c0b004e 0x400b400783b6 0x37466d400b800a) (w 0x1674300400d81c6 0x6040448006801f 0x222409b85f104f6 0x142f086990bba)) (q (w 0x76c00e800e800f 0xafc00f86228023 0x28f417c889f05d6 0x19bc4f7801104b2) (w 0x3c10785dd0d06 0x27a008c1db0c02 0x80c0088773001a 0x1df43c081db001e))) (q (q (w 0x2c2ef80070ed6 0xc00080050012 0xe0da80628003 0x18c16581c9016d) (w 0x30400140078116 0x1c02f80628007 0xa449d8002800f 0xe000818b031a)) (q (w 0x6340028111000d 0x20400180010316 0x3f0002 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h78 h80 h94 h95 h97 h103 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4095,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2014,(R u63 (R u60 Z3265 60) 63)⟩,⟨Z307,Z1198,(R u107 Z2250 107),Z3578⟩,⟨(R u27 Z524 27),(R u60 Z1407 60),(R (R Z2483 u80 80) u111 111),Z3837⟩,⟨(R Z748 u31 31),(R u51 Z1752 51),Z2794,Z3976⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z2055,Z3324⟩,⟨Z340,Z1223,(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),(R u51 Z2597 51),Z3881⟩,⟨Z795,(R u98 Z1828 98),Z2901,Z4002⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4159 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2117,Z3437⟩,⟨(R Z405 u80 80),Z1254,(R u78 Z2359 78),Z3703⟩,⟨Z634,Z1515,(R (R Z2697 u115 115) u124 124),Z3910⟩,⟨(R u82 Z903 82),Z1868,(R u60 Z2969 60),Z4025⟩⟩,⟨⟨(R u65 Z233 65),Z1167,(R u98 Z2160 98),Z3521⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),(R u63 Z2392 63),Z3789⟩,⟨Z663,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2756,Z3933⟩,⟨Z949,(R u98 Z1936 98),Z3194,(R Z4062 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4106 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,Z2020,(R u63 (R u60 Z3269 60) 63)⟩,⟨Z314,Z1202,(R u107 Z2258 107),Z3595⟩,⟨(R u107 Z542 107),Z1432,Z2488,Z3858⟩,⟨(R (R Z771 u80 80) u95 95),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2804,Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R Z2059 u103 103),Z3331⟩,⟨(R Z349 u103 103),Z1227,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z607,(R (R Z1494 u94 94) u95 95),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3885⟩,⟨Z830,(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4166 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3463⟩,⟨(R u1 Z417 1),(R (R Z1283 u91 91) u121 121),(R u78 Z2364 78),Z3733⟩,⟨(R u78 Z647 78),Z1617,(R (R Z2721 u55 55) u61 61),(R Z3915 u121 121)⟩,⟨(R u82 Z910 82),Z1887,(R u60 Z2978 60),Z4030⟩⟩,⟨⟨Z244,(R (R Z1180 u95 95) u119 119),(R u123 (R u107 Z2206 107) 123),Z3538⟩,⟨Z488,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2435,Z3810⟩,⟨(R u78 Z715 78),(R u34 (R u1 Z1668 1) 34),Z2763,Z3939⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R Z3198 u61 61),Z4069⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4111 u103 103) u121 121),Z88,Z88⟩,Z1043,Z2028,(R u63 Z3273 63)⟩,⟨Z318,Z1212,Z2285,Z3613⟩,⟨(R u107 Z551 107),(R (R Z1444 u91 91) u124 124),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),Z2872,Z3987⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,Z1076,Z2074,Z3339⟩,⟨Z386,Z1235,Z2332,Z3651⟩,⟨Z615,(R (R Z1498 u94 94) u125 125),(R u60 (R u51 Z2652 51) 60),Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2932,(R Z4012 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1135,(R u34 Z2137 34),Z3469⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2369,Z3756⟩,⟨(R u78 Z652 78),(R Z1628 u31 31),Z2736,Z3921⟩,⟨Z917,(R (R Z1901 u97 97) u103 103),(R u60 Z3085 60),Z4051⟩⟩,⟨⟨(R u78 Z282 78),Z1187,Z2223,Z3546⟩,⟨(R u78 Z498 78),(R u27 Z1395 27),Z2450,Z3823⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u98 Z1735 98),Z2778,Z3965⟩,⟨(R u18 Z986 18),Z1965,(R (R Z3224 u125 125) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z2051,Z3319⟩,⟨Z329,Z1216,(R Z2302 u61 61),Z3617⟩,⟨Z571,Z1453,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z785,(R u34 Z1813 34),(R Z2881 u55 55),Z3997⟩⟩,⟨⟨⟨Z176,(R Z4148 u121 121),Z176,Z176⟩,(R u18 Z1087 18),(R u107 Z2091 107),Z3412⟩,⟨(R Z400 u80 80),Z1245,(R Z2354 u14 14),Z3684⟩,⟨Z630,Z1504,(R u60 Z2664 60),Z3904⟩,⟨(R u82 (R u65 Z866 65) 82),Z1856,(R (R Z2938 u59 59) u61 61),Z4019⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3493⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),(R u78 Z2375 78),Z3763⟩,⟨Z657,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z2750 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨(R u27 Z934 27),(R u34 Z1916 34),(R u60 (R Z3093 u59 59) 60),Z4057⟩⟩,⟨⟨(R Z296 u66 66),Z1191,(R u60 Z2240 60),Z3572⟩,⟨(R u27 Z515 27),(R u60 (R u27 Z1401 27) 60),Z2459,Z3829⟩,⟨Z726,(R u98 Z1740 98),Z2783,Z3971⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),(R (R Z3228 u94 94) u125 125),(R Z4079 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4097 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2016,(R u63 Z3266 63)⟩,⟨Z308,Z1199,(R u107 Z2253 107),Z3579⟩,⟨(R u27 Z529 27),Z1411,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩,⟨(R Z749 u31 31),(R u51 Z1765 51),Z2795,Z3977⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z2056,Z3325⟩,⟨Z343,Z1224,(R Z2324 u111 111),Z3635⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),(R u51 Z2598 51),Z3882⟩,⟨Z796,(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4003⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4161,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3439⟩,⟨Z406,Z1260,Z2361,Z3704⟩,⟨(R Z643 u14 14),(R Z1525 u14 14),Z2700,Z3911⟩,⟨(R u82 Z906 82),Z1875,Z2971,Z4026⟩⟩,⟨⟨(R u65 Z237 65),(R Z1176 u95 95),(R u98 Z2161 98),Z3522⟩,⟨Z455,(R u27 Z1349 27),(R u63 Z2396 63),Z3801⟩,⟨Z670,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2757,Z3935⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1937 98),Z3195,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4107 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,Z2021,(R u63 (R u60 Z3270 60) 63)⟩,⟨Z315,Z1205,Z2262,Z3596⟩,⟨Z543,Z1437,(R u51 Z2499 51),Z3859⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1799,Z2805,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,(R Z2060 u103 103),Z3333⟩,⟨(R Z352 u103 103),Z1228,Z2329,Z3642⟩,⟨(R Z612 u80 80),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3886⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z2911 u128 128),Z4009⟩⟩,⟨⟨(R u1 Z207 1),(R Z1126 u94 94),(R u34 Z2131 34),Z3464⟩,⟨(R u1 Z420 1),(R (R Z1285 u91 91) u121 121),(R u78 Z2365 78),Z3735⟩,⟨(R u78 Z648 78),Z1618,(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨(R u82 Z912 82),Z1888,Z2990,(R Z4031 u121 121)⟩⟩,⟨⟨(R (R Z273 u2 2) u14 14),(R (R Z1181 u95 95) u119 119),(R u123 (R u107 Z2210 107) 123),Z3539⟩,⟨Z489,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2436,Z3813⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u34 (R u1 Z1669 1) 34),Z2767,Z3961⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z3199 u61 61),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4113 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1044,Z2029,(R u63 Z3274 63)⟩,⟨Z319,Z1213,(R Z2297 u61 61),Z3614⟩,⟨(R u107 Z556 107),(R (R Z1445 u91 91) u124 124),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z782,(R u34 Z1810 34),Z2875,Z3988⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,(R u18 Z1077 18),Z2083,Z3341⟩,⟨Z391,(R u27 Z1236 27),Z2335,Z3661⟩,⟨(R Z616 u80 80),(R (R Z1499 u95 95) u125 125),(R u51 Z2653 51),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z2933 u59 59) u61 61),Z4015⟩⟩,⟨⟨Z218,Z1141,(R u98 Z2145 98),Z3488⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),(R u78 Z2370 78),Z3758⟩,⟨(R u78 Z653 78),(R Z1629 u31 31),(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨(R u27 Z922 27),(R u34 Z1906 34),(R u60 Z3087 60),(R Z4053 u103 103)⟩⟩,⟨⟨(R u78 Z287 78),Z1188,(R u60 Z2235 60),Z3553⟩,⟨(R Z509 u66 66),(R u60 (R u27 Z1398 27) 60),Z2453,Z3826⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u98 Z1736 98),Z2779,Z3966⟩,⟨(R u82 Z997 82),Z1971,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4128,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,Z2052,Z3320⟩,⟨Z331,Z1217,Z2307,Z3619⟩,⟨Z575,Z1455,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z786,(R u34 Z1815 34),(R Z2883 u55 55),Z3998⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u18 Z1089 18),(R u107 Z2094 107),Z3417⟩,⟨(R Z401 u80 80),(R u27 Z1247 27),Z2356,Z3686⟩,⟨Z631,Z1507,(R u60 Z2665 60),(R Z3906 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1862,Z2965,Z4020⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3495⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2376,Z3764⟩,⟨Z658,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z3930⟩,⟨(R u51 (R u27 Z935 27) 51),(R u34 Z1917 34),(R u60 (R Z3094 u59 59) 60),Z4058⟩⟩,⟨⟨Z300,Z1192,Z2241,Z3574⟩,⟨Z517,(R u60 (R u27 Z1403 27) 60),Z2460,Z3830⟩,⟨Z729,(R u98 Z1742 98),Z2787,Z3972⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),(R (R Z3229 u94 94) u128 128),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z2017,(R u63 Z3267 63)⟩,⟨Z309,Z1200,(R u107 Z2254 107),Z3589⟩,⟨(R Z534 u43 43),(R u60 Z1412 60),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3849⟩,⟨(R Z750 u31 31),(R Z1768 u43 43),Z2799,(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,Z2057,Z3327⟩,⟨Z347,Z1225,(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R u51 Z2604 51),Z3883⟩,⟨Z797,(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z4004⟩⟩,⟨⟨⟨Z194,(R Z4162 u121 121),Z194,Z194⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3445⟩,⟨(R u1 Z411 1),Z1267,(R u78 Z2362 78),Z3706⟩,⟨(R u78 Z645 78),(R Z1526 u14 14),Z2707,Z3913⟩,⟨(R u82 Z907 82),Z1877,Z2972,Z4027⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1177 u95 95) u119 119),(R u123 (R u107 Z2199 107) 123),Z3524⟩,⟨(R (R Z484 u2 2) u14 14),(R u27 Z1355 27),(R u63 Z2398 63),Z3803⟩,⟨(R u78 Z704 78),(R u34 (R u1 Z1663 1) 34),Z2761,Z3936⟩,⟨Z970,(R u98 Z1942 98),Z3196,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2025,(R u63 (R u60 Z3271 60) 63)⟩,⟨Z316,Z1210,Z2267,Z3598⟩,⟨(R u107 Z545 107),(R (R Z1442 u91 91) u124 124),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3860⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1800 34),Z2859,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,Z2064,Z3335⟩,⟨Z353,Z1229,Z2330,Z3644⟩,⟨(R Z613 u80 80),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2921,Z4010⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u34 Z2134 34),Z3465⟩,⟨(R u1 Z421 1),Z1288,Z2367,Z3739⟩,⟨(R u78 Z650 78),Z1620,(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨(R u82 Z914 82),Z1898,(R (R Z3013 u121 121) u124 124),Z4033⟩⟩,⟨⟨(R u78 Z275 78),Z1182,(R u123 (R u107 Z2212 107) 123),Z3540⟩,⟨Z495,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2446,Z3816⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 Z1719 34),Z2768,Z3962⟩,⟨(R u18 Z983 18),Z1955,(R Z3200 u61 61),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1046,Z2031,Z3317⟩,⟨Z320,Z1214,(R Z2299 u61 61),Z3615⟩,⟨(R Z559 u91 91),Z1447,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z783,(R u34 Z1811 34),Z2878,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z174,Z4146,Z174,Z174⟩,(R u18 Z1081 18),(R Z2086 u43 43),Z3368⟩,⟨Z392,(R u27 Z1239 27),Z2341,Z3665⟩,⟨(R Z617 u80 80),Z1501,(R u60 (R u51 Z2655 51) 60),Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R (R Z2934 u59 59) u61 61),Z4016⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3489⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u78 Z2371 78),Z3760⟩,⟨(R u78 Z654 78),(R Z1630 u31 31),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨(R u51 Z924 51),(R u34 Z1910 34),(R u60 Z3091 60),Z4055⟩⟩,⟨⟨(R u78 Z288 78),Z1189,Z2236,Z3559⟩,⟨Z512,(R u27 Z1399 27),Z2456,Z3827⟩,⟨Z724,(R u98 Z1737 98),Z2781,Z3967⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4076 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,Z2053,Z3321⟩,⟨Z332,Z1218,Z2309,Z3620⟩,⟨Z588,Z1464,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z787,(R u98 Z1826 98),(R Z2884 u55 55),Z3999⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u18 Z1093 18),(R u107 Z2103 107),Z3427⟩,⟨(R Z403 u80 80),(R u27 Z1248 27),Z2357,Z3691⟩,⟨Z632,Z1509,Z2692,Z3908⟩,⟨(R u82 Z901 82),Z1866,(R u60 Z2966 60),(R Z4022 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1156,(R u98 Z2157 98),Z3496⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),(R u63 Z2385 63),Z3786⟩,⟨Z659,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2753,Z3931⟩,⟨(R u51 Z936 51),(R u34 Z1922 34),(R u60 (R Z3096 u59 59) 60),Z4060⟩⟩,⟨⟨Z302,Z1196,(R u60 Z2242 60),Z3575⟩,⟨(R u27 Z518 27),(R u60 (R u27 Z1404 27) 60),Z2472,Z3833⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2788,Z3973⟩,⟨(R u82 Z1009 82),Z2011,(R u63 Z3235 63),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4105 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z2019,(R u63 Z3268 63)⟩,⟨Z310,Z1201,(R u107 Z2256 107),Z3591⟩,⟨Z539,(R u60 Z1413 60),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3854⟩,⟨Z761,(R u107 Z1781 107),Z2802,Z3980⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R Z2058 u103 103),Z3328⟩,⟨(R Z348 u103 103),Z1226,(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z606,Z1490,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3884⟩,⟨(R Z801 u14 14),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4007⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4164,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3460⟩,⟨(R u1 Z414 1),(R Z1282 u91 91),Z2363,Z3726⟩,⟨(R u78 Z646 78),Z1606,Z2710,Z3914⟩,⟨(R u82 Z909 82),Z1886,(R u60 Z2977 60),Z4029⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1179 u95 95) u119 119),(R u123 (R u107 Z2204 107) 123),Z3536⟩,⟨(R u78 Z486 78),(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 Z2402 63),Z3806⟩,⟨(R u78 Z706 78),(R u34 (R u1 Z1666 1) 34),Z2762,(R Z3937 u121 121)⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3197,(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4110 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1039,Z2026,(R u63 Z3272 63)⟩,⟨Z317,Z1211,Z2276,Z3602⟩,⟨(R u107 Z547 107),(R (R Z1443 u91 91) u124 124),Z2541,Z3861⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1801 34),Z2871,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1075,Z2070,Z3337⟩,⟨Z382,Z1231,Z2331,Z3647⟩,⟨(R Z614 u80 80),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2647,Z3897⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2922,(R Z4011 u121 121)⟩⟩,⟨⟨(R u1 Z212 1),Z1132,(R u34 Z2135 34),Z3467⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),(R u78 Z2368 78),Z3745⟩,⟨(R u78 Z651 78),Z1623,(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1900 u97 97) u103 103),(R (R Z3015 u121 121) u124 124),Z4050⟩⟩,⟨⟨(R u78 Z281 78),Z1184,(R (R u107 Z2218 107) u111 111),Z3543⟩,⟨(R u78 Z497 78),Z1394,Z2448,Z3817⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u34 (R Z1729 u2 2) 34),Z2776,Z3963⟩,⟨(R u18 Z985 18),Z1959,(R Z3201 u61 61),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,Z2034,Z3318⟩,⟨Z328,Z1215,(R Z2300 u61 61),Z3616⟩,⟨Z565,Z1452,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z784,(R u34 Z1812 34),(R Z2880 u55 55),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z175,(R Z4147 u121 121),Z175,Z175⟩,(R u18 Z1083 18),(R Z2088 u43 43),Z3380⟩,⟨Z395,Z1242,Z2343,Z3670⟩,⟨Z618,Z1502,(R u60 (R u51 Z2656 51) 60),Z3903⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R (R Z2935 u59 59) u61 61),Z4018⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3491⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R u78 Z2374 78),Z3762⟩,⟨Z656,(R Z1631 u31 31),(R Z2749 u119 119),Z3925⟩,⟨(R u51 (R u27 Z926 27) 51),(R u34 Z1911 34),(R u60 (R Z3092 u59 59) 60),Z4056⟩⟩,⟨⟨(R u78 Z293 78),Z1190,(R u60 Z2239 60),Z3560⟩,⟨Z513,(R u27 Z1400 27),Z2458,Z3828⟩,⟨Z725,(R u98 Z1739 98),Z2782,(R Z3969 u103 103)⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4130 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z2054,Z3323⟩,⟨Z334,Z1222,Z2311,Z3632⟩,⟨Z590,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨Z794,(R u98 Z1827 98),Z2898,Z4000⟩⟩,⟨⟨⟨Z186,Z4158,Z186,Z186⟩,(R u18 Z1094 18),(R (R Z2115 u97 97) u121 121),Z3432⟩,⟨(R Z404 u80 80),(R u27 Z1251 27),Z2358,Z3697⟩,⟨Z633,Z1513,(R Z2696 u115 115),Z3909⟩,⟨(R u82 Z902 82),Z1867,(R u60 Z2968 60),Z4024⟩⟩,⟨⟨(R u65 Z232 65),Z1158,(R u98 Z2158 98),Z3517⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u63 Z2390 63),Z3787⟩,⟨Z660,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2755,Z3932⟩,⟨(R u51 (R u27 Z937 27) 51),(R u98 Z1932 98),Z3177,Z4061⟩⟩,⟨⟨Z305,Z1197,(R Z2245 u43 43),Z3577⟩,⟨(R u27 Z520 27),Z1406,(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨(R Z747 u31 31),Z1746,Z2793,Z3974⟩,⟨(R u82 Z1010 82),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
