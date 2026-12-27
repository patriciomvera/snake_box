import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107913306) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 14832804051) (lf 3162419)) (node (lf 47832447000599) (lf 828762948696850582) (lf 53332555817037) (lf 3539297)) (node (lf 88521357582479) (lf 4094107697) (lf 127008761233574) (lf 102264782405656)) (node (lf 1384489) (lf 120410416455883) (lf 16712114393) (lf 102266258800686))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 118211661586583) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 94300641405253634983526424) (lf 123709890863261) (lf 3285391)) (node (lf 2214830097) (lf 1728707) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 32438747504683) (lf 15906480331) (lf 3227907) (lf 128655075131446))) (node (node (lf 43433863536647) (lf 1089973376486105250) (lf 66526963769429) (lf 3162443)) (node (lf 50031738707987) (lf 102816351084699) (lf 53332555800609) (lf 3391869)) (node (lf 319523) (lf 56630151012359) (lf 16175177961) (lf 10604027934)) (node (lf 1053944578930204834) (lf 6510207049) (lf 3522841) (lf 14630469699))) (node (node (lf 3422740499) (lf 1499191) (lf 1794139) (lf 3473751)) (node (lf 6936696433977169445004) (lf 499741) (lf 958565) (lf 95667175669776)) (node (lf 1368103) (lf 860233) (lf 8121131123) (lf 14362632278)) (node (lf 15906218125) (lf 120410953392339) (lf 3260709) (lf 128656685744206)))) (node (node (node (node (lf 1006706695) (lf 128657893703776) (lf 1006706695) (lf 1006706695)) (lf 3288719377) (lf 14832803989) (lf 3359031)) (node (lf 30238650327047) (lf 3825655861) (lf 6241869901) (lf 3342691)) (node (lf 87971601793166) (lf 1441185969646010416) (lf 13282128667113555558440) (lf 123155503644696)) (node (lf 3825606697) (lf 981897982156300482) (lf 208914994790460) (lf 123156980039726))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 972895731106496662) (lf 3506497)) (node (lf 7969822190145161576584) (lf 1116994424494424216) (lf 6510338139) (lf 3424627)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 129758144512170) (lf 128653330300956)) (node (lf 58827831894059) (lf 1695823) (lf 3326211) (lf 113262180548666))) (node (node (lf 113810124972175) (lf 7852171315) (lf 66526963769369) (lf 3440975)) (node (lf 102815008792731) (lf 103366643761306) (lf 123709823844512) (lf 3359103)) (node (lf 1368227) (lf 118211393167559) (lf 64329148424243) (lf 136350046027806)) (node (lf 7315234859) (lf 1513252360850833424) (lf 3293467) (lf 1876163))) (node (node (lf 5570453523) (lf 30239992635415) (lf 12765570287955625000986) (lf 3391835)) (node (lf 8117414157133615890572) (lf 103915929829532) (lf 2007269) (lf 13087408144)) (node (lf 30239724199943) (lf 14564270279) (lf 7852679221) (lf 15033720928)) (node (lf 26941189349391) (lf 981902380739748034) (lf 3211559) (lf 119861129461846)))) (node (node (node (node (lf 4764852231) (lf 15704342629) (lf 4764852231) (lf 4764852231)) (lf 97318524526737) (lf 47834326425623) (lf 3522871)) (node (lf 100615985504407) (lf 8120639543) (lf 6510321693) (lf 3211625)) (node (lf 2214846493) (lf 1441184869865881632) (lf 132506789404841) (lf 86871887822876)) (node (lf 12416524455) (lf 630859) (lf 25636356158) (lf 12214362166))) (node (node (lf 25840603766799) (lf 92484965266054652776169490) (lf 53332287348821) (lf 3195205)) (node (lf 50029859676187) (lf 33539064422427) (lf 6376087639) (lf 3252619)) (node (lf 88521357631633) (lf 1679561) (lf 7315742797) (lf 10940039198)) (node (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 3514795) (lf 12483076154))) (node (node (lf 720655664502898824) (lf 7852236853) (lf 136904298930391) (lf 3260753)) (node (lf 102265185861787) (lf 4094124077) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 10773348927599370633250) (lf 963883583378350274) (lf 1666395641519685682) (lf 12482723875)) (node (lf 7315365933) (lf 63228026200147) (lf 3408159) (lf 1966275))) (node (node (lf 116560313417877) (lf 11437260579116744491030) (lf 120410684874907) (lf 3539291)) (node (lf 18144022421519) (lf 516127) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 136905641320629) (lf 15436374118)) (node (lf 11142112670088899674126) (lf 5973385299) (lf 3309867) (lf 128657222615126)))) (node (node (node (node (lf 109962438246537) (lf 128658296356966) (lf 109962438246537) (lf 109962438246537)) (lf 132503030849681) (lf 12617996333166656798742) (lf 3473723)) (node (lf 100066162573463) (lf 8120639541) (lf 123709890977949) (lf 3457387)) (node (lf 2214846481) (lf 680003) (lf 59930565173323) (lf 10469531676)) (node (lf 15637815465) (lf 893005) (lf 16644964576) (lf 119858981978166))) (node (node (lf 43432789794827) (lf 133603213615283) (lf 53332287348761) (lf 3342661)) (node (lf 50029859659795) (lf 11584834534455803985946) (lf 6376054815) (lf 3506553)) (node (lf 123705863954577) (lf 1630279) (lf 132507057873069) (lf 13087522846)) (node (lf 129205167038635) (lf 13893189774) (lf 3178773) (lf 136351925076026))) (node (node (lf 1543675923) (lf 16443154611) (lf 123709622493337) (lf 3342675)) (node (lf 51131384569877) (lf 4094124077) (lf 8929278099347788546210) (lf 85771570872336)) (node (lf 1417385) (lf 598087) (lf 134156727763122) (lf 1597603)) (node (lf 15906218155) (lf 63228026183699) (lf 3522847) (lf 119860592590926))) (node (node (lf 17044108140551) (lf 100617327796375) (lf 120960977551514) (lf 3408225)) (node (lf 86441664369572614550765582) (lf 4228309039) (lf 128108608413863) (lf 85772107743256)) (node (lf 127005875314855) (lf 58829174300683) (lf 1693419988130267224) (lf 1966243)) (node (lf 96218744414351) (lf 5973385237) (lf 3457327) (lf 123159932829786))))) (node (node (node (node (node (lf 155655) (lf 136354072559706) (lf 155655) (lf 155655)) (lf 1450033) (lf 16443416787) (lf 3277107)) (node (lf 30238650327059) (lf 101167352037526) (lf 6510321755) (lf 3162467)) (node (lf 87421577519247) (lf 4094107681) (lf 1908841) (lf 13087473688)) (node (lf 3288670247) (lf 129206509478091) (lf 16712016089) (lf 13087653934))) (node (node (node (lf 2885902347) (lf 16644964472) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 118761685926086) (lf 3408193)) (node (lf 84628054252200188107210760) (lf 101717107974297) (lf 1008927827197329612) (lf 3482023)) (node (lf 53328528777233) (lf 1859779) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 58827026571307) (lf 15906611405) (lf 3260675) (lf 16107618358))) (node (node (lf 43433863667727) (lf 1482805) (lf 53332287332377) (lf 3244363)) (node (lf 85231410240267290920763402) (lf 846779546229620890) (lf 6510321697) (lf 3416479)) (node (lf 352291) (lf 56630687883271) (lf 16175145137) (lf 126454441230366)) (node (lf 1053944579064422562) (lf 6510206993) (lf 3162395) (lf 14631329882))) (node (node (lf 5570224147) (lf 31339772796967) (lf 51133398278219) (lf 3490135)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1876195) (lf 100065222246416)) (node (lf 30239724216359) (lf 598025) (lf 66528306159701) (lf 14630469667)) (node (lf 8707709976289488486540) (lf 133605092925651) (lf 3309861) (lf 16107814990)))) (node (node (node (node (lf 2617319431) (lf 16107962464) (lf 2617319431) (lf 2617319431)) (lf 3288702993) (lf 1761367) (lf 3408183)) (node (lf 47830836371463) (lf 66524279136309) (lf 6241869853) (lf 3408231)) (node (lf 87971601760398) (lf 1441185969646010400) (lf 13282196222757233557544) (lf 16107372568)) (node (lf 7046832169) (lf 1053955576194228418) (lf 208914994659388) (lf 16107552814))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 118761685827734) (lf 3522881)) (node (lf 7969822190145161560200) (lf 1531963) (lf 6510338135) (lf 3506547)) (node (lf 6509830169) (lf 1646787) (lf 129758144315562) (lf 133051376877596)) (node (lf 58827026554891) (lf 5302214671) (lf 3350935) (lf 117660227125306))) (node (node (lf 113811198713999) (lf 4094107701) (lf 123709622509781) (lf 3457359)) (node (lf 120407194837147) (lf 102816283967642) (lf 1859683) (lf 3383707)) (node (lf 1400995) (lf 127007486189767) (lf 63228563054643) (lf 11678277678)) (node (lf 4094042157) (lf 1513262256455483408) (lf 3490077) (lf 15436636262))) (node (node (lf 15944596496403) (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3440987)) (node (lf 1302559) (lf 516155) (lf 1892455) (lf 113259361976336)) (node (lf 56628540203047) (lf 15638012103) (lf 8121131093) (lf 1335397)) (node (lf 26941189316623) (lf 1089988771796639938) (lf 3309863) (lf 123159664394326)))) (node (node (node (node (lf 2617434119) (lf 1966181) (lf 2617434119) (lf 2617434119)) (lf 132503030849709) (lf 12617996333166656897094) (lf 3211577)) (node (lf 118208171548823) (lf 66524279136297) (lf 105180088500219139439820828) (lf 3309929)) (node (lf 53328528793629) (lf 1597507) (lf 136904835915945) (lf 10940022812)) (node (lf 15637749927) (lf 6241755211) (lf 2040049) (lf 13087719478))) (node (node (lf 43432789811215) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3227973)) (node (lf 50029725442067) (lf 32439015923739) (lf 6376087631) (lf 3375481)) (node (lf 123705863954589) (lf 1745097) (lf 7315742765) (lf 95668115193886)) (node (lf 90068884532266470469812234) (lf 113813078204559) (lf 3547567) (lf 126456320278586))) (node (node (lf 792721505079378060) (lf 12416622771) (lf 123709622509721) (lf 3162451)) (node (lf 119859250954395) (lf 4094124061) (lf 133606435250403) (lf 3506559)) (node (lf 1384611) (lf 1035941177416278210) (lf 1666395090623021106) (lf 12483584058)) (node (lf 11879686315) (lf 63228026216531) (lf 3440927) (lf 16241279043))) (node (node (lf 1237015) (lf 101717107957927) (lf 120960977617098) (lf 3244381)) (node (lf 17044242358287) (lf 4228341815) (lf 1612345848116297766) (lf 16107307024)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 1117027413064843444) (lf 15704342563)) (node (lf 11142112670088899641358) (lf 6241820755) (lf 3326251) (lf 16107880534)))) (node (node (node (node (lf 109962438312073) (lf 16108011622) (lf 109962438312073) (lf 109962438312073)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3506491)) (node (lf 117659959230615) (lf 3825541145) (lf 121510733455517) (lf 3506539)) (node (lf 6509830175) (lf 811075) (lf 58830516477995) (lf 13087506460)) (node (lf 15637881001) (lf 630797) (lf 3162371) (lf 123157516910646))) (node (node (lf 43433863536651) (lf 133603213631667) (lf 66526426882121) (lf 3162439)) (node (lf 32437673615371) (lf 11584834533905444192282) (lf 6375989279) (lf 3187075)) (node (lf 88521223381137) (lf 47834058006599) (lf 1080994218402152620) (lf 113260301500446)) (node (lf 129205167055019) (lf 13893157006) (lf 3277077) (lf 13826023502))) (node (node (lf 1812111379) (lf 12685090997) (lf 123709622395033) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 827491) (lf 86871082516496)) (node (lf 1482921) (lf 5973286983) (lf 1099011914909499570) (lf 13825064995)) (node (lf 12685025453) (lf 102157552558725185994768402) (lf 3178789) (lf 123159127523406))) (node (node (lf 30238650343447) (lf 828762948696850582) (lf 120410617757850) (lf 3440993)) (node (lf 86441664369572064459407374) (lf 4228309023) (lf 127558852821190) (lf 86871619387416)) (node (lf 127005875364007) (lf 58829979607051) (lf 1693419988130267192) (lf 16241680498)) (node (lf 96768768688294) (lf 6241820693) (lf 3506479) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033213024) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719405) (lf 14832836821) (lf 3309875)) (node (lf 47830836371475) (lf 100617260679318) (lf 53332555816989) (lf 3228003)) (node (lf 720663361889681550) (lf 4094042145) (lf 66527500755017) (lf 113259898847256)) (node (lf 3825541159) (lf 129207314784459) (lf 7852630109) (lf 113261375242286))) (node (node (lf 5033385995) (lf 63225610018867) (lf 972895731106496662) (lf 3440961)) (node (lf 119307280507029) (lf 101717107875993) (lf 995415378645057692) (lf 3359091)) (node (lf 6509830173) (lf 696397) (lf 129207851638955) (lf 10469810204)) (node (lf 58827831877675) (lf 15906480269) (lf 3285391) (lf 136351656640566))) (node (node (lf 81605370651179753903570950) (lf 3825639475) (lf 66526963769417) (lf 3293515)) (node (lf 85232590831888008332066826) (lf 103366643826858) (lf 6510288929) (lf 3441021)) (node (lf 417827) (lf 98530627489893313900199942) (lf 132506990739632) (lf 128653464518686)) (node (lf 3288703019) (lf 6510190609) (lf 3244315) (lf 15033983072))) (node (node (lf 3422773267) (lf 31339772796951) (lf 50033349713947) (lf 3539287)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 1908965) (lf 102264245534736)) (node (lf 56628003282983) (lf 7047159881) (lf 66528306159669) (lf 14631067738)) (node (lf 1433647) (lf 133605361361107) (lf 3326245) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (lf 3288670225) (lf 48934106587207) (lf 3424567)) (node (lf 47832447049751) (lf 3825655849) (lf 6510321749) (lf 3424615)) (node (lf 87421510402190) (lf 1441185969645944864) (lf 136905372803303) (lf 133051108442136)) (node (lf 7046897705) (lf 1053962173263995074) (lf 208914457788476) (lf 136351119769646))) (node (node (lf 1171471) (lf 63225610002451) (lf 118211594469526) (lf 3547567)) (node (lf 1269787) (lf 33539064487979) (lf 6510338127) (lf 3277173)) (node (lf 6509830161) (lf 1679555) (lf 129207784521898) (lf 136349911810076)) (node (lf 58827831861259) (lf 5302181903) (lf 3449251) (lf 119859250413626))) (node (node (lf 113811198828687) (lf 3825639445) (lf 119311441764505) (lf 3490127)) (node (lf 120409073885339) (lf 1548349) (lf 63229100089443) (lf 3408255)) (node (lf 1466531) (lf 127008023060679) (lf 1666395641519816786) (lf 12214255651)) (node (lf 3288702989) (lf 1728595) (lf 3522845) (lf 15705071722))) (node (node (lf 10182981059645553156114) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3473755)) (node (lf 18144022454295) (lf 516151) (lf 57731273482279) (lf 117657408552976)) (node (lf 56628003266567) (lf 13490512009) (lf 8121131061) (lf 1876131)) (node (lf 25841409253391) (lf 1089990970819895490) (lf 3162411) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 103366625961301253300994070) (lf 3359035)) (node (lf 118209782161559) (lf 66524279136281) (lf 123709890978005) (lf 3342697)) (node (lf 2214846489) (lf 581699) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 12416589993) (lf 7315497035) (lf 2040033) (lf 113261912113206))) (node (node (lf 43433863553039) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3260741)) (node (lf 50031738724379) (lf 11584834534455804051498) (lf 6376087583) (lf 3424633)) (node (lf 88521357598865) (lf 1745101) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 102816082665643) (lf 13893189830) (lf 3383707) (lf 128655343566906))) (node (node (lf 792721505079378056) (lf 12685058227) (lf 119311441666201) (lf 3277139)) (node (lf 119859250970779) (lf 499771) (lf 8634112179769926238370) (lf 3539327)) (node (lf 1417379) (lf 1035945575462789314) (lf 134156727894226) (lf 1597475)) (node (lf 12684992683) (lf 50033618214931) (lf 3473695) (lf 16241942642))) (node (node (lf 17044108140563) (lf 101717107957911) (lf 990912328639266970) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 4228341807) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 100617059377319) (lf 58829979639883) (lf 2039929) (lf 15704809578)) (node (lf 11142112669538808283150) (lf 6241853525) (lf 3408175) (lf 133055269191766)))) (node (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 132503030800529) (lf 119311441748167) (lf 3522875)) (node (lf 117659959279767) (lf 8120639529) (lf 121510733389981) (lf 3244397)) (node (lf 2214830105) (lf 1630403) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 3187075) (lf 12214640694))) (node (node (lf 25840603750407) (lf 837769598330101922) (lf 48934106505241) (lf 3211591)) (node (lf 50029859659787) (lf 103916399648939) (lf 1843297) (lf 3219847)) (node (lf 123705863938193) (lf 56630687948871) (lf 1067481769849749676) (lf 119857371365406)) (node (lf 837765199746654370) (lf 113813011087502) (lf 3375385) (lf 14362001475))) (node (node (lf 3422724115) (lf 16443187381) (lf 136904298930329) (lf 3408215)) (node (lf 85837127663781805736280076) (lf 499765) (lf 860261) (lf 9663963152)) (node (lf 1482925) (lf 7047028807) (lf 133605831098546) (lf 13825761358)) (node (lf 12684992653) (lf 102158438002440724053245970) (lf 3195173) (lf 13825253454))) (node (node (lf 47830836387863) (lf 101167352135846) (lf 1810525) (lf 3490145)) (node (lf 88521357615255) (lf 4228243487) (lf 127558852821158) (lf 10939990040)) (node (lf 819750800968704162) (lf 99740291179273090748661770) (lf 1693419988130136120) (lf 16643981347)) (node (lf 96768768688270) (lf 7852433429) (lf 3522863) (lf 126458467762266))))) (node (node (node (node (node (lf 1589410) (lf 126458870415456) (lf 1589410) (lf 1589410)) (lf 3288719401) (lf 16443449557) (lf 3326259)) (node (lf 47832446984211) (lf 1515577) (lf 6241869909) (lf 3309923)) (node (lf 87971601793174) (lf 3825606689) (lf 66527500754985) (lf 119856968712216)) (node (lf 7046766631) (lf 129207314800843) (lf 208914994790492) (lf 117659421818926))) (node (node (lf 5033517067) (lf 63225878454323) (lf 118761685926038) (lf 3473729)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 1008927826794610844) (lf 3391859)) (node (lf 2214797329) (lf 827477) (lf 129758144512202) (lf 126454307012636)) (node (lf 32438747488267) (lf 1062970472097464460) (lf 3293443) (lf 13087752250))) (node (node (lf 96217938927759) (lf 4094074931) (lf 53332287234073) (lf 3408207)) (node (lf 85232590957988797898440714) (lf 103366643826842) (lf 12986944728738600517664) (lf 3539325)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1990771) (lf 16107421726)) (node (lf 4094009387) (lf 6510157841) (lf 3277083) (lf 1597541))) (node (node (lf 5570256915) (lf 31339772698647) (lf 12765570287955625001034) (lf 3359067)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 1941733) (lf 9664225296)) (node (lf 56628540153895) (lf 7047028745) (lf 7852679253) (lf 15033172003)) (node (lf 26941189349415) (lf 133605361377491) (lf 3162407) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 11215841098488869093392) (lf 48934106587159) (lf 3506487)) (node (lf 47832446984199) (lf 3825655833) (lf 6510321741) (lf 3457383)) (node (lf 1318945) (lf 1441185969377509408) (lf 132506789404873) (lf 136349643374616)) (node (lf 11879653543) (lf 1053962173398212802) (lf 778303) (lf 102266795671606))) (node (node (lf 17043571204103) (lf 63225878437907) (lf 1777753) (lf 3178821)) (node (lf 32437673631771) (lf 33539064487963) (lf 6510338079) (lf 3309941)) (node (lf 88521357631641) (lf 1745091) (lf 1941613) (lf 10603487262)) (node (lf 90067113590792198824411146) (lf 43435743043599) (lf 3482023) (lf 123157785346106))) (node (node (lf 1187857) (lf 7852204085) (lf 123709622509769) (lf 3211601)) (node (lf 120409073901723) (lf 4094124085) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 1859747) (lf 127008023109831) (lf 1666395641519816754) (lf 12215148598)) (node (lf 7315267629) (lf 50033618231379) (lf 3359007) (lf 1966147))) (node (node (lf 116560313385109) (lf 11437260579666835849238) (lf 121510733439131) (lf 3490139)) (node (lf 18144022454287) (lf 516143) (lf 56631493189671) (lf 119856431841296)) (node (lf 56628540137479) (lf 15638143177) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 11142112670088899674150) (lf 1089990970954113218) (lf 3244331) (lf 126458199326806)))) (node (node (node (node (lf 92919001391241) (lf 16643981413) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 12617996333166656897046) (lf 3391803)) (node (lf 118209782210711) (lf 3825639449) (lf 123709890977997) (lf 3391851)) (node (lf 53328528793625) (lf 614467) (lf 1925227) (lf 102265050841116)) (node (lf 11879653513) (lf 761933) (lf 1974497) (lf 117659958689846))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 66526963769431) (lf 3293509)) (node (lf 32437673615379) (lf 11584834534455804051482) (lf 6376054863) (lf 3449251)) (node (lf 123705863954585) (lf 1026937276964864194) (lf 132507057873101) (lf 102265185058846)) (node (lf 129204361732267) (lf 113813011087502) (lf 3211535) (lf 16107651130))) (node (node (lf 792721505079361672) (lf 12148170901) (lf 136903762043033) (lf 3293523)) (node (lf 1286173) (lf 4094124085) (lf 8929260084949279064226) (lf 83572547584016)) (node (lf 1482915) (lf 1646665) (lf 134156727894194) (lf 1335363)) (node (lf 11611234445) (lf 63227757748243) (lf 3490079) (lf 16644595832))) (node (node (lf 47830433718291) (lf 101717107859607) (lf 120960977617050) (lf 3375457)) (node (lf 86441664369572614550798350) (lf 4228341791) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 127005338443943) (lf 50033081278475) (lf 66528305946681) (lf 1966115)) (node (lf 97318524477583) (lf 7852466261) (lf 3440943) (lf 136353804124246)))) (node (node (node (node (lf 2885804043) (lf 16108044394) (lf 2885804043) (lf 2885804043)) (lf 1080961229026328744) (lf 119311441748119) (lf 3350935)) (node (lf 1253401) (lf 8120639513) (lf 123709890928797) (lf 3309933)) (node (lf 53328528777241) (lf 1663171) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 1400875) (lf 14832738507) (lf 3195139) (lf 126456051843126))) (node (node (lf 43432789794823) (lf 1089971177462849698) (lf 66526426882073) (lf 3342663)) (node (lf 50031738740763) (lf 103916399583387) (lf 6510321753) (lf 3375485)) (node (lf 1335331) (lf 47834057990151) (lf 1080994217999302828) (lf 123155906297886)) (node (lf 1053937981860438178) (lf 6510207053) (lf 3490073) (lf 14362894422))) (node (node (lf 1812127763) (lf 12685058197) (lf 9150593986187708924056) (lf 3424599)) (node (lf 121506572181645) (lf 499757) (lf 893029) (lf 10939924496)) (node (lf 1026919682631073954) (lf 729161) (lf 2007157) (lf 14362001443)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 3227941) (lf 126457662455886))) (node (node (lf 47830433718279) (lf 101167352135830) (lf 53332555817045) (lf 3514795)) (node (lf 88521357615247) (lf 4228358201) (lf 127558852591782) (lf 100065759117336)) (node (lf 1035927981128999074) (lf 99740291233316286277107722) (lf 1693419987324829752) (lf 16644333688)) (node (lf 96768768655502) (lf 14564368595) (lf 3211569) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x173a412c3e70845 0x209e31085cf8d96 0x1882414c6b70bed 0x1124385482b8d96) (w 0x3d2416c8231016 0x18aa417c2f1017e 0x16c4314462b8b66 0x1ad2418c5d7061e)) (q (w 0x20d631288338d6e 0x13ea41bc0bf0f5d 0x115419b483989a6 0x20f635b867a9077) (w 0x2fc3d9483f8d6a 0x173c33b48418ffa 0x211636985909087 0x3e4423c5d70b62))) (q (q (w 0x212e36485909093 0x213e359884d8b6a 0x1b22428c6cb0d65 0x214e2c886770d96) (w 0x178a30ac6cb0c29 0x21560a886370cea 0x213c2be48578652 0x1a3e2d7868e909f)) (q (w 0x2144304485989ee 0x216e143827e90a3 0x145242ec34f0769 0x1dd4003485f8326) (w 0xbac42547758f9a 0x16cc2ec484b8b6a 0x21860dd82008bb3 0x17562fc86a30ba9)))) (q (q (q (w 0xeea431c3390775 0x2fc07b48658092 0x7c2434c11b10cf 0x464378486b8352) (w 0xbac3c0486d8236 0x534003478185de 0x21c609c810a90df 0x176c300c6bb0c01)) (q (w 0x432439c1510466 0xa441354875812e 0x21e616a830890ef 0x3e243dc25d0ae5) (w 0x21f617d811700f6 0x188243fc2530479 0xc2c15a88818c2a 0x18ca441c11b05aa))) (q (q (w 0x124c19486730d62 0x18ce0bd84fc8927 0x19ce36086c30cf1 0x422442c0930215) (w 0x1d840034887809a 0x1d3c00347618f7e 0xbac186474f8f26 0x19f633f867c9113)) (q (w 0x1a8c325488b8c52 0x193633f864c8c97 0x188a446c5ad0c19 0x199a447c6c10d86) (w 0x224e33b88918d96 0x174444ac6c30c2d 0x1e9c3a98006912f 0x1f0c3b280068ea7))))) (q (q (q (q (w 0x22663a980cd0ecb 0x226e3b487c5000d 0x20ea367c6cf0b21 0x16bc2fc483b889a) (w 0x189e31381f30b5f 0x227644d84ab0ec1 0x1db4003489f8126 0x11ca450c3370edb)) (q (w 0x1822451c31f0642 0x20d42be46098d96 0x18263048620914b 0x1adc32f48a784de) (w 0x22ae365865a9153 0x1b422e9c88d0ba5 0x17e62c885f90d46 0x16cc2fe48ad83e6))) (q (q (w 0x22be45486488bfb 0x1e92458c17b0509 0x22ce3cd8797086e 0x175a45ac6c30d81) (w 0x20ac32d45b18b62 0x1e6c148880c8baf 0x184c35e85dc8cb7 0x1340fe461382a2)) (q (w 0x8d42d28602916f 0x18bc19445a58bc2 0x5442d585e49173 0xca412688548b57) (w 0x226c2548764849b 0x5240a682848bcb 0x22ee067876490ab 0x22f618e83210859)))) (q (q (q (w 0x43245fc2ed0e9d 0x189c18648c1809a 0x19a636186689187 0xd3c1dd465d8cba) (w 0x231e3478660918b 0xd52306c8290c19 0xf4c3fe4829863a 0xc3441586c89193)) (q (w 0x20ae17086c98b22 0x1cce17882ef0e65 0x232e18e83230a01 0xa8640b86130541) (w 0x184e3a58783000d 0x22f43a5c855000d 0x1eec3ae80068f07 0x215626687448ebb))) (q (q (w 0x1cc2466c4cd1011 0x15523b4c769095e 0x1b4a467c4e309d2 0x10dc3c646d38cfe) (w 0x122c3fc47878f0e 0x6a415c478d8e46 0x82418748d185b6 0x824313830e91a7)) (q (w 0xf3423d46278b1e 0x1adc35448d586e2 0x1a9636586a48d53 0x24c365c12f020d) (w 0xc74190842491af 0xc7418f83b4884b 0x162c447830a91b3 0x189e0b58626911f)))))) (q (q (q (q (q (w 0x182e35386c30c15 0x1b1246dc6b30afd 0x16b635a858b0b5a 0xb1a29ec4e70a79) (w 0xada12dc25304b6 0x7d235ac30b1102 0x1aec2cd460d8c1a 0x54400285db0d8b)) (q (w 0x237e0d181ab11bb 0x1b92470c5630af9 0x238e3d487370092 0x1d22472c4490af9) (w 0x1b0c35348e78ac2 0x23ae0d481f491d3 0x13dc35386c30d15 0xa44410468b8aa6))) (q (q (w 0x16742cd80048d4f 0x16762b085508b37 0x1c3a0e0c1d30381 0x7d2476c28f0522) (w 0x16cc30e48ef82d6 0x187614a88e48b67 0x13da472c0730219 0x138c26b48f182d6)) (q (w 0x185435f44d7829e 0x23ce1c383b88c2b 0x7f247ac291061d 0xa443eb48f78376) (w 0x23be2c788ee91f3 0x1c44d84af0e71 0x1a8c34c47698ed2 0x7540ed81fc91f7)))) (q (q (q (w 0x23fe0c781fc91fb 0x1a5a480c22b056d 0x12b43ae46978d86 0x16cc15a44ad9136) (w 0xc7c190847a9207 0x194e35d8652920b 0x1aec32049078c5e 0x24263eb80068c83)) (q (w 0x11ea485c04d0c25 0x824379490d870e 0x584137478b8f16 0x24461a4842a921f) (w 0x1adc3464913889e 0x1ade1a783bc8d1b 0xcda24bc497066d 0xda42134915880a))) (q (q (w 0x112c2278336922f 0x125624a8496889f 0xef224bc8fb0a41 0xc741da4521809a) (w 0x1c0c37e80069233 0x16d435f858c8dfb 0x14362862e8b6b 0x8a446e462f8652)) (q (w 0x54c00346c58446 0x246e11d828482a7 0xb2a48ec28704f9 0x138c26a491f8476) (w 0x248624c847689ab 0x54248bc9170859 0xe7c23b45a58b4a 0x8ec2ae492388f6))))) (q (q (q (q (w 0xadc44b80f6924b 0x249e17b82d50232 0x131a494c561109d 0x19a4366485390a6) (w 0x24b62c884671257 0x18ba497c4a90906 0x11ca498c37306ee 0x174c07c49338716)) (q (w 0xb84185493584da 0x2296452830a926f 0x199a49cc0cf058d 0x6a2dac4670b6a) (w 0xf3c317466786da 0x116419b43cf87aa 0x2c4235445988b6 0x1a8c33640b186ea))) (q (q (w 0x116e29184670d32 0x10b200dc01b00ad 0x120c2354057869e 0x1a8e47f82008d33) (w 0x23fe2348893098d 0x42249dc1350215 0x24f602481310192 0x131a49fc0cb0211)) (q (w 0x13f232fc65f107a 0xca241ec1790a22 0x214a4a0c6390782 0x1b4c33149438906) (w 0x251620c86d38b22 0x1642423c847105d 0x124442949478d9a 0x1b0436186cc9293)))) (q (q (q (w 0x1b362c386c18b22 0x164231cc6390651 0x19cc2c346d18da2 0xd561aa83b49297) (w 0x198a4a6c10f020d 0xbec4a246638cfe 0x16cc36a4945811a 0x24da15dc5910576)) (q (w 0x4224a7c6810c56 0x18b43084951821e 0x164413686d50c23 0x25561a9842292a7) (w 0x13f24abc08d01e9 0xd4427d495982f2 0x13ec42f850092b7 0x185c361894690bf))) (q (q (w 0x11aa361c2b90c2f 0x25422f495d817e 0xca24afc423085a 0x9642b946378c6e) (w 0x142a4b0c5550aba 0x61e27884f7030e 0x19ba483c9070651 0x234136466f8cfe)) (q (w 0x253e4a784c692c7 0xc2a30bc617056d 0x24ac2344835906a 0x18542c5492b8b22) (w 0x135e19184d68c2b 0x90226ac14f09a9 0x5240be4241829a 0xfa619083e882fb))))))) (q (q (q (q (q (q (w 0xd4226cc14f09b1 0x53411f4351863a 0xfb619083ec847f 0x6fa0dec14b0379) (w 0xc7c1c441bf8296 0xfae19083ea8713 0x5fa1f7c32107dd 0xc741a9417f8292)) (q (w 0x8f60a6823c86a7 0x15ca43dc4e910f5 0x52c0e144e989d2 0xe3618f838c8387) (w 0xe3a1c5c31f0715 0x139428a438f863e 0x14fe273853e8a2b 0x21fa273c4e70a75))) (q (q (w 0x52c0e0414d829a 0x6c60a181b08383 0xdfa284c4dd0a11 0xc5c1be437f862e) (w 0x6ce0a181b286fb 0x15ba285c4dd0a15 0x51411a453b89c2 0x8ce0a28232846b)) (q (w 0x14d2118c1450461 0xc641ef453589be 0xf6e18c83da87bf 0x6ba1eec31907b9) (w 0x5040b941af8286 0x5c60a0817082e7 0xd121a3c315068d 0x51c2684345862a)))) (q (q (q (w 0x133e0a384ce89a3 0x20ba2b7c4af10f9 0x12a434c4573896a 0x20be17588788d33) (w 0x242243bc2ed10ed 0xbec4ab477f8efe 0x21a6257886890f3 0xa82439c14510e5)) (q (w 0xbc444142a18efa 0x21fe0a188de90fb 0x24c2441c2fb1269 0x12a44a148df862e) (w 0xf3e18c83ce9213 0x1a47fc4a911fd 0x169c002415582aa 0x16a62d480048b4f))) (q (q (w 0x122cfc59f0009 0x168c00245a18b42 0x168e2ed8150800b 0x5422edc5dd02a1) (w 0x17840a845dd8bbe 0x5462f181508bbf 0xca22f0c6310651 0x1b542c843298c6a)) (q (w 0x16fe33f85be8b23 0x17022e5c67f0b95 0x18b42e645c18c5a 0x178e35d86828b9b) (w 0x170a316c6bb0c75 0x1aec2f345c38d76 0x17b635d85ec8bcf 0x176a2cfc6bd0b3d))))) (q (q (q (q (w 0x1af42f045db8d7a 0x18c635886848bc3 0x17722d0c6b10b41 0x1a8432845dd8d62) (w 0x1635080048c6b 0xca22efc6a10bbd 0x19d42e443298d42 0x18ee33a86448b93)) (q (w 0x169a322c6750cad 0x19d431b45a78cea 0x17ce30f85f28c6f 0x16a2303c61f0c0d) (w 0x52400345a98c3e 0x55e0ab80068293 0x1a0a7c14f000d 0x52c003413f827e))) (q (q (w 0x187e3ab80068297 0x1a328c76b000d 0x1dc400346578e62 0x19fe3bd80068ceb) (w 0x1a341c779000d 0x1b7c00346858e26 0x57e3ac815e800f 0x133a268c31b09a1)) (q (w 0x136c26844cf8636 0x133e26d84ce89a3 0x1352350c7c90ed9 0x138c26c44d58646) (w 0x53e191814e89b3 0x187a09fc755027d 0x1f1c32843138626 0x57e3e4815e89c7)))) (q (q (q (w 0x19d230fc7390cad 0x1f5433f46518f96 0x19d63e886828caf 0x1a33fc71b0d09) (w 0x12e443c40078dd2 0x1a1617b88688d07 0x251217ac2f511a1 0x3cc1d846b18972)) (q (w 0x22a4325846d0836 0x251c36786d10cd2 0x191e33486468d77 0x215a0a6c2750299) (w 0x6fa13ac5050a0e 0x1af616582c703aa 0x181236ac84d0c41 0xe041aa46df8b4e))) (q (q (w 0x1cc645783b08e27 0x100e2ab84030ab9 0xed23aac65d08d9 0x2142d44757871a) (w 0x16aa3acc0f90116 0xdc41dc476b85be 0xcfc19d862e8edb 0x1de636a830e8ee3)) (q (w 0x216a3bdc0730209 0xf3423b47c78442 0x21142d880f48f93 0x191e323846690b7) (w 0xc2a434c62b0615 0x14642c348798daa 0x146645a84670a9a 0x149a457c5490b15)))))) (q (q (q (q (q (w 0x76429f48d18a5e 0xb842d6857c9263 0x237a2d6c5610916 0x18dc34f49358676) (w 0x250e0e8869f8a6a 0x1a462ed86910a11 0x42a442c1371109 0x22d42c4494580e6)) (q (w 0x16a431f834692af 0x25961e684268c7f 0xf72074c06f01d1 0xdd44964907920e) (w 0x259e0c68508925b 0xc2a4b4c093084d 0xfb4211496b8256 0x25be34e853492db))) (q (q (w 0x25c61a6850f09f5 0x149a4b9c0930855 0x254215497589a6 0x106403183de92ef) (w 0x259c2be43df8826 0x99411849678af2 0x153403483da92f3 0xe14293497b8a9e)) (q (w 0xe4c28e497d8a6e 0x16ac34a4393873a 0x162c33984c692ff 0x67600b819c8ce7) (w 0xdae280836b09f9 0xb2c1648255047d 0x260e43782ca9303 0x162a4c2c621061d)))) (q (q (q (w 0xb542c449878d82 0x262e36a88889313 0x22c46f498d85aa 0x264619e8412931f) (w 0x14fa4c9c5770b15 0x265629685270372 0x25b24cbc4530991 0x11e24ccc333069a)) (q (w 0xfac499499b8716 0x267e11d827c933b 0x268624e849b066d 0x149c29683a31261) (w 0x17742f781b08747 0x24c601681088bdf 0x9024d1c17d09f9 0x2696142828304a6))) (q (q (w 0x269e1eb80850835 0x22224d4c2d50615 0x17a40b849ab85aa 0x1b3c354854c935b) (w 0x26461e98990935f 0x26424d8c0ad020d 0x1cc21646d38da6 0x26d611d82c69367)) (q (w 0xed24dbc3e90aa9 0xd3c27d49b986e2 0xed41b483549377 0x26fe0ec81bc937b) (w 0x83e10785db0bfd 0xdf645c864106f9 0x153a2ffc9a108f1 0xd1a320c569044a))))) (q (q (q (q (w 0x270620b8413002a 0x21721a5c34b0769 0x15842c549c3870e 0x20fe41f84c6938b) (w 0x13ca4e3c5e10c79 0x3e24e4c50702ce 0x91443949cb811a 0x18dc357853a939b)) (q (w 0x273e01683ba8d5f 0x26b24e8c08d0ae5 0x14bc2a249ad8306 0x2756301823093a7) (w 0x4320d6c1ad0a45 0xdbc42f49d79216 0x198c35549d989f6 0x27761e9841693b7))) (q (q (w 0x104a4b9c83b12e5 0x158445249df87a6 0x278e43782c693c3 0x2796233865d0835) (w 0x9f24f3c3490845 0x181c31c49e98442 0x1ec44149eb8462 0x1a6e326869a9107)) (q (w 0x19ce24881230ce5 0x9324f6c3c30f29 0x6240e6839b07f2 0x262a06ec0dd01b6) (w 0x12444a741cd85a6 0xe6e14f87a4849b 0xb2a1fcc9ed0dc5 0x134c296494f8376)))) (q (q (q (w 0x27b616d858c9317 0x214a4f7c4710779 0x2ec2d449f18892 0xb7418549f3816e) (w 0x93c2c549f58532 0x168a4fbc2dd0616 0x169a4fcc205040e 0xcda4fdc0b9017a)) (q (w 0x5424fec4a1093e 0x11ea4ffc205040e 0x9541654a01819e 0xffc2aa4a038592) (w 0x165c3cd4407880e 0x101e2698406940b 0x281e351817f0401 0x7060ff81c10401))) (q (q (w 0x324504c1330211 0x283602683ba9417 0x224e263889308cd 0x1cc619e87311321) (w 0x1d561e987551321 0x264629483a10711 0xbc44224a0f8a5a 0x14c0cb86669423)) (q (w 0x64c0bf419780a2 0x285605a82f49427 0x15742aa82590479 0x28662998588942f) (w 0xa3c453c8a70615 0xd4a50dc58f05a6 0x2876216842706d2 0x157250fc3e70ab9)))))))) (q (q (q (q (q (q (q (w 0x9661f3855504b2 0x1572510c1c711b9 0x8f61f38259047a 0xa0a12cc0970f05) (w 0x25c3b04a2382f6 0x289e44d84ab144b 0x229e2c788ed114d 0x28a60a581490401)) (q (w 0x148618e831f0a41 0x28ae290804d1451 0x5f2516c769095a 0x5f627d85010326) (w 0x26fe29689bf0a4d 0x53c517c23d0cad 0x289c3b44a31913a 0x28ce1a78500944f))) (q (q (w 0x1c0a486270ca2 0xb4485889d029e 0xa3c313c7690092 0x241444d812b146b) (w 0x289c3a785e50206 0x1bf2513c769095a 0x227e3b48a27113e 0x10ac05483490031)) (q (w 0xa1c148877f08ae 0x1c44d812d0c4e 0x227445e81530092 0x227c256874f0ed2) (w 0x227c44e86fd0f06 0x1e0c51a874e8c4f 0x227400388bd0252 0x12b4024889f0c4e)))) (q (q (q (w 0x1da2313c89b0ed2 0x286a44fc6270216 0x33c33f8753023e 0x19440b58109127e) (w 0x53c3a78501023f 0xd3c08f4a1b8292 0x24c37e80731436 0x47e30980970e9e)) (q (w 0x286e18e831f076d 0xd3419b411f823e 0x227408f84ac944f 0x17945168769113e) (w 0x5f208fc6271136 0xe1c2964627869e 0x133451ac775113f 0xadc30c868f09ee))) (q (q (w 0x8ac0a7858f05a6 0x27bc216461982d6 0xd3c30c865093df 0x8f432b89ef0672) (w 0x1d4c0a587830e9e 0x32c309867f029e 0x179445e80ad019e 0x1da4516811f01fa)) (q (w 0x5b40b288dc81fb 0xdc4297852a82cb 0x18664748550847b 0x9aa46ec5fd03dd) (w 0x53c0be49ef8456 0x10741dd4a37869e 0x229c0b58612883b 0xb2c2c9875305aa))))) (q (q (q (q (w 0x21bc0a586510cea 0x4340398093146e 0x179443a874f120a 0x28b408f810f01fa) (w 0x154a07ec4ad0ed2 0x1a5c474852311aa 0x6a426688ef0bea 0x21d62b0857a8beb)) (q (w 0x17d2453c34d0855 0x1d4c5188a350456 0x1d3c31382cb0ca2 0x21bc0a7814b1216) (w 0x3fc0168a2d0f06 0x12b408f8101117a 0x3f62f2876901fa 0x40610482d50619))) (q (q (w 0x9f207ec0fd1139 0x10041f5411f90de 0x88c16b82b4895b 0x1ac06d42d785e6) (w 0xe84296406b8166 0x10c42442f38a52 0x1cec057871c8bcb 0x124426345f58f52)) (q (w 0x227648185908ed3 0x169c2f848d585aa 0x33c16548ef835e 0x28b60a481fa9207) (w 0x10dc47f4a318296 0x11bc20083ec946b 0x155c201887a88df 0x28de178861e90f7)))) (q (q (q (w 0xd4241fc83f0af9 0x134c2804a3986d6 0x28f619c85009477 0x19b251ac3d31469) (w 0x10041f44a3f90b2 0x1ebc1e187a89483 0x23f41644a438dca 0xf0c44d48fd836a)) (q (w 0x1d740038107026e 0x28dc08680471216 0xf0c3c44a4585de 0x41c09a81370dc2) (w 0xbbc51b890b0f0a 0x1b8651b810d148a 0x28dc37080910e9d 0xf0c3f146e185da))) (q (q (w 0x1c1e1875c8f0b 0x291e09b810a948b 0x226c51485211489 0x2440fe8211148e) (w 0x16b2522ca37117e 0x19fc05387d5085e 0x32400c892500e2 0xcac190832f1176)) (q (w 0x53c0aa877f0ea6 0xa1c522804701fe 0xa9c15186e105d6 0x28dc45f8091054a) (w 0x1d2a00cc2ef0c26 0xa94151801902be 0x6651b88bf0122 0x1d4a038c15f0295)))))) (q (q (q (q (q (w 0x6d430940a785d6 0xbbc03880a701ff 0x6445f82a50546 0x16b645e814a8033) (w 0x22fa370c047000d 0x1e0c45f474b812e 0xe2a3a5c74b148b 0x1b8a1c5c47b1246)) (q (w 0x24140a54a4985da 0xf0c3e24a4b819e 0x293e1778612949b 0xec2528c0cf0591) (w 0x1c82323c58f0c8e 0x1f92529c4830922 0x158437a47e58ac2 0x295e2c7883e94ab))) (q (q (w 0x1e7a32fc65f13b9 0x140c27e4a59899a 0x283e0dd8a0e94b7 0x1e1640587850de5) (w 0x129252ec2ed0f31 0x1e3252fc3310666 0x1844bc478d94a6 0xdd42354979848a)) (q (w 0x2986066847694a7 0x1cf2531c35312d9 0xda441c4a658906 0x144c27e436f86de) (w 0x13f40cc81fe8a27 0x165c39f4a6782ee 0x29ae30085a294d3 0x1de2536c1e502f9)))) (q (q (q (w 0x1b42537c12b051e 0x279242cc4cd10b2 0x1e1c3c44a7187a6 0x1e9421f86fe8f0f) (w 0x1bf421f877e8f13 0x29d63c1876094e7 0x154a120c24104f9 0x276e1e989dd13b6)) (q (w 0x6660cc819303fd 0xe36198838d0771 0xdd42668a3f08d9 0x283c3e6458f8b1e) (w 0x19441e9833d0b1e 0x1d3c492817b0faa 0xbb419085210f76 0x29140a4814f0ec2))) (q (q (w 0x58405680cf1176 0x1d7251fc10d0fab 0x1cfa522c1490a42 0x21b643686db025a) (w 0x136253bc0430f29 0xc840a444d98646 0x29ee024861e94f3 0x27724aec4b512b9)) (q (w 0x12cc05849dd8962 0x219e25a88668163 0x272a4d3c4b9134d 0x12bc50849cb8972) (w 0x24ce45189329423 0x241a467c8cf12c1 0x138435749078632 0xc5e18b837c8d5f))))) (q (q (q (q (w 0x4021bec4b30da5 0x50c477410185de 0x1c4e19887128da7 0x27923aac4b30ea9) (w 0xbac4c648ef8962 0x235617588d492c3 0x9d20b2c14102c9 0xbb4537427589ba)) (q (w 0x12e625c8758931b 0x1aea3acc8a31339 0xe2429346bb8976 0x27960af886e933b) (w 0x277a17bc2f710cd 0xbec4e548678962 0x24b6259892c9397 0x29c2398c4b70e61))) (q (q (w 0x13a42ab49df8962 0xb447244e98806 0x29c623e847694df 0x284a53ec4cd09e5) (w 0xf0c38e44f989f2 0xcf427a4a7f8db2 0x28d62418a349503 0x20a2541c3530855)) (q (w 0x14521c6ca0d071a 0x1f9a414c4fd06d6 0x15843394a858786 0x2a1e04881068ce7) (w 0x47a544c1bd0a51 0x11c4384a8b8292 0x14a4179853e90e3 0x28e651c8500951b)))) (q (q (q (w 0x2a3e3b08a251179 0x148a548c5610fe9 0xe8429e4a9386ea 0x28d651a86568a7b) (w 0x21ea54ac09504fd 0xf4c2a64a978476 0x2a6e250844e9533 0x279254ec5610cad)) (q (w 0x57c0a44a9f846e 0x2a8e2b087a49543 0x26f23c4c7890f2d 0x6ec51647979232) (w 0xc7c19689949233 0x1e42d449958646 0x2a960668478937b 0x2a7a553c21903f9))) (q (q (w 0xb2616582c905ca 0x10b445e83691229 0xf345384369884e 0x1b0636089c4922b) (w 0x9b22a8c9150aa1 0x19341d84a718456 0x5ac3ca4aa9908a 0xdd43fc4aab8fbe)) (q (w 0x27c43804aad8fb6 0x1a4f8c0fd0f5e 0x27ba091c67f0246 0x23742c849ef85d6) (w 0x248c1b4847691bb 0xe5c317436987ce 0x2ac6046826e955f 0x7cc0f7801f1441))))))) (q (q (q (q (q (q (w 0x185e17586169567 0x14fa1c2c3850a55 0x93c0a843a5874a 0x1f6a127c4e1030a) (w 0xbf430f453f8086 0x1de61488778956b 0xc8c190832f119d 0x2ae611d8558956f)) (q (w 0x39a55dc047154d 0x73c2c44abd88fa 0x2b062468636957f 0x18e23b5c2dd0ed5) (w 0x47a561c48f091a 0x123c560411f82f6 0x2b161b085789583 0x5c2563c47d0991))) (q (q (w 0x18411a41718026 0x2b2e1438a8a9593 0x422535ca6b0461 0x23ec28f4acd808e) (w 0x284e5098544959f 0x27a24abc9570c45 0x28fa4f4c17b050e 0x2ec2cd4ad183f2)) (q (w 0x144e0bb851295a7 0x21e22eec5dd12dd 0x14aa257c4af0236 0xe121c1c5370706) (w 0x2b408643858a6e 0x157420183e88a57 0x14de044859a8807 0x142a43cc2eb1201)))) (q (q (q (w 0x240627984f706ba 0x168c4b7c0b715a5 0x14de041853695a7 0x69c0b481630d89) (w 0x6a444e4ad58342 0xb43bd489d85d6 0x2b5e2f184ce8ef7 0x153a56cc6210611)) (q (w 0x1a1c0a884cf0aca 0xf401b85a695b7 0x7be0d081ee95bb 0x27fa56fc87b04fd) (w 0xdd44ae4ae19582 0xad403289cc95c7 0x14a4e6c2eb0572 0x13342a94ae58052))) (q (q (w 0x25660cd895895cf 0x13344a386970a45 0x2bae34a890095d3 0x27fa576c04305ed) (w 0x2445234aef95ba 0x1c561488714948f 0x8d2542c4371509 0x120c40146df8dbe)) (q (w 0x2a1654284c695e3 0xb1c16581d505d1 0x16842e280c695e7 0x18dc1cc858c818f) (w 0x7d257ac28913fe 0x1b7a2eac0f90baa 0xc3a36fc14500ca 0xb8438e4af7841a))))) (q (q (q (q (w 0x2bee14485a295f3 0x2a1426384370ded 0x2a142488a7e950b 0x261e241898694ff) (w 0x1bfa53bca770e69 0x31a1cdc8ed0736 0x10c07c46ff8ec6 0x7fa03ec07d150b)) (q (w 0x11a210ac21502ea 0x22b257ec66f081e 0x2bf442d48ad82d6 0x1b8a57ec853108a) (w 0xc2c10486f70522 0xeac34c4aff861a 0x2bf605f8afc9603 0xbda120c1790481))) (q (q (w 0x258436185b103d2 0x2c0e05f82d5108a 0x2c1627084dd0af1 0xc3c0b082870505) (w 0x2343cc4b0783e6 0x2e431747e98fd2 0x162c1cc89429613 0xc7427d49438b0e)) (q (w 0x86c5724b0b8646 0x19a41c8846a95cb 0x2b0a586c481128e 0x2fc3c74b0f8ed6) (w 0x2c4e01580e29623 0x2c56191831d02f9 0x5ca58bc3c11585 0x9c258cc9f90bce)))) (q (q (q (w 0xbc4581460d8c1a 0x6e429c81e29607 0x35407340298052 0x14e6115861683c7) (w 0x30e2d085c50185 0x15fa2e2c16b1501 0x13da540c291086e 0x1c543964b1b867a)) (q (w 0x1e5414887e68e2b 0x1d3c148877e963b 0x230e17788c2963f 0x1ddc40987cf10ad) (w 0xb9c0ee80e28f9f 0xcf4266868a83bb 0x215e11082708d17 0x11b2058c4850161))) (q (q (w 0x1c21bdc0bd06f6 0x5ac53e4b2183a6 0x2c964f284029647 0x2c9e3dc81a91041) (w 0x20843968a151005 0x2bc17a4a158f72 0x2ca63dc872d0e92 0x2cae3d480430e6d)) (q (w 0x2cb608d812b0df5 0x25d2597c14f1649 0x131a4bac98b03b2 0x162a416c4bd105a) (w 0x1ba598c7f71522 0x38607080e70812 0x902204cb291041 0x139427d424182b6)))))) (q (q (q (q (q (w 0x236e42688da89cb 0x10c59580bf0fb1 0x2ad655a80f901ea 0x1fca594c14b0a59) (w 0x24223f9c70b0872 0x197c3b24b3385d6 0x2cd60398657144a 0x187a0f0c1e10749)) (q (w 0x40c30f43a5809a 0x2ce604986fc966f 0x93a59dc0910df9 0xbac15b424f8282) (w 0xae617582b8856f 0x21aa15ac2eb0569 0x12d41bd486b85d6 0x12d6196871286f7))) (q (q (w 0xa2389c2ef11a5 0x137c34f40298436 0x177626f85dc8d3f 0x1f2469c14515a9) (w 0x1f0437f407d896e 0x1bfe17c88ac896f 0xaea2ffc9050bfd 0xbb43bc42bb85d6)) (q (w 0x1b160a286c48ef3 0x1b0a25dc4bb0bc9 0x12a432f45e585d6 0x183617c860c8cbf) (w 0x2aa20e6c2eb0399 0x12ac53f46c38966 0x1f0626985548957 0x29c2456c2fb1561)))) (q (q (q (w 0xbec4b14a7185d6 0xa6172802892c7 0x1f2259c4b314a5 0x12c44ed407d85fa) (w 0x12be17884ae8963 0x932254c4a9130d 0xbf425d424d824a 0x1c339877e8977)) (q (w 0x1f92339c6570cfe 0x261e52b8a550786 0xfac20083351335 0x219c3de499b8716) (w 0x260a3e9c3150fa6 0x260e06789050296 0x14620e9c1d3037d 0x1ff228cc66911d2))) (q (q (w 0x276e20c89dd067a 0x20a2529c1df1519 0x10dc3d74a5582f6 0x144ea47ab8f56) (w 0x5ec465811e93ab 0xc74197895e823f 0xb6c05782b694af 0x2aa62fe886a94ff)) (q (w 0x5ca4b2c42f12c9 0x176c43985e90006 0x1eac3dc4003828a 0x21ce0da80708bb7) (w 0x295e195832114ad 0x1bf2546c14b1519 0x27143864ab1853e 0x1b8217fc29f05fe))))) (q (q (q (q (w 0x4ac37e470d825a 0x244386810a95ab 0x25453a4b3d821e 0x187a5a0c761167f) (w 0x2a5c5454b438236 0x24ea5a2cab7029e 0x12f42cc4b47808e 0x1d2c21b87609693)) (q (w 0x2d3604a87609697 0x19fa5a7c0910c3d 0x2d3c0834b518192 0x1d825a9c6fd0c3e) (w 0x2d562178437084e 0x1bf25abca250f05 0x2d3c37e4b59969a 0x2cfe59f86fc969f))) (q (q (w 0x54c0ab809f0551 0x102c52b8b3f1516 0x49408d8710813f 0x2d6e08d873a967f) (w 0x2d4a5aec11b0e85 0x43c08d8b538256 0x2cf659e8ad496bf 0x1c4a5b0c12f150d)) (q (w 0x2a0a36ac2ef0daa 0x28741f6833307fe 0x2d8e19c87569507 0x2d960a281470aa5) (w 0x153c1ec839913d5 0x2a4416e85190d9a 0x1b3c35489471662 0x1fb43de884d0d7e)))) (q (q (q (w 0x1fc424184cd0fea 0x110422287ef0fea 0x98428cc909086e 0x2b9e1e98ae693d7) (w 0x12f404f82ab13d5 0x120c4a149eb949e 0x11143de87ed1522 0x1afc48484370882)) (q (w 0x293c4f58517109a 0x19ca4f5c4bd013e 0x434023867f05c2 0xbc43c6861f166a) (w 0xbfc4c34673897a 0x43446088b5008e 0x187c2638b350cf2 0x19cc5b0848305e2))) (q (q (w 0x187c5a582f10c3e 0x28da17fc9eb05e2 0x1d2c51b46739696 0x14b418f886e9183) (w 0x14624c3c1bb0596 0xaac26b898705fe 0x12f404f89eb04c2 0x2bda17fc765168a)) (q (w 0x27c3b04519853a 0x13a257bc43713d7 0x2cc60a7815710de 0x10dc17f8b330ea5) (w 0xbfe25e809f0ec2 0x15e42c481cf04e9 0x158416a896113ea 0x1afc3598621091a))))))))) (q (q (q (q (q (q (q (q (w 0xbac4298397109a 0x85c0ba81fa9667 0x85e17f876482eb 0x187a17fc90513c5) (w 0x260e10b82f11306 0x15e42c4850313a5 0x1acc35f8203153a 0xb345a4884d0d92)) (q (w 0x260c10b890513c6 0x1ccc3a587869307 0x1b22399c4bd05de 0x27d4166858b15c2) (w 0x1d7c3de87ed1522 0x1884222843705fe 0x184c04f884d0d7e 0x260c10b84bd0e66))) (q (q (w 0x11f43e489ae85ff 0x2a443f886c1099a 0x19cc04f87ef0fea 0x241425e89e3059a) (w 0x19ce4c18437042e 0x135c339898705fd 0x2d5404a86fc85ff 0x19ce21b87610892)) (q (w 0x1dac2d58abf0d91 0x26bc0a3831b1586 0x2c1423b8361079a 0x11f414c829d0af2) (w 0x214c49486b30d7e 0x29c32b8561109a 0x12f457b821705fe 0x53c4378ade85ff)))) (q (q (q (w 0x2114331841700e6 0x2d143b080a7120a 0xf341f38761086e 0xc6e10b82ff08ee) (w 0x10dc3b083e70ce5 0x11f410b82ff10a6 0x2d1405342178636 0x1d8210bc2ff042e)) (q (w 0x27c0568765146a 0x1b0204fc217097a 0x195c170849105e2 0x334067867f0c3e) (w 0x194409f8b3285ff 0xbfc3a986570626 0x19ce14384ae8637 0x187c140873385aa))) (q (q (w 0x2d6443781490ea6 0x11243b08a5716ae 0x27c17f831b086e 0x2ca204fc217097a) (w 0x2adc59842179146 0x3ac5a9409f813e 0x2d7c04f4281821e 0xc6e0928b5085ff)) (q (w 0xdc41ba89bf0ee9 0x29ec3ae833d0762 0x1b44085864b005a 0x4b40958007169e) (w 0x53c4f586510eca 0x12f4075831b0f02 0x2d0c04f475f821e 0xbfe04f82ff0ebe))))) (q (q (q (q (w 0x32c3afc1250cfd 0x27c17f8b430502 0xbfe2668a928503 0x2d0a3c0c04b154d) (w 0x27e140809f167a 0x4cc08542818efe 0x1ef61ff83ea8f0f 0x21ca382c1150e09)) (q (w 0x1f260ff8201032a 0x1fbe190831d0845 0x2a2c14280910551 0x55c0a9814910de) (w 0x1fd62cb86748fe3 0x13944ec40fd81fa 0x5240a78a3289cb 0x9064ac824090e7))) (q (q (w 0x1fba4acc7ef10e5 0x48436b498388a2 0xcd41f2893293a7 0x47409386d887cb) (w 0x274e4e986f893b3 0x20a24f1c1551519 0x27ae0a7814902a6 0x1a4f1c14f13c5)) (q (w 0x295e37e8a35824e 0x209641287ef144d 0x289e1918321142d 0x1b624e9c9d913a5) (w 0x1f6a4ecc1190222 0x46c4044a7b96b6 0x26a617589a8951b 0x1d12548c11b0e79)))) (q (q (q (w 0x45437c4a9d951a 0x20045718746957f 0x258607e896095bf 0x2cc2570c12b1135) (w 0x22d44c94ae38b26 0x3f44a38853095e 0x5ac2fc81f49327 0x2a443fc45f981fa)) (q (w 0x2b8e57186749523 0x2bde149816704dd 0x1a55fc111157d 0x2b7c40f4b29806a) (w 0x1c8c088873e95bf 0x8640ff4b33967e 0x2cf614c85a2966b 0xcbc55b89830945))) (q (q (w 0x1c42251cae3065a 0x260e55f86fb023a 0x2aea55fc5971001 0x21bc35e4ae38296) (w 0x2d162208906967f 0xb125a4c0c911ad 0x41a5a5c86f0296 0x3f404f4b4f9672)) (q (w 0x10042028954813f 0x2d4e1018a2c880b 0x2d5640d816b0f45 0x2d5e38881210db5) (w 0xc3a49dc0931275 0x18c434e4b5396a6 0x203408d87488c63 0x24ae07e892a8d3b)))))) (q (q (q (q (q (w 0x298a4ecc9d916ad 0x1f9a531c4a3080a 0x2a6c4cc47e58fca 0x3f441f499993fa) (w 0xa1c11086b4907f 0x1ad60bd8a23050a 0x3e207ac0fd01e9 0x3f420940f981fa)) (q (w 0x131e07e84c68827 0x3ea07bc0fd01ed 0x3f423540fb81fa 0x11a607e846888d7) (w 0x1062233c0fd08cd 0x3f420d441981fa 0x105e07e84168837 0x1052236c0fd08d9))) (q (q (w 0x3f41d8441581fa 0x212607e88488763 0x16d2415c0fd1055 0x3f442945b581fa) (w 0x249e07e892690a7 0x254a494c0fd1251 0x3f4426495381fa 0x213e07e884e909b)) (q (w 0x1b3a2c8c0fd0b21 0x3f44a346cf81fa 0x211607e8844928f 0xaea368c0fd0da1) (w 0x3f41ef42bb81fa 0x216e07e885a87bf 0x116a425c0fd1095 0x3f44e0445b81fa)))) (q (q (q (w 0x235607e88d49383 0x26ba42cc0fd10b1 0x3f44c649af81fa 0x73607e81cc931b) (w 0x1b02366c0fd0d99 0x3f430b46c181fa 0x1de607e87788c2f 0x1b2244ec0fd1139)) (q (w 0x3f457446c981fa 0x237607e88dc95d3 0x1bfa57ec0fd15f9 0x3f412646ff81fa) (w 0x2c3607e8b0c849b 0x20b22f2c0fd0bc9 0x3f4581482d81fa 0x220e07e88829607))) (q (q (w 0x175229cc0fd0a71 0x3f44ed45d581fa 0x1da607e876893b7 0x2ad246dc0fd11b5) (w 0x3f44a44ab581fa 0x1b5607e86d49293 0x2a12423c0fd108d 0x3f44494a8581fa)) (q (w 0x3f607e82809127 0x298a140c66f1089 0x198c20c4495892a 0x2d5e0b5860c94c7) (w 0x15c64db85711649 0x18e24ccc4991331 0x26a2221c443088e 0x1362223c2f7104e))))) (q (q (q (q (w 0x8440fd8a39036e 0x26de05780f68423 0xb22592c0750b51 0x19c31742c9819a) (w 0x16c3174b5987e6 0x614510405b87f6 0x7c402f80230026 0x17f407c80f703e6)) (q (w 0x672125c24b0bb2 0x6760bc8511054a 0xa960648131020d 0x18ac187824b0619) (w 0x18ac2fe8b068497 0xa24167830887f7 0x6840d385a702a2 0x7cc0f8816302d2))) (q (q (w 0xc26176862b0bfa 0x3ec288c5b11089 0x2c1e45a89469443 0x1b2256cc84d15b1) (w 0x6a415d4b5b8406 0x2d9e334846c96bf 0x281a5b4c1490505 0x9245354b6b8376)) (q (w 0x29ae17585530a9a 0x24aa5b6c17b0a01 0x198c4334b6f87a6 0x2dce1e9846c96e3) (w 0xe225bac4cd1041 0x8ac3db4b77873e 0x14362868b0a96f3 0x7460e881c90571)))) (q (q (q (w 0x1cc43aa802d0a55 0x1cc608a807c8a57 0x256a3aac7ef0f7d 0x21344c2495b9616) (w 0x2dee1e98468930b 0x1b525bec3d30835 0x6ec5a94b7f824e 0x2e0e331841a9703)) (q (w 0x193407d84110761 0x186630c89468823 0xdec5844b8587a6 0x19a4244848708da) (w 0x251c496833f0676 0x26ba1bdc3750d76 0x148a584c4e109b6 0xdea5c3c143028e))) (q (q (w 0xf4c35d8b09062a 0xdd44a38697170e 0x3ec1d7841a862b 0x21a42c8437b88da) (w 0x125e24b86d090d3 0x131a584c4a11625 0x209c07a4b138906 0x20c641880f69713)) (q (w 0x2e2e0ad815d043d 0x7ea5c6c8fb0da1 0x91c2d24b8f82fe 0x1a460c586909723) (w 0x11b224bc375092d 0x1e841e98b9386ea 0x16325cac7990f2a 0xe7c1da4b07960e))))))) (q (q (q (q (q (q (w 0x10c421a8638873f 0x298e5318844972f 0xb545834b99867a 0x2e6e2b086cc960f) (w 0x14aa5cec3cf0825 0x2e24185452b86ea 0x2e7e51b89469713 0x148a5d0c6631089)) (q (w 0x1fa439e4b8d971a 0x1ee23f4c8670832 0x54c10f4ba38522 0xe742ee4ba582aa) (w 0x153a5d4c589174f 0x8ac15d4bab8ac2 0x29c430489a8975b 0xb4456980f68c13))) (q (q (w 0x17640448289051a 0x164442489850d92 0xadc16785a294e3 0x2bea569c0f30a6e) (w 0x2b4c42d895312de 0x2b4e2c885b30d8a 0x2b4a57dc1cf174d 0xb441468039007e)) (q (w 0x1884186830f14e2 0xbec30f4a71909a 0x7f40c7886085f7 0x43c085418f8376) (w 0x2e9e02183b095a7 0x2ebe151823704fd 0x5d40fd821313c9 0xedc3dd4175846e)))) (q (q (q (w 0xede2c98674846f 0x2cb438481150e7d 0x2336466880693cb 0x22a44298915082d) (w 0xcf45be49158d9e 0x2df61778844965b 0x1cfa3f9c7f31015 0xd3c3b04a6594ca)) (q (w 0x2ece42184c69763 0x1eea5dac51105ed 0x120c57e4bb791b2 0x64412d807095fb) (w 0x2eee28687d09773 0xbee07582fb1441 0x187a510c0810831 0x2ef63ae8a4f1456))) (q (q (w 0x2ef65de80eb146d 0x1cea5dfc3cd0825 0x7545dc47058e0a 0xc844924bb9923e) (w 0x26d25e0c14b029e 0x8ec13f82851772 0x2ee621b84c6936b 0x2a125e1c33d177d)) (q (w 0x8740ce4a8585fa 0x87609e8b08833b 0x2ef24dbc2eb136d 0x191c5de4b098786) (w 0x24ee49d87608c8f 0xd524aac7ef12a9 0x1f5451b435591b2 0xbf617e85d48fab))))) (q (q (q (q (w 0x211a2eac0eb1569 0xccc202484785d6 0x57e0af8a28880b 0x1a422f7c1430bdd) (w 0xbac583469189ba 0x163e2c78bbc956b 0x2d621c6c04d0719 0xbbc57f43198632)) (q (w 0x1fa620587e895ff 0x1ad224ac7ef0929 0xbc412546b585d6 0xfee17783fa8497) (w 0x27a57ac30115e9 0xbe42fc409f8aea 0x1016197840485f3 0x1b2a178c2f11325))) (q (q (w 0x10dc41f45758196 0x1b2e14887348bf3 0x2ee241fc2050d21 0xb4462488b9116) (w 0xb6616c8a189327 0x2866236854b1525 0x11b423380ad1579 0x1da63b4867e957b)) (q (w 0x2c1e383807b0f31 0x3925acc29112a5 0x2fc3d441dd83ba 0x2e4a5e2c73b0fb2) (w 0x91436f4b93817e 0x19c1f88906848b 0x43c0738b3287e3 0x2f1e3658748920f)))) (q (q (q (w 0x208a5d1cba30f1d 0x26a25e4c7a30522 0x14fc39f4bcb8522 0x2a4c34d83b08a7f) (w 0x1d1c02187e28d37 0xb541708716979b 0x2f4616a82f0979f 0x104a5e9c4830fb1)) (q (w 0xac0734413867a 0x11e4256847a97ab 0x2f5e1c88316895b 0x21825ecc02d05f1) (w 0x131420c4a45948a 0x2f7601683b097b7 0xf9c437814f0ab9 0x24fe097893e97bf))) (q (q (w 0x131a3c5c78b0d91 0x73c2d14b17962e 0xc2c0c4858d13ee 0x7142f74be1861a) (w 0x17be15b82b50046 0x124a06ec35f01b9 0x18442c84be3873a 0x2f9e437894e97cb)) (q (w 0x23d44104be98c26 0xa0425948f58f42 0x1c76169871c97d7 0x1c6a208c5b10821) (w 0x6a42f24bed8222 0x2fc61cb846697df 0x2d62588cb110f31 0x15743a78221011a)))))) (q (q (q (q (q (w 0x1efc39c87d7124a 0x2d6651b83230642 0x2e7c5be841116cd 0x10460218a3706ea) (w 0x2d4169c2d30bc9 0x203409686f696cf 0xc8c18f852c97e7 0x2e065c08bf58376)) (q (w 0x12aa5fbc3a90f09 0x28dc3a586ed0b26 0x157c55c86f48957 0x119c2c583cd07a6) (w 0x19dc33c8891116a 0x48c2558bf68cf3 0x19e406b83a9097a 0x1b9451b874b0dda))) (q (q (w 0x122c1708a4905d6 0x165c37944ab86ea 0x168a255c4ab0de2 0xa2414689f903de) (w 0x69c01d82f883df 0xe441cc851c8cf3 0x6340c284f28ddb 0x6362cb886c830b)) (q (w 0x11361f1844d084d 0x1bce38788ed12d5 0x23743108263105d 0xb540d4884d113a) (w 0x292608e872284c7 0x2ae63da84cd0f65 0x16a52cca590f41 0x185415c4bf786c6)))) (q (q (q (w 0x185634a850a8573 0x6ca5fcc64d0761 0x144407b4bfb8be2 0x2f6e0468bda8a23) (w 0x2a4c01183410c5d 0x1bb41ac83d907a2 0x24b426684b30762 0x1b4447d864b06ea)) (q (w 0x1792317c8450cde 0x1392469c61711a6 0xcda272c4fb0b06 0x39a19bc40706de) (w 0xc412540e784be 0x1ef423b40318412 0x1fb212fc4990992 0x136c3fd88151532))) (q (q (w 0x20ac390436f89c2 0x4543a4440796e6 0xc42c844fb8e1e 0x26a441385728063) (w 0x1c8611d84028b07 0x14b23decbb70295 0x44433f47ed829e 0x214c2bb84a8902b)) (q (w 0x150c27e457790d2 0x13f40cd88289533 0x20a65d883ba8337 0x1a529ca530a51) (w 0x1a72094cb390252 0x133c4d74bb18b2e 0x169c46f86870ace 0x28e22b3c37706ea))))) (q (q (q (q (w 0x230451c4bfd82f6 0x184c5de83a902f6 0xbb43a7814f05de 0x1fc1bb80c297ff) (w 0x197c44988ff00ee 0x1b74373843907a6 0xbac58486f50dae 0x120c51b80eb177a)) (q (w 0x2d843a580d70ec2 0x26d4083810f054a 0x226c51b80a70192 0x29c06481070266) (w 0x2f74505407f946e 0x120c330889b0c96 0xdd41e989df0836 0x1c8419e87750cae))) (q (q (w 0x1cc0a78a25141e 0x1d2c5de83a900fe 0x1fe2308a37014e 0x1942061cad10595) (w 0x1fe5ff88bf00fe 0x191e3238a6f11dd 0x29ac0c2820d0621 0x1a3c35484ab00d6)) (q (w 0x19ac55d862b0b9a 0x67c0e486710cda 0x116c23385b50cea 0xb8424582ed146e) (w 0x2ef41ba84cd023a 0xc4609c8acc80d7 0x61a22dc137150d 0x18dc32486930d1a)))) (q (q (q (w 0xb421e843f0762 0x1224266810d0a56 0xcf41e98647090e 0x61e51b8bbd06ea) (w 0x1aa21ec7d50509 0x1c843ba865707a6 0x2cec09f84e3141e 0x1184328814f144a)) (q (w 0x1d2c5ff8bbd0752 0x1ae03f867f146e 0xdd4355866f08cd 0x195c3ba8ae707a6) (w 0x12ae11086510ec2 0x96c13d81f90219 0x283c25582cb15e6 0xea423089b509ae))) (q (q (w 0x9ee51b874b177a 0x246c50784ab0879 0x118413d87d5029e 0x1fc5ff8bbd0752) (w 0x122c0358a370e96 0x1e3422d86f884f7 0x28dc2308647030e 0xf4c19e87190e4a)) (q (w 0x283c3948bbd06ea 0x11844da84d70e56 0x28dc3a5871f0752 0x9ec5a88bbd0e4e) (w 0x1fc5ff8a3700d6 0x1ae05382ed0e9e 0x41a03fc5970f5d 0x1ac52740d381a6)))))))) (q (q (q (q (q (q (q (w 0x51c549877280d7 0x2fac3ed41878286 0xf0c406427b9012 0x3d4017896e88b7) (w 0x235a017c2eb01f2 0x11fc4a044ab8196 0x14ae1df844310a6 0x16d6103829b1309)) (q (w 0x11b2055c0df0155 0x19bc05c885b00c6 0x1a442bd40df908a 0x21a42e580dc8b9b) (w 0x37624888451292 0x26da323c28f10d1 0x197e53f8649912e 0x1792330c43f1441))) (q (q (w 0x2141bd467185aa 0x94c458437b87aa 0x110e592844287ab 0x1aae3b5829110d1) (w 0x214a36ec3610d21 0x54456086370882 0x146410583c7078a 0x1b9e426862113ea)) (q (w 0xeea37ac17b013d 0x254a27cc1ff09f2 0xabe42d8869055e 0x47a38cc0bf01f5) (w 0xb6c30b471f850e 0x1c9651d865685b7 0x1c9e23f84811171 0x1ca610282070bb9)))) (q (q (q (w 0x65e1dd802b032d 0x8ac4f781e70569 0x224e2978ab48e57 0x1f9a44bca1f0cad) (w 0x12b2458c6f70066 0x10fc40148ef819e 0x106420d83d30e0e 0x15762ae8656887f)) (q (w 0x2552383c6c50569 0xc84195891b88a2 0x1c6602187189283 0x14744968585135d) (w 0xdd403586d111f6 0x208c2cb845a8b0b 0x11c37b804d0fce 0x116e08c8848809b))) (q (q (w 0x185c49586bf115d 0xeac23548af909a 0x26d640a861e92ab 0x1ea2288c0430a21) (w 0x26de28887d91606 0x1cda4efc4c31569 0x73c2ee4a0b905e 0x1b6c08a86d6943f)) (q (w 0x49c08c86fa8daf 0xb422346d78dae 0x5140a0860c888f 0x26543e6460d8286) (w 0xf4c2b089ae8db7 0x2fc16a82b68df7 0x2f41bb846c932b 0xdee05c837a86ef))))) (q (q (q (q (w 0x62411582890bdd 0x2886594875c8bdf 0x28ee39c80430f75 0x195a1f3c3e70cad) (w 0x155c32b42398472 0x15562aa86568aaf 0x195a2acc5590cad 0x134c32b455b8ab6)) (q (w 0x13662a384d889a7 0xfb211fc547047d 0xf8c32b43ed8a8e 0xfae2a383ea87c7) (w 0x195a1f7c54707dd 0x151c26b423b8476 0x2496492865689af 0x25b2467c8cf0cad))) (q (q (w 0x20e432b496d8a8e 0x1d662a387589073 0x11ba4d2c5471349 0x21ec32b446f8a8e) (w 0x29ae54b865690f7 0x195a274c4e90cad 0x2adc32b499f933e 0x285e50b865694df)) (q (w 0x195a1b4c3690cad 0x262c32b44038806 0x25d64ba86569317 0x1f4a3e0c7c10cad) (w 0x2cc432b47d38a8e 0x2a0e2a38a8294ff 0x195a120c5470481 0xf9432b44a38946)))) (q (q (q (w 0x2096412865687cb 0x1f92513ca270cad 0x247c32b47e58a8e 0x266e2a3899a923f) (w 0x195a543cb2f0cad 0x151c10845718ae2 0x2a5e5e086568423 0x12b24c0c5471301)) (q (w 0x2f7c32b44ad8a8e 0x2b365ac8656956f 0xdba19bc3370cad 0x151c12f436f8a8e) (w 0x1136226865684bf 0x266232bc7210cad 0x151c47747218a8e 0x1dd40d487528a8f))) (q (q (w 0x23be085802d03ea 0x28624ccc06b14b9 0x3241744a1986ea 0x21bc162815502ae) (w 0x40c45e4a5d8296 0x1fbc2a184e48207 0x40c0fe8a071616 0x96452e831d029e)) (q (w 0x139614789528207 0x254c33788fb1431 0x2ce414788450da2 0xb0445e855d00e6) (w 0x1d740568103033e 0x28ac50787751176 0x2974190814f019e 0x40e12c874f05da)))))) (q (q (q (q (q (w 0x1944147890f0a01 0x22f426680731672 0x67c0a58b8d063a 0x98408183751302) (w 0x1d74367888d029e 0x26022a1c2ed1456 0x40c2a187651496 0xf9c1c5454384c2)) (q (w 0x1cc2728b38921f 0x1396110886f117a 0xb2c2ae83210295 0xbb4081854309ca) (w 0x2fd45f344e5829e 0x40e08184e50eea 0x40c272c2590e9d 0x150e08e867e8207))) (q (q (w 0x286636884cd159d 0x292e3fc84371005 0x2d7a52ec22b12a5 0xfc07d4acf8456) (w 0x27145f1858881f7 0x2e844ee4ad18ac2 0x2c261ff83ea95e7 0x3dc592c02116e5)) (q (w 0xd64393859b017a 0x2bcc042808b10a6 0x2ca6422866f0b62 0x65422c80ab0991) (w 0x5c02880550056 0x2ae110855880a3 0x1512597c24913a9 0x12c1dc84f90a7a)))) (q (q (q (w 0x1c5c09287ae89f3 0x1c6c08e8702824b 0x5640da8b8e8a7b 0x2d4605a88029663) (w 0x20d614888350af5 0x9aa5a8cb510e59 0x1f120b8c26d02e2 0x44c33f4b599686)) (q (w 0x4ac52441139136 0x157c0554a498dfa 0x259e34989668157 0x259a5afc3d31381) (w 0x1e443ce8ac11546 0x95c11f47918f4a 0x226a12bc2c701ca 0x1fcc429470d8e1a))) (q (q (w 0x200c14a89288fe7 0x1d3a040c08115e6 0x136214ac15711f2 0x4b444d496790c2) (w 0x53c51c4b8f800e 0x175e2eb87129743 0x2d7a1fdc07307f5 0x11fc3e9836f138e)) (q (w 0x1aa41e183c7078a 0x2df436788530cc6 0x1e343f9880a88ff 0x1fce578880c8fa7) (w 0x2dcc3ba83750eb9 0xa044e3c0ad1176 0x2f06148830a8503 0x4325c1cb831089))))) (q (q (q (q (w 0x2e1251fca3f0502 0xa044cd87650ac2 0x2f8e5158ba097bf 0xa04161822117bd) (w 0x24665fa89188587 0xb0c0268bbb0291 0x7e452889991232 0x1360bd876103ee)) (q (w 0x280a161cbf51459 0x240c4cc82c30502 0x1d84550804d04aa 0x5dc0bd81f903ee) (w 0x21a2026ca2b17c6 0xe2c0878999052a 0x7f415f8a790212 0x7de16681ff11ee))) (q (q (w 0xa020fec29515b1 0x7f212aca2917ea 0x22fc16681f70406 0x2d6c0ff41f79456) (w 0x43c0fb815f02ee 0x28ac16682550212 0x13f20fbc8bf0ec2 0x63c0bb819909b2)) (q (w 0x2544434417782be 0x66645f82950502 0x7f626786310a69 0xafe5fa814910c1) (w 0x1d84515819902ed 0x2f941374177857e 0xa5403981610e9e 0xafc45f8761147e)))) (q (q (q (w 0x226c21b89288333 0x298a14ac77f052a 0xa543b042c3947a 0x28f421f4295917e) (w 0x1e244a982211272 0x1b3c454839b0586 0xa0408442c38ec2 0x1d8414a82c3026e)) (q (w 0xa5615f84d9117e 0x101c57c83751005 0x43c5ca88f50ef2 0x42c05680cf0192) (w 0x18ac4a38669021a 0x1cc14a42c38b22 0xafc45f87610586 0x6660cc81ff0406))) (q (q (w 0x5dc0cc8a6702bd 0x28ac0fb82bf09b2 0x28ac51c4177809a 0x215c3a7419989b2) (w 0x1f4a0fbc161058e 0x16541718785026a 0xa04367888d03ee 0x164c0878761117e)) (q (w 0xa0453c81090716 0x57c0cc8a3f00e6 0x22fc3b084d90a26 0x95450141999456) (w 0x6ec430818f1542 0x1d8445f81770332 0x2ff20bbc04d1456 0x1340bb817b12ce))))))) (q (q (q (q (q (q (w 0x184a0bbc6131456 0x222c5e041998206 0x956283857a83ef 0x2532140c2210aad) (w 0x114c4b4429580e6 0xb0e24c8a60857f 0x228a203c4990991 0x226a21fc0d10932)) (q (w 0xedc15444fd9686 0x254190815302ae 0x144e4e788488553 0xaa619082a91515) (w 0x1cc1d48bbd0a25 0x11c412f45138c3e 0x165427483b507de 0x21bc0ab88151136))) (q (q (w 0x144c087811b029e 0x97e154861f0642 0xaa61d48bbd1705 0xaa229ac41b0ec1) (w 0xce40398761079a 0x97e12f82a98842 0x10842894631813a 0x1a289c4fd0c62)) (q (w 0xb402583a508b6 0xeec03983a9177a 0x1d4a1d2c6310842 0xbec0d480ad0d7a) (w 0x21bc3a7865105f2 0xb443987750c3e 0x1cc1d286130776 0x18c4210825f0642)))) (q (q (q (w 0xe962cb89e284bf 0x97e190851304be 0xce45c1445b944a 0x154098867e8a27) (w 0x284101800701b2 0x131c187896b0e26 0x22ac31585c10cee 0x199c1d984150cca)) (q (w 0x2441e680730672 0x2ef4515861302a6 0x4ac22d84390752 0x2cec190886f123a) (w 0x1a06cc25f14f2 0x184c06c886516fe 0xc84437891d1456 0x36612f8a791676))) (q (q (w 0xce400385d70829 0x3641dc83b50092 0x28ac30983cd00e6 0x2474095845b0872) (w 0x29e459d832110de 0x3663fa889b04be 0x219430986d5000d 0x26c12f8421141a)) (q (w 0x164c1cd409b81b2 0x26e33a80d90136 0xe0619a838107d1 0x5540a98157150d) (w 0x24c190838707de 0x2e0a1f4c25f0136 0xf341d48bbd16c6 0x24c1c0876100e6))))) (q (q (q (q (w 0xe061f4825f0136 0x1d4c4358209000d 0x424481802d0092 0x7321f7ca2b0c26) (w 0x1d4c09a80070412 0x184c0a5890307de 0x1dd42c885fd08e2 0xfa4190886f1456)) (q (w 0x2ef412f809b0702 0x4bc1f741cd8752 0x16442fe81cd0cfe 0x11c40a5886f0eea) (w 0x2ef404d83e90702 0x26e12f83210752 0x1cc19c84210a69 0xaa41da41cd879a))) (q (q (w 0x1e34495409b8136 0xb2c3b280ad0192 0xd0c36242a99206 0x7140d381891706) (w 0x4a417c86ff0ec2 0x9c41dd8865005a 0x198c44681cd04de 0xaa43a988450d9e)) (q (w 0x1d3c1e6807302d6 0x226c43780d90136 0xc840a583130fea 0x97c515861309c6) (w 0x5f204dc3a9177a 0x1cc1d48bbd0a26 0x19443138761079a 0x53c12f8a2b0136)))) (q (q (q (w 0x5ac42c409b81b2 0x3663a786510eea 0x108a094c09b13cd 0xfb425141cd8136) (w 0xaa6350883a84bf 0x217a1a1c6a1089d 0x1a8422c43818d42 0xfb635089a087d3)) (q (w 0xda21f7c6a112e5 0x1a842ff43698d42 0x108e3508824882b 0x27f2227c6a11535) (w 0x1a8424a44598d42 0xcde350833688b7 0x142238c6a10e41 0x94c43d40518d42))) (q (q (w 0x147c2658556892b 0x14d632d89628a27 0xe5c0508bf70145 0x17fe13389848baf) (w 0x225a318c2d51781 0xcac0a4466590de 0x1c9441c81930a2a 0xe92333c5950b2e)) (q (w 0x24ca333c667063a 0x2f407b46a1894e 0x1d44de46bd8072 0x210c58940758626) (w 0x6c0ed821e8e27 0xcc40f2815303b7 0xcb42cb813d0056 0x56c5c5801a82a7)))))) (q (q (q (q (q (w 0x4f42cb815301d2 0xac19a833103ca 0x3a615180708037 0x57a068c0d108f1) (w 0x6ec0c788fd1406 0x54e18c8416827b 0x9c4456801d0489 0x176430886831396)) (q (w 0x454381418f8626 0x4b4374421f8e72 0x1f145a542458f8a 0x272c3c942a3859a) (w 0x1062390c73908f3 0x252c58943ad875a 0x91c2d547258906 0x254c43485b5040a))) (q (q (w 0x4ac147898d0a56 0xcdc453428f8626 0x1eda2dac8bd1142 0x18c63d188230c62) (w 0xcdc2da83e3084d 0x16b41794337917a 0x92a19bc4d3066e 0x7cc0a085ff0f3a)) (q (w 0x16bc2c884bb0086 0x14da1f1c3130da2 0x16b618985110046 0x261401e81eb031d) (w 0x23417788490b22 0x2e4008863e831f 0x216c5c18435003a 0xc4c1e98af31092)))) (q (q (q (w 0x13c41ad85788b6b 0x47c52745058a0a 0xea4067899a8c7f 0x1e160538a37177a) (w 0xe2c34583d30f85 0x88411d87750faa 0x1efc3e58bf502c2 0x2da4141827f0642)) (q (w 0x230431f8bbd0752 0x2cb2141c0a7149e 0x13343e184f7118e 0x1dd4492838b067a) (w 0x29e451286511516 0x28dc0398bbd0752 0x293c4a784d502c2 0x18fc1418279014e))) (q (q (w 0xf4c2c787cc84f3 0x2a2c5078925067a 0x53c53c8a250ca2 0x9e405680cf1176) (w 0x18fc5de83a902c2 0x28dc14180a7149e 0xb040ba867484f3 0x9e413e80a7149e)) (q (w 0x133425887c282eb 0x29cc19087cd0716 0x21bc5128651130e 0x1cc5278bbd0752) (w 0xedc51b82830122 0x18fc053899f09ae 0x5d413c827d0442 0x2cb432e89c68123))))) (q (q (q (q (w 0x53c45d88610cae 0xea40398277166e 0x2443a580eb177a 0x5d651b80a7019e) (w 0x3400f8077165d 0x2a4c20d8ae70a9a 0x23ec45486a90762 0x1334336866b0c96)) (q (w 0x1dd44e383d306ea 0xbac45d813f0dfa 0x28dc05382ed0752 0x283c1898bbd067a) (w 0x24400c83a909ae 0x13ac51b80a7019e 0x8ec21e4019977a 0x184c05381750032))) (q (q (w 0x2ff4328401985de 0x1d2c5de83a9029e 0x1d8400c8a4f146e 0x1d8200cca370e96) (w 0x29a00fca370e96 0xdd434d4077952e 0x133419e838b0eca 0x52c3ba86510642)) (q (w 0x7c00c8bbd0752 0x1d2c016804d033e 0x29c0dd81b5146e 0x96c053401f80ee) (w 0x7c3e480190122 0x7e5278091014e 0x1d2c4828be70f09 0x29c00f891f146e)))) (q (q (q (w 0x1d9200fca4f0032 0x28da00fc01f00d6 0x7c13b82730186 0x184c00c80a70122) (w 0x119a00cc8bf05de 0x157c2ab401f897e 0x11b400e8aae809b 0x10cc46f86c308ce)) (q (w 0x6418983d30876 0x51c58d876e80d7 0x14dc39340778282 0x214c2d883c10d7a) (w 0x24600c8313108a 0x4f2053c3130ee1 0x272c341802d015a 0x9b42e980f48187))) (q (q (w 0x6449741758032 0x9ce11582da8477 0x222418581891399 0x9de00c862b0b66) (w 0x169a13cc6950a11 0x258c138824f02de 0x9f600c8313011a 0x1d1a141c2d51139)) (q (w 0x9a420d42db8236 0x702175c01910b2 0xbb65b6817b0766 0x16bc4758aef11b9) (w 0xbbe00c83130da2 0x202a21ec019128d 0x6432344b18b2a 0x163e266881e8aaf)))))))))) (q (q (q (q (q (q (q (w 0x4122e9c0191099 0x214a31fc1350092 0x645b746478032 0x195e00c884e8c97) (w 0x7ca32ec7130d05 0x640f841f38032 0x7d600c81f483e3 0xc32187c019061d)) (q (w 0x6407a430d8032 0x3e600c80f881eb 0x9b207bc01901ed 0x64137426d8032) (w 0xc2e00c830a84df 0x9c2135c01904d5 0x6442442718032 0x19b600c882a8cd7))) (q (q (w 0x2292345c31310fd 0x6449b469b8032 0x1dc600c89288e97 0x254a3c2c0191211) (w 0x6435d47898032 0x164600c85908d77 0x2112367c0190d9d 0x6436847c98032)) (q (w 0x1f4e00c892c8da3 0x122d0c3130b41 0xc4c2d340058626 0x16a618985a88b4f) (w 0x12e600c83130971 0x18da194c3130651 0xc4c45c46378626 0x18e618986388fab)))) (q (q (q (w 0x166a2f0c3130bc1 0xc4c2cf459b8626 0x209600c885a8b3f 0x223a357c3130d5d) (w 0xc4c249482b8032 0xdf600c837c8927 0x27da41cc31313f5 0x644fa483b8032)) (q (w 0x211600c89e09087 0x1b4a424c31313e5 0xc4c0b246d38626 0x9d6189827482cb) (w 0x26ba426c01910b1 0xc4c34f484f8032 0x214e1898ac08d3f 0x2aca366c0190d99))) (q (q (w 0x27c242bc0190626 0x6436048598032 0x216e1898ac28d83 0x1b22361c0190d85) (w 0xc4c56e46c98032 0x14de189853690bf 0x25ba362c3130d89 0x6457448618626)) (q (w 0x21fe00c88dc90cb 0x2bd2254c0190951 0xc4c06348898626 0x222e1898942818f) (w 0x2c32126c0190499 0xc4c36f488f8032 0x225e00c88da8dbf 0x2d4a452c0191291))))) (q (q (q (q (w 0x6449548a78032 0x22fe00c8af69173 0x2612125c3130495 0xc4c18448c18032) (w 0x16e189805a8613 0x1462463c0191735 0x645cc45198032 0xc4c00c8a7091b7)) (q (w 0xc5600c831491bb 0x2e3246fc313172d 0x6424b48f58032 0x23de00c8914892f) (w 0x2bf2484c01914c5 0x6430c49158032 0x246600c8b808c33 0x21a23c5c0190f15))) (q (q (w 0x645da48698032 0x247e1898b16923b 0x7ba492c01917c1 0xc4c01841ef8032) (w 0xc4c46940318032 0x9ee00c827a91a7 0x18be00c83130c5d 0x14aa2bbc0190aed)) (q (w 0x1bca295c3130032 0x642b346f38032 0xc4c4ea45678626 0x98e00c82629253) (w 0x376189801901b9 0x37a017c313005d 0x644db40df8032 0x22be00c88ae9257)))) (q (q (q (w 0x1b9a38cc0190e31 0x1442373c3130032 0xc4c58745118032 0x1c1e1898706925b) (w 0x110a393c3130e4d 0x6415744438626 0x1bee00c86fa855f 0x1aaa1bdc01906f5)) (q (w 0x6406c46ab8032 0x11fe00c847e81b3 0x20d20fbc01903ed 0x645e048358032) (w 0x24ce1898ad0925f 0x297249bc0191705 0x6457949398032 0x3ee00c80fa9287))) (q (q (w 0x23aa4a3c0191431 0x6456c48eb8032 0x5c600c81709293 0x2ca2040c0190101) (w 0x23ba4a5c3130032 0xc4c2eb48ef8032 0x175e00c85fe8627 0x2e222ffc0190d79)) (q (w 0x6441846bd8032 0xa3e00c828e9063 0xf8a318c0190c61 0x642d643e38032) (w 0x253e00c8b848b5b 0x9ba00cc0190b69 0x2ac3c445b59592 0xc6c5a140ab8cae)))))) (q (q (q (q (q (w 0x97e12f8a408637 0xac618682b103e1 0x16c431585fd01ee 0x24da4a8cb7d0b22) (w 0x2f2c4104953879a 0x16424b3c7a10f6a 0x53c10b49698bfa 0x1c104830c842f)) (q (w 0x9440e58690861b 0x225c25788c10782 0x1f52128c11b0cae 0x9b4470822d0b36) (w 0x14740e486d291c3 0x184a0e4c3751526 0xd40f8451d8382 0x1a3c36840358412))) (q (q (w 0x2b428841f194fa 0x25be125859092d7 0xa442be854904d9 0xb7c14e85a292e7) (w 0x188442186c91182 0xde40d649858ba6 0xad401182b6835b 0x24240805a856b)) (q (w 0x28c05084c706c6 0x7430785bf0cfa 0x45c441826d02ea 0x2f4189405b80f6) (w 0x3d42b784c70012 0x16fc2d8867d0146 0x23fa004c07b022e 0x8d405e84810a92)))) (q (q (q (w 0x16ec300859b0652 0x1741fe806d0b72 0x28c05083670016 0x1b7a005c249022e) (w 0x3c240836111c2 0x3d42b784c7017a 0x16f42e085cf0d02 0x15fc13782490016)) (q (w 0x2435c860f0c3a 0x112408b807b00b6 0x2e2cd85a28013 0xe0202dc387042d) (w 0x1cda02ec32b063a 0x6ec0be406d8236 0x28e513814a8143 0x1cc046810d0e71))) (q (q (w 0x5d645e8760822f 0x22341388073022e 0x67c5d686cf015a 0x7e40b087530456) (w 0x53c0a5831d0a02 0x8d64df81c2822f 0x52c18f814f022e 0x3865b080e0822f)) (q (w 0x45c3c98b6d0469 0x52c18f831d029e 0x70c4ba81bc822f 0x53c08b80a316da) (w 0x45e0a5831f063a 0x226c374843908fd 0x4bc09981310dfa 0xc32098c10f0eca))))) (q (q (q (q (w 0x6f6087813905c2 0x1e340e1c7d3176d 0x13ac098867f037a 0x1d941e9826109ca) (w 0x188418f83211402 0x2db43098a8f0ba6 0x70a098c14f063a 0x6f63b2867f0916)) (q (w 0x4c40de80c901c1 0x2804547876507a6 0x3860ae831f0642 0x1404016816103e9) (w 0x4c65b68613077a 0x2af4381813b0dd1 0x70e1ba8731006a 0x16bc0e181310f75))) (q (q (w 0x1f2436885b10cde 0x2db4309831f07a6 0xbf20e1c14f063a 0xb40398b4d043e) (w 0x28cc35b805702c2 0x2db4309831f0642 0x25a40fa430d863a 0xc3451d88cb02c2)) (q (w 0x1dd430981c30ec2 0x187c0a7831d16da 0x1f0c44c84148387 0xaac18f832b0386) (w 0x24144b5875c8387 0x2db4309831f0262 0x1b442d7814f063a 0x1d941e981bc8263)))) (q (q (q (w 0x4c630f88150262 0x28ec17e80731179 0x1d84465830d02c2 0x187c0e188150262) (w 0x75c0ea877501c2 0x45c54b819f0372 0x52c18e8b6d0c26 0x150458540e1829e)) (q (w 0x6fc18f85270cea 0x52c0a7831d16da 0x11f432540e181c2 0x6d40c98aa08263) (w 0xc740be8b0b0a02 0x16542cb85148327 0xcac0c98b0b02b6 0x241445180cd094e))) (q (q (w 0x384196832f029e 0x15720dac14b022e 0x1cc13841bd8472 0x1d84446854b117a) (w 0xc543e986cf11ea 0x286c3ae8375037a 0x14043ba816103f2 0x67c050819302fa)) (q (w 0x52c18e8321029e 0x120c070874f022e 0x70e0da87651136 0x75619081bd0325) (w 0x22f43f784530131 0xc5411cc7610133 0x1dd40fc83bb0eba 0xc74050817d0a02))))))) (q (q (q (q (w 0x3840ea81b50eca 0x3ac0a7814b022e 0x40c0bb40a18386 0x64c0be815d03ca) (w 0x53c0ea80a10e72 0x38408b814b063a 0xb41d782368143 0x36426682f911ea)) (q (w 0xc7c18e819f0eea 0x284328874f0296 0x164c3eb40d98c26 0x226c24188c701c3) (w 0x28ec50087650b2e 0xc8417c802d1436 0x53c293852f0c26 0x1d3c06c8675063e))) (q (q (w 0x8d40508651033e 0x3660a7814b063e 0x1aec1ba85970db5 0x45e19e876507a6) (w 0xb0c4828bed12d5 0x45c5a0415d8642 0x1f40398a74822f 0x16c437e821f150a)) (q (w 0x187c0ae87c9022e 0x178432783ca80fb 0x10ec36180350722 0xcf41be85af0866) (w 0x1d943b086d10fae 0x1f450084e50b2a 0xc7c19084e3097a 0xedc3eb407d84c2)))) (q (q (w 0x1d7403e889b013e 0xc7c11a80d911b2 0x2843288613029e 0x192a03ec19f0296) (w 0x42c05681390f1a 0x24dc039810d054a 0x1d943b0833d07a6 0x28ec5108a0109ca)) (w 0x23643ae807d005a 0x53c11a80d904c2 0x184c0a5831f0642 0x3ec0a10ca2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,1805962143481282566),(3,1179664),(4,164713282907300581937537245383196120678425),(5,247603725516224686323537100806),(12,19109721485375612037220243545558081558),(13,68010194844039568755400751),(15,12765583798204617080906),(20,8892389092256384262289),(23,963203790936997240536834424849),(24,3689560502618242146321),(26,1360130521329647633),(38,124256760275058),(40,557131656816392592395718500494),(43,1040449725517127830),(45,129207382008015),(46,1117024664487215299),(53,3858193635121068443402515334027711944998404102),(54,837756398619541537),(56,98967590625448),(58,15089589791725851959306),(59,1612415116274950179),(62,11678343283),(63,132503634182202),(64,74961444114485487694438425),(72,16617317566374689056132723329823137815),(76,1013428126746067102),(77,14161666199),(79,126456119107681),(80,1892523),(81,102266796597362),(83,2028456387322359838346022978994186),(85,63473070155292609173970966),(88,104576031436796394391986205),(97,708172733763010338040922243103),(99,222846737750257574251306500102),(104,8117553791813754798236),(105,8043618173639657226390),(110,247617326522031693658044211226),(111,409868250168680467),(112,16174833784),(115,66497598520821549844570252),(116,6826119560573819879577),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,10551893411576601034759),(126,136354878382177),(127,102815948431406),(128,1441184319505956881),(129,118210050777247),(137,123155771564063),(143,127005942538415),(145,85771571437601),(146,1008908581581832225),(148,972895730905194647),(152,995358745675096090),(158,1058448728514576526),(159,35),(164,1589415),(165,1589419),(166,102266997989527),(167,227),(168,14905419600110310195234),(169,3813563557349565451057300626683036591835922438),(170,1589421),(171,1589429),(175,810744151738220686),(178,255045873156951779398740230154),(184,767611684168065468537604784168),(185,10847144912192706764806),(186,13087457366),(191,126456052383911),(194,1612345298024603689),(195,1630431714076123171),(198,132501755527201),(199,282276625233717865230715060255),(203,62569475050789542951002254),(204,118210050646062),(205,9150666051479267647654),(206,8892371075658583056529),(214,13355924648407215857675),(215,10994520702001000833034),(216,10994736874783114616842),(217,10994736881380184383498),(222,1017928977057489010),(223,128654538801323),(224,1053944579131490446),(228,60149737269758787654810196241998233606),(230,972895730905170071),(232,1414190210337841178),(233,128654740144299),(237,4868273538020280254278887917363340),(238,66497783078335928956305556),(240,16108069005),(241,544759510679549847462653173900),(247,7870322672225898957079418149060642),(248,517972787999858726),(249,1360113478899384334),(250,1360112928808026126),(251,36573585126071830688751648),(254,4021867645710920941612),(263,247603725700719154157431570448),(264,571992983282041853086264336499),(266,824254950418817166),(267,129207382008010),(270,8301958157414907936913),(271,107212988153889),(280,11289668611578937106450),(281,11289920813158069854226),(282,1017924578943811755),(284,1013417130757177430),(285,53332421525578),(286,129204025663563),(287,100067639189619),(288,8523413677836462268531),(290,123158389719073),(293,1072086298937728802744458010638),(294,53332219985949),(295,1819518574713471015),(296,299612320694526910070872358943),(298,13872496542763081728041),(299,544750443698991235197847158899),(300,14429905055),(301,102816753819802),(303,121510666338515),(305,481917599413043247),(309,1396146674501828646),(310,1396146674501828630),(311,1396146674501730326),(312,1396146124410372118),(313,517946396431851546),(314,299613227610234533879222730786),(315,8782565638935489725668479102959648),(316,1837526379173314600),(317,70730425516595134570651674),(318,421969577030705656456758333513648002187274),(320,134155586125875),(321,58827831918639),(327,2028481148238765635688335702958102),(330,87421509443607),(336,614054529363309102598229131288),(337,123157852454973),(338,842260552030011537),(340,977399330331181209),(343,2176968032515577339926),(344,792372901218956279758641651726),(346,1414163272303001611),(347,1414163272303001626),(348,4280058989255642660890),(349,32438948806682),(351,1013428127752511641),(353,1013430326775996573),(356,8080516178031825715357),(361,32438411829274),(363,1414162722278776874),(364,1711431637256331309),(365,131951999328289),(373,6936868843000473018281953585455155),(374,579425762190501391540126408879),(375,17780452830676257372643791779796344850),(376,4464548965583128100895),(377,129207784546474),(378,11585037195888474431514),(379,10551947470165694996494),(380,463901001343385614),(381,247715023680618510),(382,14206428078128464511811598),(383,109412029908202684592807978),(388,8782530964222715566986650928168974),(389,175925887434784),(391,175925618933792),(392,1013406134097363089),(394,4243233072146943696927),(395,262473514573395310948597170186),(396,2028471242300489109506482273075206),(397,102814739865633),(404,1805998431794724936),(411,1058472920454709362),(417,1013429227600052418),(418,12027664488512367419398),(419,12027736546106405347334),(421,127007486197961),(424,117661570236615),(425,126457663258823),(426,1035945575932575944),(436,986406526230118514),(437,127008761258150),(439,1666451723256750181),(443,12765556771658379026443),(445,856757880895007686586643243027),(446,4243215057748501389391),(447,12175328519691929477130),(449,1085496716705767594),(450,1085496717511073962),(452,119860593524939),(453,1053962723422486682),(454,70730646931632093517963423),(455,128657491869899),(457,1630361895557636173),(461,136351656902713),(463,121509928083654),(465,1080993118353596618),(466,15772426434),(470,12617969311018599497743),(472,1504245711217672206),(475,249),(487,2028466291749516060052333485178886),(490,8523229028602338467990),(493,12470404365078758055954),(494,12470512451469814947858),(495,846853145309220565352855535686),(497,6714970653592272502815),(498,8634067138824910782578),(499,120410953375858),(500,1013429226861772953),(501,117661972979827),(502,995415927595483293),(503,7933018794883762348185),(504,282280555386464868729455443995),(508,927841588460920886),(509,130872971697813208642543630),(513,1017933376915914866),(514,1035949424760234190),(515,1013430327178428573),(516,777501306705948902544131424303),(520,391221394537554136215129939994),(521,12618036865563303231567),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(526,977399330801049742),(529,69823546729544850863652978),(530,118761685803158),(542,416),(543,8302021228702559617179),(545,16617317561419300461217300369379508230),(547,5276178665086373855263),(550,968391028141899890),(551,8302030247998388715677),(556,1013431425616593053),(557,69521536658088626178605256),(563,1558296054712647754),(564,1558296054712647706),(565,1558296054712582170),(566,1558295504352788506),(567,121510196109427),(568,69823768112991732306780275),(572,86445391152337695801597966),(585,247617025508246573941046968348),(586,1117016964818444402),(587,486447589735653418),(593,121510666362994),(596,63778184716348),(597,986406526565720217),(598,986405979695562867),(599,53330340937759),(600,16712073312),(601,12765628834750780792858),(602,1035948325181448397),(603,539769060099315557196938428422),(604,1012721393541430119660534218762),(605,355810211233259542),(615,194620672491619),(616,194621209362531),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(625,101),(626,14429708342),(627,131957302050988),(628,1117016964482875506),(636,596757828733772546724802691217),(637,1116979579208007713),(638,15033679905),(642,113652235457531251960594505),(644,1621353597059530792),(645,1621361843598065704),(646,136905372786883),(648,355810211233259546),(649,109416789487935323655462954),(652,1441218403963764753),(654,1053944578527313966),(656,113812541137055),(661,123314123386406114666217497),(666,6288161063098064325695458599387167),(667,14351814606019314769930),(668,517946946456313882),(669,13724918087124272185396),(670,107212853936161),(671,8265069173412978876431),(673,10469253145),(675,8080637785668265959539),(680,111833718681875605451677746),(682,134155586912370),(683,32989040082969),(684,134154512908402),(685,1099002567986659442),(686,124258908258418),(691,156546838469044241108743050036489664741382),(696,616562451916671906465533198450),(697,10551947470165694996502),(698,986375740105891990),(699,4464548965585208705056),(705,3357573164581626568726),(706,4243233075995502854223),(711,1080992561147732067),(712,432),(717,1751918947952836614),(718,1666398390298755122),(719,1769933346462318598),(720,1787947744971800582),(721,14315123789751604543522),(722,2312442300355490579888528234397714),(723,1823976541990764550),(724,1841990940500246534),(725,15089887040847405711394),(726,7890052946971171092316472484290583),(727,3481903),(728,3514655),(729,3547451),(730,6288304630892586417713187142393894),(737,3186971),(738,108202698242195238399959087),(740,3318043),(741,3514653),(742,62476170260686007257792003055032827938),(743,3383583),(745,413),(746,708167596529302768272017711126),(747,247724370401951767),(748,3547423),(749,9150593984536695742522),(750,32947139636544433371283490),(751,14794739135668052885538),(753,3187043),(754,32989308600346),(755,3186983),(758,3186987),(759,52174531574135881641439197620817240110),(761,3350827),(762,7600896314770914394139),(764,36574286124867380379582496),(766,3547439),(767,10551947481160811274251),(768,3186995),(771,3350835),(772,4243016880121228558358),(773,3039543),(774,247723820377620494),(776,3547447),(777,1425454),(778,1837534625711849512),(779,32989308665882),(780,63779392602162),(783,1294366),(787,8523413693780991590574),(789,3547457),(790,3187015),(791,2332742054721878788405404268511246),(792,11807033231835579990048),(793,1044962122311065775),(794,3285329),(795,1824012830304206920),(796,1837523629186318408),(797,3318091),(799,7637668203529170501777),(800,1666395090622799925),(802,3318099),(803,53332488683552),(804,11621714496409299034126),(805,517964540790104090),(806,3514703),(808,1884262),(809,3187027),(811,66528238829624),(813,1117015865104793657),(814,240187873930778806523334483994),(815,2176940998273362272270),(816,12618117929805699014681),(817,3514711),(818,1017933926738968690),(819,129208120254578),(820,3416411),(821,17594266599438),(822,3221487645),(823,3514715),(824,3959767066),(825,101711335620639),(826,240),(828,3800385095994014294027),(830,3514721),(831,1277980),(833,10551929453568162258970),(834,10551974509357457203214),(837,264949393471234821048244518918),(838,3449191),(839,3481959),(840,31738066224962816346259490),(843,3416427),(844,1558298803491651610),(845,4464634531777025081376),(846,1117015863494377505),(847,4021867635813772754988),(848,579423646312085170754906849436),(849,96218677321870),(850,3383667),(851,1117021357562339383),(852,3449203),(853,123617129618051872816644128),(855,36272091640008665385730100),(856,396364600662482975),(858,571983612963129055019895357466),(862,2213861508018545573910),(864,66528171753532),(866,247605841542286926641138581510),(868,4026925088),(869,819742001720664094),(870,7785513052),(871,420),(872,424),(873,17531121683048928624328710),(874,30789479956497),(875,86871620321313),(878,3874275651231588646946),(879,34456525915544701768908806),(880,96217938911248),(883,36573695829033378616967185),(886,199018786078797),(889,96723215838844014482128951),(890,824254950284402785),(893,544998783407841367),(894,1245208),(895,463901001410535438),(898,927828394858102817),(899,52174227224088951577941800193437548550),(902,1008902534469902369),(905,1292586425476907040),(906,1116992773615460380),(908,86441553765684210439544854),(910,927827290380279867),(911,127005875363897),(912,86445391152376732155379726),(914,4280131067192793563168),(915,14315123814493904920648),(916,32947139636544433706885154),(917,6369444173129812637842476311650351),(921,101711335612447),(933,175925618802717),(935,1490998),(937,1523770),(938,14497112150),(939,1053962173465329862),(940,579422437386274564424498511987),(942,1687630),(943,10469777441),(944,1753174),(946,1785946),(948,1585352837251661856),(949,1842027227269890082),(950,13892698187),(952,66528171720760),(954,1917034),(956,66524144861216),(957,720663361888641039),(959,2031736),(960,1085481321395208337),(961,14429905046),(962,53332421574688),(963,1013397337870090382),(964,30790016974870),(965,1080959577744703520),(966,123159933321309),(968,62478746290117686321509102737349476406),(971,1035947225669820618),(981,8265105217604838694970),(990,1400910),(992,1099007517198532722),(995,100615380738099),(996,428),(999,72538648572195291275821096),(1001,481935743771099215),(1002,1747451636638908488),(1010,1117005965138223182),(1012,846816880043695580120248672326),(1014,15772237994),(1015,14497276099),(1016,136352462463135),(1017,1117015867520909405),(1018,225),(1034,10469253151),(1042,17594266632214),(1043,2629919),(1044,127007485706326),(1045,522468138336845856),(1046,106394622792095407274688544),(1047,175925820325936),(1048,2066251526631850197006),(1049,3449209),(1050,4464634540573118095392),(1051,8264979067335235330075),(1052,14942272545964605792262),(1053,1711543786435682336),(1054,1085494518957400233),(1055,31738066224962816346284066),(1056,8486484160886587252763),(1057,175929981050912),(1058,4464630028177397710880),(1059,409860003831472150),(1060,15089702383366206349318),(1061,3383355),(1062,517972787932479526),(1063,63779392733266),(1064,3088695),(1065,1824012831176761416),(1066,8633787858466026315806),(1067,411077715827796721407849408258558233034758),(1068,67706708771828323725033504),(1069,1837523630058872904),(1070,127008023109834),(1071,14942074387581001416719),(1072,14351832620417824284678),(1073,13892698183),(1074,517972787932512298),(1075,12618090910408166268998),(1076,4026990624),(1077,11142315338119512449038),(1078,123155906691105),(1079,1589427),(1080,1013406134097330321),(1081,127008023109826),(1082,1693419988063158328),(1083,1396182408629731366),(1084,11585073225236054728730),(1085,1117016964818419826),(1086,3578934093467349237791),(1087,26391433527334),(1088,2629947),(1090,1013428124329910414),(1091,932341340871843994),(1092,63140358268550226457282989915346690082),(1093,114852232985451414470426696),(1094,3449143),(1095,53332421484570),(1096,3383643),(1097,15905554491),(1098,3416379),(1099,66527433523256),(1100,86322065391674),(1101,1835104),(1102,481918149437308975),(1103,1058470171944542378),(1104,116561924391106),(1105,14765744323),(1106,53332219789341),(1107,11806790001720499306528),(1108,3449175),(1109,3383639),(1110,11437373169657520111647),(1111,4243165518150721036314),(1112,9150512881256066441231),(1113,9150593984536427307062),(1114,3416445),(1115,932341891634380959),(1116,50583642456090),(1117,102815008776282),(1118,14430003350),(1119,11437526317883373985814),(1120,3758489632),(1121,2213825487468333629454),(1122,127008023109774),(1123,66528171884636),(1124,8486484121853924925523),(1125,15503745190),(1126,8634112177563386011744),(1127,1117016966630621298),(1128,129207784521837),(1129,30225359365397192252907546),(1130,3959832618),(1131,968361341596418201),(1132,1695939),(1133,463919145969901590),(1134,247611886318976968973818789919),(1135,15052993577442018517068),(1137,6862832853051513225232),(1138,87421510336535),(1139,1116979576859156510),(1140,3416435),(1141,11142315338119445266446),(1142,136349642858551),(1143,747786512751726600627364945958),(1144,13208332681418425950255),(1145,129207314800782),(1146,58830449360938),(1147,66194370657973198062354454),(1148,136352528539703),(1149,3481963),(1150,842269349196808334),(1152,108816532174561988472799270),(1153,986391134678106271),(1154,14698438810),(1155,67707963312575267686416417),(1156,48384350666774),(1157,113810124955694),(1158,1058466323049865370),(1159,8634062633025789968498),(1160,972895730905194646),(1161,1013428127551529110),(1162,3579078225698459222047),(1163,118211594494102),(1164,11806974655902626807840),(1165,75264118786712700272099528),(1166,409860003831472142),(1167,123323420558933362301591584),(1168,1013430326775750810),(1169,120410617782426),(1170,960756330244685100811729256480),(1171,2176940997723270815758),(1172,143617366974359995321851920390),(1173,65894058065251029718655002),(1174,30226724577590380878692386),(1175,1441218405239021600),(1176,87971601793039),(1177,63140784256101981538360194239906152476),(1178,16617195862012337906097615151594356742),(1179,47834259308566),(1180,517946396499173398),(1181,716156463123382358),(1182,932347937874485393),(1183,986375740105891982),(1184,9187514500331140137155),(1185,517963990832963606),(1186,87971601694743),(1187,517973337956999210),(1188,4026990640),(1189,19109680920556404770813436536220287007),(1190,87421510402081),(1191,522480784801194034),(1192,2176931999320511864846),(1193,116004315774998),(1194,12765561280205808680975),(1195,176479401771068),(1196,127008090284239),(1197,8560329705974331457736),(1198,12765561280205473407007),(1199,614085967264501865862003212471),(1200,3959816224),(1201,11437373169657520209951),(1202,118207567044691),(1203,96723216208175473514856480),(1206,8043753311868605218931),(1207,30224916589484681816432654),(1208,1085494518957662409),(1209,931024605758256128664122351638),(1211,972895730301067417),(1212,1378133375638200343),(1213,916177787583101432530488442964),(1214,1085496717980950733),(1215,13318999609771288756258),(1216,842273197286178931),(1217,86871888822305),(1218,14315218391732326776864),(1220,208914994790459),(1221,1058472919582457970),(1223,136128068501605072126751667825461470355474),(1224,8670987648019868508330),(1225,127008023109647),(1226,1414180314733232159),(1227,1013430876867133593),(1229,8634062632476034154611),(1230,8707921672962785788108),(1233,8560329705972183711912),(1234,837770147146154099),(1235,12618090908207934595091),(1236,175925820325920),(1237,175925820260384),(1238,14462706747891402465286),(1240,87971601760283),(1241,118211594469399),(1242,10604478497),(1244,13893156939),(1245,1044962122311327951),(1247,1058470170803519662),(1248,846849518089030855946956030024),(1249,1058472920723677391),(1250,1711434386572542012),(1251,856725236946831424957145047127),(1252,13208413748962376736809),(1253,10551929453568162258958),(1255,13893156879),(1256,86441553801713007995387935),(1257,85772108693537),(1259,932332544376094766),(1260,86871888756769),(1261,846820508149126327687409426454),(1262,12618090910408166268950),(1263,59380137943073),(1265,16108052674),(1266,123155906756641),(1268,1040432130981044275),(1269,136355549864130),(1270,1711427238203187229),(1271,11437499272096421175334),(1276,14315123789751940145186),(1279,14905419600110645796898),(1280,986403780672577695),(1281,102816485294234),(1282,132503365746742),(1283,1035927981598785678),(1284,1013397337870123150),(1285,11806753963569981030430),(1287,8670987648019868377263),(1288,28723388447),(1289,8892393619496115765415),(1290,777501306706093033125370069039),(1291,1017928976990388338),(1293,13893132430),(1294,1035946125889749142),(1295,32947139636544433706827810),(1296,113259361722383),(1297,1040432681274695830),(1299,107214867447922),(1300,13020553358),(1302,106664440488106),(1303,8338914727845095194738),(1304,13020561583),(1305,1040455773166624934),(1306,9663946777),(1309,927848736225615887),(1313,1008919578712080442),(1314,8670811983991746445390),(1315,1013410532143865998),(1316,123155772538913),(1317,9150593986729276547159),(1318,123158389186577),(1320,986391685037899935),(1321,1080993118353334442),(1322,74962256293718160435437736),(1323,10201727009),(1324,8634112154473641828406),(1325,127008760971369),(1327,121510666248348),(1330,1008926173902381086),(1332,132501755133982),(1333,9150602976892477169778),(1334,1040455772025569327),(1335,16644595826),(1339,7600878300365559554063),(1341,1008919576832491553),(1342,13208386729564038815782),(1343,16644587634),(1344,13872496536165609562167),(1345,8486484176836486152307),(1346,10551893420373096783894),(1348,8707921672960638042284),(1349,13020627127),(1350,1053965465220816927),(1351,107214665932886),(1352,1008926173902356513),(1354,968375087236792473),(1355,102816619520114),(1356,1085494518957351078),(1358,1053965468711075873),(1359,842273747646120104),(1360,98967590600871),(1361,1116992770998689846),(1362,990912328102273181),(1363,1085463728873414798),(1364,15975362285431414972430),(1365,8486430115490425069607),(1366,8265123242997524987979),(1368,10201538617),(1370,7248511035),(1371,120410953236594),(1372,8634112156672665083962),(1373,1085463728873529489),(1375,15101280346),(1378,1693419988130136137),(1379,123709554950237),(1381,13020618809),(1382,9150548938095129247858),(1383,4243233054552609906714),(1385,87421241901089),(1386,10201341985),(1387,213862125977699),(1389,549957784193497929607120731413282958934050),(1391,856727051368718126063106515003),(1392,15032655897),(1393,1085474174569537681),(1394,8892109854235006476430),(1395,111829881547431942942285874),(1397,123323642009937538569273382),(1398,86441553765684210439553055),(1400,1117012562409168989),(1405,32947139713105627372126242),(1407,96723215973965194959642656),(1408,12765583798203945533455),(1409,409860004838113311),(1410,206716307021912),(1411,8043600154838469697559),(1412,119311374639219),(1416,8043618185727237677083),(1417,1585320401255989280),(1418,127006680727726),(1420,16949685320931284633034605010952142854),(1422,1117005969499996217),(1423,16644489273),(1424,98967926169768),(1425,108203104088588605979025455),(1426,104576326557677773400432651),(1427,9150639005135377129515),(1429,7600896314764337471503),(1430,103367400792108542871592982),(1432,8486344547104082747565),(1433,123155906789409),(1434,1085463728604979342),(1436,118208171532312),(1437,100615985487896),(1438,117270269065076169429549090),(1439,1053948977983373466),(1441,10603995169),(1442,20106885878558996460207921833785753618),(1443,788217356233130129),(1444,968376734893449369),(1447,968361891486449688),(1448,9150566931048664883227),(1450,1080990366620311591),(1451,31131869222130632009891854),(1452,123158389833761),(1454,1035914782559707169),(1455,6937391256114866212516770131591240),(1458,203417369329699),(1459,50031738830877),(1461,8671005645374336917646),(1462,1040455772025577647),(1464,15827824379233628250182),(1465,12765664862997775466522),(1466,9150638968851158327395),(1467,121510666289355),(1468,1080966172868272179),(1469,12765664863547799822362),(1470,3506223),(1475,199018785882147),(1479,15033565217),(1480,2312442301262406305528384630046738),(1481,104576031409769848825667615),(1486,465522895143708307142464802077541291606022),(1487,3408030),(1488,127007955992742),(1489,1116994974383554617),(1490,131954415902894),(1491,12322780866295170981919),(1492,7707602883516714553753683089489954),(1493,1666398390298886194),(1494,517946396431958042),(1495,842273747780182166),(1496,1117025209343213601),(1497,1292586425544015904),(1499,1597518),(1500,12987052816778924843040),(1503,1540347076943732806),(1505,12618523262569463603279),(1506,8043708259925788049435),(1507,1116992773749678110),(1508,136355549462585),(1509,1441218405171912736),(1510,1080977170870165519),(1511,12483526717),(1512,4464548965583060992031),(1513,981897974974750798),(1514,66498484090639526938230929),(1515,32040223946947669726396426),(1516,644071375254183978),(1517,103366736637252748269854751),(1518,1504280895925338182),(1524,1058452577610580014),(1526,107212852961311),(1527,481918149437284378),(1528,1558295504352813130),(1529,1117015862554853409),(1530,129205704024239),(1532,1932087675817869326),(1533,14905446625006609326090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5c3a7819f05f1 0x53c0a5831f046a 0x184c050865100fa 0x140c2a287d081b3) (w 0x160422f410d8b8a 0x1d8449d87ef0aaa 0xcbc195814f021a 0x4e4029410d8642)) (q (w 0x2884368868f021a 0x76406c802d1476 0x184c0df81d303ae 0xc7c11a8a970e9e) (w 0x194403e814f0296 0x1572029c3a90142 0x4e406cc1090582 0xc840168a3b1442))) (q (q (w 0x53c18f82350752 0xbe40a5861300fa 0xc7c11a8a970e9e 0x1944309807d029e) (w 0x4360cf814b0142 0x45e19e8bdb0e41 0x1574039822116ad 0x16c408b8761117a)) (q (w 0x7d42fb85fb1152 0xc840a7861f1476 0xea4309874f02d6 0x239413841179136) (w 0x22342ad82210582 0x120c36686cf0abe 0x28043b282f9005a 0x14bc086889b022e)))) (q (q (q (w 0xc840cf80530a4e 0x8d454b874f02d6 0x1f40a7814b063e 0x2edc30980a10ca2) (w 0x1cc0ba40538296 0x1f242d8866b0e42 0x2b4482407d8c3e 0x1d4c05f8670821b)) (q (w 0x23ec17f87cd0376 0x14c0a5819f0da2 0x1d9405086510f7a 0x9840468238822f) (w 0xf3c49b413981d6 0xcf446d839906be 0x2643ba8761092e 0x2fc3d38a9717ea))) (q (q (w 0x138c09f819f01e6 0x28432880530296 0x1ef401c803f01d6 0xaec110855c82bb) (w 0x1e4c54b875302eb 0x67c0ae88250272 0x1d940a58321029e 0x2940724139822e)) (q (w 0x1fbc50e82c1057a 0x29619084a30aba 0x1d8404688df11b5 0x14ac381813b014a) (w 0x2c406f867f0b52 0x2fd43a7877506ea 0x53c271813f152e 0x1f241df866f0752))))) (q (q (q (q (w 0x284328814b00a6 0x1092052c7650f7a 0x27440488761085e 0x91c00286030466) (w 0xaec2f2807300c2 0x2943a980bf108e 0x4fc0cf87c90b62 0x52c3b287bd09c6)) (q (w 0x1ba408b81391136 0x1ef4019803f0072 0x98450b40a58296 0x2c60a58321029e) (w 0x258455a81cf04ed 0x67c058848305aa 0x1d942c8875309c6 0x8645098b348163))) (q (q (w 0x14bc1e187d10dd2 0x2a5c5fa8775092e 0x2843de819f0162 0x14c0a58765005a) (w 0x1c0c09b80d88163 0x1f5c3b0833d0cc2 0x2a5c2ca81030e9e 0x1f243318321029e)) (q (w 0x19443de814b00a6 0x28e05180d98142 0x2824072c0ad0ce1 0x3643a98b670cfe) (w 0xb40cf80b10f8a 0x52c05287390eca 0x226c1d5801e8163 0x2cb433f80730f0e)))) (q (q (q (w 0x1d845b3837d07a6 0x19bc331802d04b2 0x14ac37e401f8f92 0x1d840b788d70b52) (w 0x226c4728b2d04e2 0x30405a867f1412 0x2eb411580ad003a 0x6ec3a9801f0e9e)) (q (w 0x23ec44682ff0f9a 0x1f2436886cf0cc6 0x67c05287390162 0x19443de84e3027e) (w 0x14c3b2802d0142 0x43c498401f8296 0x1d4c5d68a26814b 0x1d3c05280ad0192))) (q (q (w 0x29600f814b033e 0x2b450484c51135 0xf4c54b875302ea 0x1d8419e88db126e) (w 0x53c0cf80a504b2 0x28432887bd0642 0x7c0a58765005a 0x14f452387c4814b)) (q (w 0x2fd44e340b18ebe 0x1e9c05187610622 0x2d9c3e288850dd2 0x67c3af853d0242) (w 0x19bc33f87650752 0x52c02980b10f92 0x7c01680a50f7a 0x7c087802d128a)))))) (q (q (q (q (q (w 0x117404e80a88147 0x5c0c888f91282 0x5e0b0817f04de 0x87c00b8b350ce9) (w 0x1b3c446810f0e9e 0x1d4a00bc3a916b2 0xbfc3ba409d8ce2 0x5c04e8a9717ea)) (q (w 0x1ef40cf86d111f6 0x14c3b280a10ca2 0x3c407786e90296 0x7c051861f0066) (w 0x5e01687bd0296 0x2745ac82c317d9 0x7e30f832101de 0x249441280590b35))) (q (q (w 0x1afc056847d01b6 0x228c17085cb0c42 0x19fc3e485d30716 0xc84271813f0586) (w 0xb8406e86c880b3 0x226c271813f0cfe 0x14c00f8bf500b2 0x187c01f8039033e)) (q (w 0x52c3de83a9002e 0x7c44c8904803f 0x52c00b82ab08c2 0x7e0a58017021a) (w 0x241202cc3bf11bd 0x67c0a5801701ca 0x241200fc01f0ea6 0xb4c33f409d887e)))) (q (q (q (w 0x67c48280ad0196 0x7c051ca010ea6 0x52c00b831f0642 0xc7c19080a2802f) (w 0x2b407b401f8296 0x2b45a180f68147 0x5c3e485b1120a 0x7c04e889b0c3e)) (q (w 0x33435040a58296 0xcb41978321120a 0x29425e8bf50752 0x2c63de814b00a6) (w 0x24140568bed01ed 0x16c405887c50586 0x187c00b83210f92 0x7e0a580a5003e))) (q (q (w 0x29619e8bf90f91 0x133454b8b4300f9 0x1d84081819f11ea 0x2843288375014a) (w 0x2fd43ba80170f7a 0x7c3b280530296 0x8542b88a6e80fb 0x1f3437486e1036e)) (q (w 0x139405283750786 0x9843428739151e 0x16c400b832f029e 0x1d9403e87530f92) (w 0x1ef40a58053003e 0x53c50b80a10ca2 0x2c60a5807d0642 0x1f3424188d11569))))) (q (q (q (q (w 0x1b4447d80b105fe 0x53c0cf807d0ea6 0x28432887bd063e 0x1f60a5801f0eca) (w 0x2ce43eb81271795 0xc84195891b09ca 0x29423289368163 0x1cc0588761067a)) (q (w 0x4cc18881070dd2 0x179405680bf0e72 0xea42e9862105aa 0x40c04c40b18ca2) (w 0xbfc0528a970ec2 0x67c5fa877506ea 0x1b4447d8765002e 0x14c00f807d0f8a))) (q (q (w 0x28432887bd0296 0x2d9c058867e8133 0x1f43e280990ea6 0x1ef400b801f0eca) (w 0x67c0a580a100a6 0x14e5bc87a2802f 0x83a03ec3d51445 0x220449740998786)) (q (w 0x18b43ea40a190f2 0x2d608f86128163 0x11043ea40c193fe 0x16c42ff85370122) (w 0x60c10740918f92 0x1de443b82cf05a2 0x94c2ac40d9925e 0x13842d140db84ba)))) (q (q (q (w 0x6840d3854f0b36 0x21ba06ec1430456 0x69c36240e5920a 0x16cc15b85e50342) (w 0x167c31e410d8b22 0x4861e6855c822f 0x2282099c4c10cad 0x214c0a84137869a)) (q (w 0x1ebc55485908273 0x48445c415d9012 0x21bc2744121829e 0x11bc083416f829e) (w 0xac073821c82eb 0x5de5ae880681cf 0x2c82036c06d0f5d 0x5f60ff8201032a))) (q (q (w 0x187c08a89970df9 0x26d427e8499021e 0x1bf449085428323 0x64e08781070126) (w 0x19fc08e82bf0df9 0x1d3a0c9c1930196 0x9643a9867f04e6 0x64c1f380ad0196)) (q (w 0x19fc08e8b4e832b 0x1bc0ee411d821e 0x4740ab84ab0932 0x64c19083e1032a) (w 0x2ce42ba411d821e 0x47444d812b0dfa 0x1d7c44d41938322 0x4760c8811d0326))))))) (q (q (q (q (q (q (w 0x11320c8c42f12b1 0x1dd437e8613159e 0x2b43a9812b0e1a 0x1d3c08781070216) (w 0x2b52095c89b04b2 0x5c29641938126 0xcd41c4814f032b 0x226c08e81930256)) (q (w 0x42c0c9889a8257 0x4ae087812b0092 0x1260c9804915a5 0x1dfc58f81330241) (w 0xcdc0d487748243 0xd4c24182d50572 0x184c09084570856 0xcc412c804d168e))) (q (q (w 0xcb4437814f0eca 0x13416a8538809b 0x1d4c12c874f023a 0x2b5408789b10092) (w 0x245c450404d8326 0xe543944121917a 0x2ad411d882f0fa6 0x184413582230906)) (q (w 0x5ac2e985910c42 0xf340548651050e 0x2284154834d06da 0x184c45e83ef0242) (w 0x4fc3ae8ad5168e 0x1d3c08e810f0eca 0x64c3a9804904b2 0x2e3c44d804d0256)))) (q (q (q (w 0xafc09386fc8093 0x274a026c3210dd2 0x2a62528401057e 0x28d437e825f057d) (w 0xd0c26480a9093e 0x114c52b40a9821e 0x48608784a10992 0x43c4e9809301a5)) (q (w 0x34c09080a881a7 0x136024811d009a 0x13242518175057d 0x2a6087809308a6) (w 0x1d4c069c2d50d81 0x165423e84a30efe 0x184a090c10f0992 0x1dc450b41279576))) (q (q (w 0x1dfc20f814f0736 0x25e228842f012e 0x22f41a1801b0a85 0x21c430986fd0946) (w 0x6e0548121012e 0x9643bf839b0ee1 0x48421784510036 0x134024811d0152)) (q (w 0x187c08c80068037 0x14e418189388093 0x25e16d880a809b 0x1164054c1291225) (w 0x114c26487550243 0x102c36b886d13b2 0x116440a4129821e 0x43c26480a90c3e))))) (q (q (q (q (w 0x1e0430940a98036 0xa1c54a865a8257 0x6c05484fc8267 0xb545f740a991b2) (w 0x114c27e4175953a 0x2a600d80a90327 0x76c0ad815905cd 0xac0cb81e30096)) (q (w 0x13220acc3310942 0x165c0ac83430242 0x2a44f2821f1306 0x6c08e810f0252) (w 0x48614f87708153 0x13243db847d15bd 0x1f243378121085e 0x1ba090c597021e))) (q (q (w 0xac06a80e301ce 0x128c264844b0686 0x1bf4382811d0242 0x87c36b8983021e) (w 0x6c27d80a913ca 0x279410f83a480df 0xe8a037c06f0036 0x2e9206ac4c916ee)) (q (w 0x14402a817f0382 0x15605f875280a3 0xb430f82fb0eca 0x1d3c02480d500a2) (w 0xdb45418073012a 0x10143aa8a5f12da 0x114c264859708b6 0x6c08e810f0816)))) (q (q (q (w 0x12626b806f0152 0x25b2028c5611311 0x2674198833506a6 0x1afc028852f09ae) (w 0x47434e80a90ba6 0x356024801b00da 0x9d425481330af5 0xf441108227055a)) (q (w 0x14cc17f85850a9e 0x2a740c384cd0a62 0x15845cf88e90d2e 0x86c54440e38d3a) (w 0x140c2cc85450432 0x135c06a842f0af2 0x38c297856110da 0x1acc34e86bf00a2))) (q (q (w 0x2a453d81770ba6 0x124036811d1522 0x18e2024c01b00de 0x6c27e40a98b56) (w 0x1bc02484a3132e 0x13f2024c11d021e 0x126024801b0b2a 0x26d2037c0d30d39)) (q (w 0x43c26484a308e2 0x102c3aa801b023a 0x86430940d38092 0x6c06984fc81ab) (w 0x139a071c01b0326 0x199c1c783a703be 0x5640f1829f0ee2 0x10bc227802b0b2e)))))) (q (q (q (q (q (w 0x1654069834309f6 0x87c4c186d70dfa 0x6c02480e313ca 0x13f200dc10f023a) (w 0x11f4360402b8fea 0x34e297899c8093 0x24c44d831b020d 0x6c015810f1492)) (q (w 0x2b8437e40e38fea 0x1fd40718b4901cf 0x240a00dc01b0056 0x1cc147402b81ca) (w 0x2d2437e81030c26 0x4fc27182590e9e 0xac3b2893d0eba 0x226c15280170192))) (q (q (w 0x2f2c2c9877e8057 0x174c31086750036 0xac12c87530e9e 0x10ac20e842c8057) (w 0x1684321837e81c7 0x40e05688f681cb 0x47631b86930a11 0x2132090c0b91049)) (q (w 0x23d2007c00f0022 0x9c2094c023004a 0x84c30941338456 0x56e47e861282b3) (w 0x200a0bfc2d50aad 0x229c309419393ba 0x19ac33183ac832f 0x4f430941a78f92)))) (q (q (q (w 0x1d2418a87e6827b 0x105a0dac8031042 0x20cc44688a912e6 0x28444a58b70836f) (w 0x741cb8152837f 0x191c33183590022 0x1f2448488250cd6 0x250c3b187fb0ff2)) (q (w 0x54e48c86128023 0x1c9a0e1c16104dd 0x219c1ac8b5f0c5a 0x74e3e486470cc6) (w 0x1f620eac47d0c8d 0x17aa0ebc94313b6 0x20dc3fc41d98b4e 0x77618085ee83b7))) (q (q (w 0x64a0efc8271231 0x29520c9c8a9036e 0x77c06141e38482 0x15fc42889ee8187) (w 0x23409941df8a06 0x1eb42ed87848267 0x7fe21b8b1283f3 0x16a20cac31f0329)) (q (w 0x223c46f80850116 0x2cc20e9c1d30032 0x7744d442018426 0x22542e9862112c2) (w 0x4c42644213887a 0x219c49b842f01da 0xf4c3e48663021e 0x50c0a081f48263))))) (q (q (q (q (w 0x74c592891c842b 0x19bc3cd878f1622 0x10f44748b650f92 0x640ed41d387a6) (w 0x2d940e9808d0d06 0x10f42d888e906de 0x663b083d30f92 0x1f9a0bec17d1445)) (q (w 0x249c37b41d38fa6 0x1d3a10dc7b90e92 0x210c4fc421d811a 0x8ce5828816843f) (w 0xb40bd807d02f9 0x16c441280f700e6 0x2544d2407d8f92 0x1ee40fc848310b2))) (q (q (w 0x1f40ed817b017e 0x7e638f89a882fb 0x1644315817d0f5a 0x1e3c1e0809082fb) (w 0x2461df87b10f72 0xf0411ac2df0b99 0x24bc2b088431182 0x2c443a88ba30f72)) (q (w 0x164431581db017e 0x3da11bc5d30d66 0x8e63e485b11602 0x2034120cbcb0f35) (w 0x97611c87af04a7 0x2e7c33484eb046e 0x5f42c8862b01d6 0x8ac1e180d8846f)))) (q (q (q (w 0x1fe43d688030f32 0x5f411b87630ff6 0x7942c886110c56 0x1bec0e881fc81b3) (w 0x2e4c236837300a2 0x1b434e83d3017e 0x36400d87611522 0x22d4334889509d6)) (q (w 0x18e206cc0eb173e 0x1e142bb876b0882 0xf0412582070906 0x76c3d887b9077e) (w 0x1f242d8851105ee 0x3643098043042a 0x1bea0bec5910bfa 0x22c2d48689099e))) (q (q (w 0xdec38c8b9306ee 0x1d84036869d07a6 0x19a4275817d0036 0x198c2d880eb173e) (w 0x184c02182150f92 0x5f62c885fd01b2 0x158c167883502e5 0x18e44fc85e90a12)) (q (w 0x16a42cd859f0d2a 0x2e9a0fec2070026 0x18ec2d3837f002a 0x23ac0fa82b315b6) (w 0x2dc103820503fa 0x14442ea82b10176 0x1eb440183c1077e 0x5f43fd87f91522)))))))) (q (q (q (q (q (q (q (w 0x3643098043042a 0x16c4326862b0bfa 0x2e7c3e4859111d2 0x3661d484eb01d6) (w 0x134c19b814d10f5 0x47c5b6836b06a2 0x1eba0a6c4d302f6 0x15412e40918122)) (q (w 0x19a406c83a9029a 0x164431580eb173e 0xf045a287d280ab 0x1ec43dc87b51772) (w 0x2e41df84831626 0x2420bec1db017e 0x209403e823904a6 0x36402a818702fa))) (q (q (w 0x3ac5cf86970cd2 0x164431587c90cfa 0x1e1419b85da80ab 0x2bb40ed817d00e6) (w 0x15430985110976 0x3643e485b10cfa 0x25244d6826e80ab 0x1d9c32d859f05aa)) (q (w 0xbec07d80391602 0x184405f874f011a 0x2e7c334837b0b22 0x3ac3e486630b62) (w 0x1792048c01b0ec2 0x5ec0fd82d5033e 0x13ac0f282190122 0x24607580bf031a)))) (q (q (q (w 0x17940cf89911315 0x104454e84d305aa 0x1b405f80910c26 0x3ac02a801b0ec2) (w 0x30202ac0d90752 0xa1c3cc809190a6 0x24bc17883c11086 0x258416a862b095e)) (q (w 0x2a443d688030b22 0x1543b187fb0ff2 0xb5443c405581d6 0x1cc35a40c18f4a) (w 0x1562cb805481b3 0x22542c189e91329 0x28207dc5730ba2 0x84407440a185aa))) (q (q (w 0x5ec0ce811f03f6 0x36407d40e98432 0x7ea07dc0bf05aa 0x5f610c817b002e) (w 0x61e07585971521 0x23143b0876d16e5 0x2e7c48e8669005a 0x184a108c0bf01d6)) (q (w 0x3ac5e2807d1256 0x6443b0423780aa 0x1ebc0ff84830c8e 0x1f2433e82110f72) (w 0x1e520c8c597046e 0x7fe3d487e71796 0x8463dc8ba30ee1 0x10bc10889931239))))) (q (q (q (q (w 0x165c00c423792b2 0x164431581ff046e 0x6602a84eb0322 0x3ee58180fb0c25) (w 0x1d5a0a4c1491465 0x2c744344191873e 0x1543d482d501f6 0x8e65378a7e846f)) (q (w 0x94e3d785db1625 0x151207dc0fb0ea5 0x80c28183b50742 0x1c04187857f0552) (w 0x19ec004862b1066 0x10bc589824d0d02 0x2e8c03f87510f62 0x2572004c7b90f1e))) (q (q (w 0x1744334889b0906 0xeec1b8802d05ee 0x242cb834f10ba 0x3ec11b8959069e) (w 0x2a040c585a48013 0x20cc16f830f12c6 0x2e42b6862b0c22 0x17e4340867b03ee)) (q (w 0x176c12984830cba 0x1d443d887610f5e 0x1e3c5d185970f72 0x196a00cc0fb0032) (w 0x2454406407f8d32 0x93648a879a83ef 0x934148808d0b05 0x3ec3b0859703ee)))) (q (q (q (w 0x111a004c0090032 0x1e9c50d879311f2 0x2611b80fb0012 0xeec0b0802d11d5) (w 0x1f0c43940198a02 0xb54565884481f7 0x3ec3b08a4b0f86 0x8e42cb87ad1006)) (q (w 0x15600480550fb2 0x26ec217816103bd 0x21a207dc9591466 0x7de14881df85aa) (w 0x1eb440180550f32 0x165c53d40098012 0x165c036405581d6 0x3ac2cb84fc846f))) (q (q (w 0x5d430940098012 0x86457284f882eb 0x1f430942198096 0x25642ed424d8a22) (w 0x1c7c309425d885e 0x162417980d284bf 0x179435f84cb033e 0x202a069c5d30df6)) (q (w 0x18ac31842738236 0x2433a428f8b22 0x5cc4ff88c28013 0x247a14bc29b052e) (w 0x18a433e83bf0886 0x169c2f482971352 0xb5403c80750b3e 0xc3c11a830a80eb)))))) (q (q (q (q (q (w 0x47c14385611086 0x1b0203cc75109d6 0xa5e38b8bcf0922 0x27fc2ee8853118d) (w 0xefc10382051086 0x1e43098b2b0496 0x1ea43dc87af0782 0x145c07587b10ea2)) (q (w 0x174c35985910c56 0x89c2a8883a80f3 0x26a403a82a10ad2 0x10c4a88207040a) (w 0x2dc0fc86130976 0x203412680ad0176 0x13ac40b877d0fce 0x1afc2c8862b04c2))) (q (q (w 0x3ac5cf88e90ba6 0x7e631581f880eb 0x2582113c1e90bc9 0x1f743ad8861043e) (w 0x1b0210fc043007a 0xb542b088431752 0x8541588207040a 0x16442fe862b043e)) (q (w 0x258214dc5d30d7e 0xa6c07b82d5044e 0x1e403a81f90c26 0x145c00485910bb2) (w 0x1e6267897a80eb 0x168c2d88537005d 0x82c0ee82890c36 0x169c2f8402f841a)))) (q (q (q (w 0x182443e80890362 0x86c05d80b7005e 0x1bdc458822b0416 0x3ac40b877d0f4a) (w 0x2b6c3058170805f 0x1d41fc41b18bd6 0x71442981b083bb 0x13740c583650286)) (q (w 0x20d443e88451056 0x15840ee822b0522 0x258401784eb05aa 0xbe28b80751486) (w 0xfd41b288b51265 0x20ac41a81b18c46 0x8ac5e5865f108a 0x196c01982d50ac2))) (q (q (w 0x20343ed86f10f36 0xc437b41dd900a 0x14420fcc8170efa 0xc4375421b8536) (w 0x7e410d87dd0eb6 0x118452181dd005e 0xbe03a85170012 0x8d2018c7790f71)) (q (w 0x21a4359844505ba 0x2e8c3a885d30422 0xc40eec7b90ac2 0x13ac018c78f0f5e) (w 0x145c10941f980ea 0x7ba113c7a5102e 0x235413385fd0b5a 0x89c25d859110d2))))) (q (q (q (q (w 0x1f9c3d2822b05aa 0x1e2113c8170efa 0xca421b86870caa 0xf04246879110a6) (w 0x22d441989c5077e 0x188431186250d4a 0x1afa03cc5610f3a 0x83c0e785891096)) (q (w 0x210c4d589a90312 0x1d3416a856100f2 0x145c23084eb0f3a 0x13742d4885a80f3) (w 0x2dc0a18089088a 0x211441a882b0176 0x1584050887d0c12 0x1e4115829105aa))) (q (q (w 0x7e411385170436 0x2403a802f009e 0x11142478318805f 0x20ac05d80890b3a) (w 0x28430486a5108a 0x1f94310822b05aa 0x1d6c0ff8795163a 0x7e4113802f0fba)) (q (w 0x2bc0d8402f80ea 0x2f2c42288351056 0x196c16a85610142 0xbc402880d0f36) (w 0x24230807503f2 0xa1c14c8090805f 0x94432383c10496 0x7d203ac4eb0b22)))) (q (q (q (w 0x1d203cc1730046 0x3ac0a686131656 0x2463dc87510f62 0x176c0488ba304a1) (w 0xbc00484eb156e 0x1ebc3dc87510f4e 0x2863eb8a7e8123 0x85412888611679)) (q (w 0x81435985fd0466 0x174c2c8808b040e 0x10c0d3851112a2 0x53430981b1886e) (w 0x1d8404884eb0142 0xbc0048a6f156e 0xfc42480588143 0x16633581a7104a))) (q (q (w 0x69a0fcc8170efa 0x28410e81f9086e 0x245378ab70ec2 0x27e2050c091005e) (w 0x21a404588610532 0x10c25d851112a2 0x89e32d886883f3 0xb540fc8613029a)) (q (w 0xbc0048ab70ec2 0x20143b387c50122 0xf7a048c0a1101a 0x27fc329885306b2) (w 0xa64331848d13f2 0x12bc508896105e2 0x1f9c050c43705aa 0x8d623087dd0eb6))))))) (q (q (q (q (q (q (w 0xd841cb80b11381 0x1f042bf8bb9079a 0x15ac45588330cfa 0x188431286290abe) (w 0xb5427589a90d36 0x53430940b1886e 0x1d840588b1d046a 0x1f743dd8009156e)) (q (w 0x2443ed87e70f52 0xfb402d402f805e 0x16c0ea80d080b7 0x3ac4e18761086e) (w 0x342048c3870696 0x1ebc16a80eb0092 0xd2c46c809100b6 0xbc00483870efe))) (q (q (w 0x16e04681b68093 0xe1c02487bd1315 0xbe004802f0752 0x165c075809d13c5) (w 0xaba017c009005e 0x23449c40498522 0x226a048c74f0cb6 0xbe01780b18236)) (q (w 0x3ac017809d0749 0xa5c3d7402f8012 0x1b0420440d18f72 0x16cc143811f0c26) (w 0x2f3c075859110d2 0x3020a6c47d005e 0x16cc38a80af0d82 0x3445e7859110d2)))) (q (q (q (w 0x1eba068c14d08fa 0x23aa0a6c7b91772 0x7563f388210086 0x2ee4404853f11d5) (w 0x19dc2fe814d03aa 0x58430985d30b22 0x143c1b587610c66 0x53626c80eb12e2)) (q (w 0x1e9c3eb8bd10f89 0x8d62ed821083ab 0x1e94406808d00b1 0x902128c8170efa) (w 0x19dc0ff82511772 0x1d8411a85d30c42 0xbc26c8971029a 0x9465b68612829b))) (q (q (w 0x202c416845512ed 0x2ee44114297869a 0x19dc14b87611016 0xfb40a6828f0ba6) (w 0x11f400480d103aa 0x344037806c81a3 0x1d62037c0eb08fa 0x2692068c33312e2)) (q (w 0x2b423b814d8842 0x136403e8b6d0dea 0x4c0ec817283ab 0x2dc43582150306) (w 0x10c25d88eb0176 0x984275821b049a 0x19aa0ecc5910bfa 0x87c43082ef0026))))) (q (q (q (q (w 0x23542f289f9045e 0x6a416a89611086 0x7643ee875b0fc2 0x7020ecc5d30c42) (w 0x1f6c23a837117ba 0x7540568339029a 0x184c03e8b6d02f6 0x1bc26c877f03b2)) (q (w 0xbc3e4864d0012 0x12e446f891e829b 0x1641df80bb01e6 0x1df43f3880d049a) (w 0x16c42e98677102e 0xd445b640598f92 0x1d8402c81d90c26 0xbc3a984d9029a))) (q (q (w 0x16419880d080b3 0x1bc01784d90012 0xa240d2809880b3 0x26a444e88d50312) (w 0x203411588dd05aa 0x205c3be87b90f4a 0x174c310896703fe 0x1de2037c059005e)) (q (w 0x2663d7878f03ba 0x1e743a6829d041d 0x2f2c4d4884305b2 0xc9c4bd40d18ac2) (w 0x7f432a84e109b6 0x4c05d80b7000a 0x23ac2888215077e 0xf0c06880430976)))) (q (q (q (w 0x174c35f86210782 0x16442fe86cf0d52 0x26412089610816 0x13ac0ff896700de) (w 0x174c310800908c2 0x34204cc02f00b2 0x1afc31081b10786 0x8d412089610ba6)) (q (w 0x1d840ff896700de 0x1642e986210132 0x23aa02cc02f09d6 0x2dc409881f03fa) (w 0x254410a83bf0176 0x10c12684bb0782 0x1f8c2c885fd09d6 0x184c41187b71016))) (q (q (w 0x16401784d903c6 0x2184288817080df 0x2240c185a30bce 0xabc4f782d1059e) (w 0x2f240298779125e 0x1f8c3bb88130f46 0x1b3c44685d30c42 0x16403788230f6e)) (q (w 0x73c34f405389d6 0x58452d887480b3 0x10c0ae88eb060e 0x46c26c80e90c26) (w 0x16442fe85d30d66 0x2443b0406f8036 0x26600d80eb00da 0x46c04c806f1015)))))) (q (q (q (q (q (w 0x1a744368a9d14f6 0x3ac02989e500da 0x110448f4053805e 0x1be1df83c10c72) (w 0x217c42b85eb02e5 0xd8408e4099807a 0x1dc42468579053a 0x97432383970ac2)) (q (w 0x1acc27587b10f5e 0x26436440b78ba6 0xd8402c409992a2 0x258424685790b12) (w 0x1afc35982d50ac2 0x11d202cc3970ba6 0xbb419c80ad177e 0x1f243318b6d00fa))) (q (q (w 0x26458c82ee81a3 0x2660d4829d0532 0x26604c814511a9 0x269c484808b1352) (w 0x184c00c81a90672 0x8cc23e805901a2 0x18ac27584371772 0x1acc33b85910bfa)) (q (w 0x9843e486630ba6 0x5243b0877f016e 0xbc26c805311b2 0x1b7200cc89b0012) (w 0x195c44b81cb0aca 0x1e3c5d18779125e 0x166275875104ba 0x2de3a7829101f5)))) (q (q (q (w 0x16c2b08ac50f21 0x1b3c2758bb9086e 0x1d842e986b30cee 0x1d8404884d9016e) (w 0x18ac00c8059016e 0xbc26c877f0b22 0x16aa00cc0b100a6 0xbc2029c6af05b2)) (q (w 0x1dfc38b8bcf0922 0x226448740598f5e 0x1d4309409188c2 0x9340d3817d01e6) (w 0x2443b085db1486 0x1dfc004801900b2 0x1ebc3d487510f62 0x1af202cc7b7005e))) (q (q (w 0x47c143867f015e 0x36c465816e80eb 0x2461f3811f02f6 0x2de1f2814f119d) (w 0x1cc2178bb31509 0x126c24e89170846 0x29bc05b847d07da 0x25437c40d187ce)) (q (w 0x2b4057829f06d2 0x245e7824d10d2 0x25602c877f0032 0x1c7403e8bef0c25) (w 0x3ac04a87e10bea 0x1d7203ec059005e 0x1f4048861301a2 0x1f600c8009005e))))) (q (q (q (q (w 0xbd203ac0d900e9 0x1d4309853f0c92 0xb540758723015e 0x1cc0b082fc80eb) (w 0x143c1a6891709fe 0x184c1f6853f0352 0x1f1403a8091016e 0x3ac1f3807d1012)) (q (w 0x16400c8009005e 0x1f616a84ae80eb 0x282048c733023d 0x184c0d887dd0eb6) (w 0x2423084eb0122 0x1d43b080590032 0x7e412f40918efe 0x174c31082d51352))) (q (q (w 0x2443b388050fb6 0x1643bf80750ec2 0xe4c24940598b32 0x10ec274858b0996) (w 0x90c12486570866 0x81444e82210006 0x23ac1828307040e 0x5f4309853f02ba)) (q (w 0x20143b0826109d6 0x16442fe85d30d7e 0x2e7c34b880b0036 0x21b454e811b0222) (w 0x1184075805900da 0x1dfc0048019005e 0x181c2da88768007 0x2234107806f0306)))) (q (q (q (w 0xf0c16e81cb0cfa 0x1de42578a110d9e 0x1e3c3d487510f62 0x64001877f1746) (w 0xa4403e405983ca 0x22407c40758e9e 0x126046804880fb 0xc3bf807500b1)) (q (w 0x2b41b4876080b3 0x12ec288818f00e6 0x1d43d4878f1746 0x6400480590c26) (w 0x77a02cc0030efe 0xc02c87af0cb6 0x14cc2af851280b3 0x218203ac1a505b2))) (q (q (w 0x83c2d188d302d2 0xb54417818300ea 0x46c40287670232 0x1a5c2e986bf0c42) (w 0x1e241118221173e 0x1b3c44688ad011a 0x6c3b080eb00da 0x2a7408d865b0e9e)) (q (w 0xbc075800300b2 0x40c41240038032 0x1d63b980a080b3 0x184c03a81a90131) (w 0x9842758287023e 0x22c4d485910bfa 0x1acc1198059010a 0x10dc23085d30c42))))))))) (q (q (q (q (q (q (q (q (w 0x53c24a816e80eb 0x1d43a94091823e 0x23644398761005e 0x6a413b40758012) (w 0xb544b08613040a 0x236413085910122 0x20143d7802f1012 0x643bf800300ea)) (q (w 0x2aa03ac0eb09fa 0x10bc148805700e6 0x15e4ac874f07ce 0x1d8421b821d00b1) (w 0x1dfc004801900ae 0x1d82048c0750006 0x1ebc3cd80570092 0x1dfc03a80030122))) (q (q (w 0x162001c0090032 0x2c40014009886e 0x1fe2001c6750b2e 0x80c364401984f6) (w 0x2e8c12a86aa8093 0x1584037809f0f1e 0x1d443dc87b30f52 0x174c35986770f62)) (q (w 0x287c2c440578006 0x12ec2d689f880b3 0x8ac109828911aa 0x1df43d289a912c2) (w 0x1d62e98621102e 0x16243a6829d143d 0xefc16a89a91086 0x1d44b085611796)))) (q (q (q (w 0x188402b80fd03fe 0xc28b85d30d7e 0x162414e8afa80af 0x26a44b088430b16) (w 0x1d9c406856105aa 0x1afc02b80758f5e 0x15e28b85d30c42 0x200c57880bf115d)) (q (w 0x2ad423e82168123 0x2441c385270a5e 0x222a048c7b905aa 0x120c3c28441088a) (w 0x24b204ac5d30d7e 0x24bc2bd88c70a0e 0x1e3c5d1852f088a 0xe1c04f85270422))) (q (q (w 0x1ecc2b080950f5a 0x145c26b87b10ea2 0x2662e986b30c42 0x123c0e787630bb9) (w 0xbc42c484a9053a 0xb544b089a91086 0x174c35f86210ac2 0x149c29780508143)) (q (w 0x24404c80a1070e 0x174c35f851709ae 0x188435f80750006 0x14602b85170ba6) (w 0x231c29886e70791 0x18d4429806f130a 0x180c30286070c02 0x1104376827480af))))) (q (q (q (q (w 0x24bc108857b05be 0x15c11882610522 0x210c282854f00d2 0x1acc34686a90d2e) (w 0x1b3c5cf862b0cfa 0x15843e4884f0ba6 0x1ed43d98ab90b22 0x15e3d887510f72)) (q (w 0x1d60d285330a3d 0x123c14c829d00b1 0x258417888690d7e 0x1663b982d50ba6) (w 0x1e743a685050151 0xa7416c8a590f3e 0x123c24682910532 0x16435986bf0d1a))) (q (q (w 0x174c36782f110d2 0x1dfc04f856105aa 0x3ac001805100ae 0xe4c1f980a880af) (w 0x210c28282d90312 0x1a3434b88690d82 0x213c31086b30d7e 0x1b3c5cf82d512c2)) (q (w 0x203440385611096 0x20243d78767100a 0x3ac0288057119a 0xc2a028c5970006) (w 0x1ddc2ee405792ae 0xe7443482990312 0x1afc2c481cf0d82 0x1dfc2b082d50ba6)))) (q (q (q (w 0xfcc3e7405992c2 0x206c266884f0a0a 0x16241ce81cf00b2 0x1afc34681890532) (w 0x258443486c10d66 0xb542b085d30d9e 0xc028877f0f6e 0x166246827480a3)) (q (w 0x1f9a048c16710ed 0x165c40340998776 0x19bc24289548143 0x16a432c40a98f92) (w 0x14411c40ab87ba 0x11b424380aa80a3 0xe41ba84b301be 0x16c407b800d0cde))) (q (q (w 0x9b2055c8250f92 0x168a057c8bf1722 0x22429b86df0122 0x24605e80b9015e) (w 0x217c2cd89ff1309 0x174c3108843006e 0xe4401280e48163 0x226a05bc08b0762)) (q (w 0x3663bf80d1813e 0x36e27084df0b11 0x19dc23489651625 0x120c2e885cf0cd2) (w 0xaa448888a081cb 0x2cb4045806a81d3 0x16c41be833d06f6 0x1ae3e4866f0cc6)))))) (q (q (q (q (q (w 0x21b41dc804b137d 0x12c46686fa8097 0x2dcc1b8806b14f6 0x5dc26b87c90cde) (w 0x1d9c075869d0006 0x6c3b0811b100a 0x3ac54881db00a2 0x200a025c0510236)) (q (w 0x24ca07dc81d165a 0x210459687ad05aa 0x276c07d843b0866 0x1d8407580ed178a) (w 0x174c35f811b0222 0x1aa41b787c90cc6 0x4c207dc01b0d9e 0x207440187e7067a))) (q (q (w 0x34a081c01b0ec2 0x2e4c40c82d50ac2 0x1d843d987fd1192 0x40c00d87c90cde) (w 0xc028804b01f6 0x34c0358abe81a7 0xdbc346876100ee 0x40c00d86cf0d52)) (q (w 0x34e00180510096 0x14406980550fc5 0x3ac11b87b681a7 0x3ec05f8abe81f7) (w 0x132205fc0510096 0xdc400d810f0f2e 0x1d843258b7308fa 0x2afc3e4866f0036)))) (q (q (q (w 0x14400180d3017e 0xdd4052404b8096 0x11ac11e858c817f 0x236c21d83ce81a7) (w 0x294078803f0072 0xe600d876108da 0x104c49b843b131d 0x1224243803908c6)) (q (w 0x19bc2d8866306f6 0x6c3b0833d0f92 0x3ec069801881f7 0x2a4416a85e5033e) (w 0x1afc402876701d6 0x1f6c3e4866f0ba6 0xe5c01c40198236 0x1a7a01cc4b306ea))) (q (q (w 0x132c2c4850503a2 0xf342ac855d0abe 0x16cc367868d0d66 0x121c24485170b22) (w 0x19bc2f2819f01a6 0x3ee2e986bf0f92 0x9c1aa8357062d 0x121c07d846d06e2)) (q (w 0x6c28b80d30912 0x1f2433785d30d7e 0x9e2f2819f0752 0x67c013878102e9) (w 0xb544ca85e50442 0x46c402886d1522 0x1a7400c85910b66 0x12c40580eb02ee))))) (q (q (q (q (w 0x46c0ed87af0006 0x165c40d401980a2 0x1fd400c40278006 0x3ac27e80508033) (w 0x34e21784068097 0x1062013c0270095 0x10bc5e140d381a6 0x2941b8840708e6)) (q (w 0x43c19e80d301e2 0x1f24331801b0ec2 0x19fc013875d0932 0x64028804b0222) (w 0x101c1f4870a804f 0x165c013809d096a 0x43c075804b0cfe 0x45408880030036))) (q (q (w 0x164c001c01900a2 0x17f410a824a8033 0xfe01f807c804f 0x19d2025c7d113c5) (w 0x1cc3c140198032 0x1f656589a880a3 0x109c21583e1026d 0x172069c2a9013b)) (q (w 0x45c1a2405d8646 0x3c604680890106 0x8c0e285a717f5 0x22407982f90dfe) (w 0x73407440fb8106 0x3a645083490552 0x116022859f0b6d 0x1eb204ac5610129)))) (q (q (q (w 0x10dc3bf411584a6 0x1f9c5e98bb88233 0x47e24889ec823b 0x184a09bc4cf0aa5) (w 0x7ec309414d8376 0x59e0bd861282bb 0x184a023c0470c25 0x7944d141718d46)) (q (w 0x5ee503861282eb 0x189a0beca290c25 0x1484309418383ca 0x63e51686128313) (w 0x184a0d3ca0f0c25 0xe3430941b1954e 0x70651886128377 0x184a0e2c1e5167d))) (q (q (w 0x22dc309415f82be 0x73e4438612839b 0x1e2a0e8cb470c25 0x291430941d583ca) (w 0x76e571861283b3 0x184a0eec2010c25 0x1c3430941e389f2 0x7ee5b5861283f3)) (q (w 0x2c52061c0c30c25 0x86430941e583ca 0x7fe00d876083fb 0x2020cac3230329) (w 0x224c2a240818872 0x80c54085030986 0x21a44a486b303fe 0x2f1c16a87470ba6))))))) (q (q (q (q (q (q (w 0x98439b873f0e92 0x7e40be42018006 0x3a622680e882fb 0x1de4101814b0399) (w 0x4520c4c2010312 0x19dc5e788f30056 0x1b9447185d310d2 0x77c1d480030daa)) (q (w 0x45614882010312 0x1b9444b802b0bb5 0x1bc355820d0a0e 0x174c4348677179e) (w 0x1ec43d987a90ef2 0x4540fb82910ea2 0x77c3d741158402 0x41208ac291022a))) (q (q (w 0x41605682b317b2 0x5f400b81270489 0xb7c102894882fb 0x21dc13780610b4a) (w 0x195c30885070ada 0x5ac2c888970ee2 0xa443a887b10f66 0x416082810c8313)) (q (w 0x21dc1378073011e 0x81c2c8861102d6 0x1b72086c2911292 0x15b4102810d0ede) (w 0x225c32b894909ba 0x43616a8291086e 0x7fc21b810f0312 0x8042cc811502fa)))) (q (q (q (w 0x4e208ac77f1136 0x2584323820b078e 0x1bdc023893e8273 0x1e1409c872d1006) (w 0x4e640b877d114a 0x1cc04782070209 0x1844137894904d6 0x165c02541058b22)) (q (w 0x136c2a74115822a 0x1aa4109818989c2 0x8ac28b81cd8d9e 0x643a341df8f6e) (w 0x1cc056863e8033 0x9c40ea85390e16 0x9845aa82d502fe 0x164430887b70456))) (q (q (w 0x47c24180c482ff 0x170c2ee805f156a 0x14e410282070512 0x7bc13883bf0cf2) (w 0x1f8c16a89611352 0x5fc3bb881b16aa 0x1aa40c4801901d6 0x188435f85fd0c22)) (q (w 0x174c2c886cf0456 0x9840ef880b0f6e 0x11f448340198a2e 0x294c29781e1156a) (w 0x14e40cf80ad0a52 0x1b411582d511aa 0x422075c01909ae 0x14e4056811f83f2))))) (q (q (q (q (w 0x43c075875305aa 0xf5c09b417f8032 0x16ac2d1859b0d12 0xa240b58169026f) (w 0xa543c48271051a 0xad40a181a1015a 0x62416a88d50a72 0x1aa407587530456)) (q (w 0x164436786110b66 0x145c00c81ff02fe 0x73200cc1150b2a 0x289c4f140eb8456) (w 0x2f5a00cc01904c2 0x620a1c23b017a 0x171a00cc1150b26 0x21c04780c5000a))) (q (q (w 0x16cc3c48617056a 0x23c3b040058b22 0x6402e89ea822b 0x5fe21b877080bb) (w 0x73600c802f0c3d 0x5f428b80eb0ea5 0x172075c1cd00ba 0xc2202ec0eb0b2e)) (q (w 0x185c5d6830503da 0x6240a0894d015a 0x1aa4039808713de 0x164436787890c22) (w 0x20ba075c22b03fe 0x18ac30885b30e56 0x984018417d85aa 0x7dc018c01909d6)))) (q (q (q (w 0x2d441c280d2839b 0x372049c02b0126 0x17c04984cf022a 0x79c2d582710d12) (w 0x8141038289033e 0x26a446a86f70de6 0x30408082d51356 0x7343a4877d101a)) (q (w 0x18442d986a90312 0x212c2c886cf0c42 0x145c13080310456 0x17400c802f09d6) (w 0x8d2018c7f50cea 0x5a413840938036 0x5fc39f40c1811e 0x3760ff829101d6))) (q (q (w 0xa2415a81a1026d 0x3ac16a88d5051a 0x62406e87490efa 0x18442d986a90182) (w 0x7fc28b85910d9e 0x13ac13080930456 0xc402e8019005e 0xbe0be85908033)) (q (w 0x65433a85970031 0x9845138a7e8033 0x10c444440198032 0x258443486bf086a) (w 0xc616a85d30f0a 0x6600c85930095 0x50413e80bb0099 0x1644308808d0266)))))) (q (q (q (q (q (w 0x132025c22b03fe 0x42c08480ad00e6 0x163c40d404d821e 0x1884497877e80bb) (w 0x8ac14140938ba6 0x1d4c0fc804c8177 0x3061fb853a809b 0x42c03981c30a39)) (q (w 0x376087801903f2 0x237c21a843100a5 0x23c0b4826e80a7 0x8ac181889c8203) (w 0x25fc28540eb81d6 0x1d4c16a80928217 0x45633a85930127 0x14e412785c90189))) (q (q (w 0xb540258005109a 0xf5c03b81ad067a 0x1d42a7855314f6 0x133457380d703fa) (w 0x1340bb8b3310da 0x7fc087867504c2 0x1aa434681150eea 0x6421e86970d9e)) (q (w 0x1d4c05d87530456 0x19d42cb80190eea 0x12e001861e800b 0x1d82026c6750b26) (w 0x200c2478a2f00a6 0x1ab406084a90b16 0x4e437b820b0bbe 0x1bcc144828d03b6)))) (q (q (q (w 0x26a43eb877d101a 0xb5406d8bcb12c2 0x135433a826112ce 0x174c35f8621000a) (w 0x164c02687530032 0x23da029c7f50cea 0x203413280ad0232 0x2f2c4d488d517de)) (q (w 0x1354517876105aa 0x18844b381a9000a 0x1d4c13080190ba6 0xc43b0400580a6) (w 0x28543f988030056 0x2f2c57f880d0efa 0x98400282d501b6 0x16cc2e986bf0c42))) (q (q (w 0x14c3a980190b22 0x165c33a8593009a 0x14cc4ef40058cea 0x62c32b856d041e) (w 0x13c5408437105e 0x1a745e3872f0e82 0x1884130886d0e7e 0x1dd40ff85d30d66)) (q (w 0x23e40ed8bf28063 0xc4027c0dd0522 0x642c886110cea 0xc63a98003000a) (w 0x9bc006801d0b35 0xbe45f7822913f2 0x98c46a82d702d6 0x2f1c397874105aa))))) (q (q (q (q (w 0x16cc308826102ee 0x41200ec1a90b22 0x14e0ff810f02d6 0x14c403810d1039) (w 0xb5406d8263060e 0xc3a98031003a 0x7fc08785d30d7e 0x164c00280190eea)) (q (w 0x1633a85970cea 0x1d446a84cb0501 0x157c2b6820f034a 0x10dc0c587710afa) (w 0x174c359812d1502 0x29a40ff843d0d2e 0x1d1439787411416 0x9843a98bc70e92))) (q (q (w 0x19d42e986210006 0x19d200ec0930032 0x24c3088597009e 0x7600e86750b22) (w 0x58c44b818b10fd 0xd741ef40318526 0x8144ff86910c8a 0x14e3b58278809f)) (q (w 0x58c137877b03e5 0x13c4a4836100a6 0x18442fe84610196 0x2a043e486630b22) (w 0xa442be856b0ada 0x112027c5d30d66 0x21c3768b9d014e 0x7cc0d584cb011e)))) (q (q (q (w 0x58c018817504de 0x20fc4a480530302 0x15ac02787ad06c2 0x8442be85030ada) (w 0x4943d5812d1502 0x1d443d8806d0f5e 0xc00284eb04c2 0x18442fe85d30d66)) (q (w 0x1a5c3e486630b22 0x7fc00d810f087a 0x24c00c8775003a 0x40438340318522) (w 0x1a24022c4d10252 0x2fbc06d81450b56 0x235416b8205040e 0x6a4017826305aa))) (q (q (w 0x1427582910062 0x16cc30885d30d7e 0x1dd400e81ff0b22 0x112017c0930032) (w 0x8141038bef0bc6 0xb5c07589f9060e 0x1df4593826305aa 0xbc3dc88170e92)) (q (w 0xc00284eb0eea 0x642c885b30c22 0x1fd400e809303fe 0x1d3c001c6750b26) (w 0x662cb8a64800b 0x7607e85971135 0x1402588d90fe1 0x253c3e38770800b)))))))) (q (q (q (q (q (w 0x21bc201402f8ac2 0x161db80048063 0x1f2022c0030f45 0x1edc42586210fa2) (w 0x1fc40254045808a 0x12c2025c0030e9e 0xa9c545404f85b6 0xc3a7806d81ce)) (q (w 0x1f44022804b0b2a 0x1d642989fe808b 0xd43778b670db1 0x75a01ac5910bfa) (w 0x12a03ec7c90cc6 0x382025c0450b26 0x1e4c3e28045013e 0x1da2043c0030096))) (q (q (w 0x19dc59d85750ebe 0x225c2e9829f1562 0x256c3eb8503086e 0x9643b080870a1a) (w 0xcac1918045009a 0x1f1400280030f26 0xbc3e0408f8096 0xa7c59d87c30642)) (q (w 0x1acc2bc855f112e 0x256c281808f0ba6 0x10dc002832b0646 0x21c28687d70f8a) (w 0x13412c8761008a 0xbe001804b0f26 0x6a409781350069 0x2cec01787cd11de)))) (q (q (q (w 0x164414f8ab10bfa 0x5842818437112e 0x944280895b0fae 0x9643b080870a1a) (w 0x1143e2808f009a 0x1e4c18e832b0646 0x12c3dd87a70006 0xe0228597000a)) (q (w 0x28c30f40058556 0xa017c0031302 0x19b433f403597d2 0x63c06680458406) (w 0x12e001814d006a 0x12c4da80cd17d1 0x2604001404b8006 0x21e1718002809b))) (q (q (w 0xa047c1b90005 0x3340014093829a 0x28e0678002813f 0xa05dc0c90005) (w 0xb1c00140c1858a 0x3261658002818b 0x8c2065c0050365 0x140d740cd800a)) (q (w 0x35e07f8002819f 0xa06ec2e50005 0x1436940e19176 0x3ae528800281cf) (w 0x25e207fc1a70005 0x56c0014101800a 0x43612d8002820b 0xa08aca6b0005))))) (q (q (q (w 0x1425b4119953e 0x31e00280c6824b 0xa014c0290005 0x2a94001412d838a) (w 0x4ce1648002825f 0xa09aca010005 0x54c0014137975e 0x50656680028273)) (q (w 0x24a20a6c1d90005 0x280c0014153800a 0x5862a3800282b7 0xa0b4c9030005) (w 0x774001417584ae 0x606161800282fb 0xa0ccc1990005 0x4f400141a183f6))) (q (q (w 0x6961518002827b 0xa0d3c0050391 0x30c00141a9837a 0x2be00280ae8007) (w 0x242061c00501f5 0x5c40af4005800a 0x18c52c85528123 0xba07dc08300c2)) (q (w 0x16442ec817b005a 0x56c0828090805f 0x1a0c4e580ad005a 0x13c0a5802e820b) (w 0x4143a7402f8b32 0x1d842c885d90c3e 0xbc02584d50cca 0x2f803e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,71027601888060108265750559),(2,231980593754575915399220515360751206622569535277096987),(3,1179664),(4,66193153172863779785138198),(5,247603725516224686323537100806),(7,517972787932028935),(8,554663028300166861996138160150),(11,171),(12,1085487367567679518),(13,1761313),(14,136355616964791),(15,1794219),(19,130869909538296972857040910),(20,1085496714423672977),(21,1008924524702572689),(23,4868347825002398622795706344521760),(24,1017933376916045938),(26,129205636644910),(28,470970902562487953751212804056548032897050),(31,10551893424771143294983),(34,11879546912),(35,87420906364974),(36,11878760480),(38,100066967896179),(39,136905305079841),(40,14429904919),(41,31738066351074601834184738),(42,1085480765128712223),(43,522476934429868064),(44,2454431560583520993458897400725538),(45,127243907144467899847467039),(46,1080992568865349731),(53,2454456319384417372527687511588895),(54,1121519465538183201),(55,123323420653510604347793440),(56,98967590625448),(58,247617327739620395211049787426),(59,1612415116274950179),(60,50184320121860138040179832348880232454),(62,69521278336062065973321750),(63,856729468851260307425831886874),(64,74961444114490435496763417),(67,12685058205),(71,15772000427),(72,810742502336348206),(73,15771983918),(74,36574249271916028324700192),(75,131956429013025),(76,1117001568769474638),(77,14161666199),(78,69823546729544850326700182),(79,14698127515),(80,132506587021408),(81,14698143899),(82,463918595677175822),(83,2028456387322359838346022978994186),(84,3579078221298399395855),(85,2312459641490933091725371234312218),(87,3456780221381424596885025958611646686370643986),(88,2454419164255842100553733996929030),(90,127005942538286),(91,3724368742833768260376478351312103170503753742),(93,10671595675),(95,3948067152569081389070),(96,12617924778),(97,262474420197709230964178378775),(98,12617924762),(99,27202085446041802861789190),(100,11946770586),(101,1342130966025822218),(102,1378131176279400466),(103,1342097980676988938),(104,126458871079033),(105,69823546725035202713952406),(106,132503030603822),(107,11611234350),(108,136354878718135),(109,25502195772),(110,12684992669),(111,409868250168680467),(112,10671579226),(113,968387732626915470),(114,86748360332894614919053338),(115,1697298636805591089158),(116,64987400675173820775186546),(117,120409141100703),(120,193140409412957761349448032266),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,916146359717950851494646571027),(126,136354878382177),(127,1058470171877425198),(128,168229104672791),(129,5030607102133806601611902011580447),(133,297137347420929252496962289698),(134,12416622746),(137,123155771564063),(138,1117016964818460786),(139,1472695771055865862),(140,100617327837352),(142,871584749101432031530571120672),(143,8264862008383767953441),(144,409845160357314579),(145,85771571437601),(146,65889777709046191922167814),(147,1085460979356147758),(148,58830448975883),(149,1085481321059459118),(150,128655880831023),(151,120960977551517),(152,68006320514335243818508319),(153,986388935117963421),(154,120410617757855),(155,100617461899414),(156,1441281077133295648),(158,129202952192046),(159,35),(160,1117010368419577970),(161,17614299425298374266200186856432459803),(164,1040455773166624962),(165,1589419),(166,1058433333136572462),(167,227),(168,14905419600110310195234),(169,16322417255883433553510406),(170,1589421),(171,1589429),(172,132503030833198),(174,96768433111086),(176,986405979695603827),(178,255045873156951779398740230154),(179,127005875298350),(180,120408470012063),(183,136352462438514),(185,10847144912192706764806),(186,66497856874319423049252979),(187,1035951070201561121),(189,1035927981263011886),(190,1085493966248714286),(191,544998783340699704),(192,123709756686493),(193,8523413693780991590447),(194,1612345298024603689),(195,1085487363003785247),(196,203417369485362),(198,132501755527201),(199,106664440447022),(200,1053963823470993606),(201,1042420474522404676952757035030),(202,1925315),(203,11806789998964069744672),(204,14429708334),(205,9150666051479267647654),(206,8892371075658583056529),(208,1058472368484237358),(210,15033172029),(211,7342497225312352008637223834566662),(212,124258908282994),(216,1085460978416599086),(218,614088989689704316686761353303),(219,127243907144467899847467030),(221,70730646931632093517832238),(223,2332724721747608004249684594130975),(224,13020561454),(231,932333094467485742),(232,716156463458951214),(233,74961001415156162498355282),(241,596757828733772546724601143342),(242,127006680727599),(248,517972787999858726),(249,1360113478899384334),(250,1360112928808026126),(255,704545),(266,166029410197518),(275,9150593966938469662752),(285,53332421525578),(287,100067639189619),(293,1072086298937728802744458010638),(296,1040455772025577518),(309,1396146674501828646),(311,1396146674501730326),(312,1396146124410372118),(313,131956427989023),(314,299613227610234533879222730786),(373,6936868843000473018281953585455155),(376,4464548965583128100895),(377,129207784546474),(380,463901001343385614),(381,247715023680618510),(383,109412029908202684592807978),(394,4243233072146943696927),(396,2028471242300489109506482273075206),(419,12027736546106405347334),(439,1666451723256750181),(443,12765556771658379026443),(445,856757880895007686586643243027),(449,1085496716705767594),(450,1085496717511073962),(452,119860593524939),(453,1053962723422486682),(475,249),(487,2028466291749516060052333485178886),(493,12470404365078758055954),(497,6714970653592272502815),(501,117661972979827),(502,995415927595483293),(504,282280555386464868729455443995),(509,130872971697813208642543630),(515,1013430327178428573),(525,1540278906820018198),(542,416),(563,1558296054712647754),(565,1558296054712582170),(566,1558295504352788506),(572,86445391152337695801597966),(596,63778184716348),(598,986405979695562867),(601,12765628834750780792858),(605,355810211233259542),(615,194620672491619),(618,15705358563),(619,15436898419),(620,15705333875),(625,101),(638,15033679905),(642,113652235457531251960594505),(646,136905372786883),(648,355810211233259546),(652,1441218403963764753),(661,123314123386406114666217497),(666,6288161063098064325695458599387167),(667,14351814606019314769930),(671,8265069173412978876431),(691,156546838469044241108743050036489664741382),(712,432),(717,1751918947952836614),(718,1666398390298755122),(723,1823976541990764550),(724,1841990940500246534),(725,15089887040847405711394),(727,3481903),(728,3514655),(743,3383583),(745,413),(747,247724370401951767),(748,3547423),(750,32947139636544433371283490),(755,3186983),(758,3186987),(761,3350827),(766,3547439),(767,10551947481160811274251),(768,3186995),(774,247723820377620494),(776,3547447),(778,1837534625711849512),(780,63779392602162),(783,1294366),(789,3547457),(791,2332742054721878788405404268511246),(796,1837523629186318408),(800,1666395090622799925),(802,3318099),(803,53332488683552),(805,517964540790104090),(806,3514703),(808,1884262),(813,1117015865104793657),(817,3514711),(821,17594266599438),(822,3221487645),(823,3514715),(825,101711335620639),(826,240),(830,3514721),(831,1277980),(833,10551929453568162258970),(837,264949393471234821048244518918),(838,3449191),(839,3481959),(843,3416427),(844,1558298803491651610),(846,1117015863494377505),(851,1117021357562339383),(852,3449203),(853,123617129618051872816644128),(856,396364600662482975),(864,66528171753532),(868,4026925088),(869,819742001720664094),(871,420),(872,424),(894,1245208),(895,463901001410535438),(905,1292586425476907040),(914,4280131067192793563168),(933,175925618802717),(935,1490998),(938,14497112150),(942,1687630),(944,1753174),(946,1785946),(949,1842027227269890082),(952,66528171720760),(954,1917034),(956,66524144861216),(959,2031736),(962,53332421574688),(966,123159933321309),(996,428),(1001,481935743771099215),(1010,1117005965138223182),(1012,846816880043695580120248672326),(1014,15772237994),(1018,225),(1034,10469253151),(1042,17594266632214),(1044,127007485706326),(1048,2066251526631850197006),(1049,3449209),(1052,14942272545964605792262),(1054,1085494518957400233),(1055,31738066224962816346284066),(1057,175929981050912),(1062,517972787932479526),(1063,63779392733266),(1066,8633787858466026315806),(1069,1837523630058872904),(1071,14942074387581001416719),(1073,13892698183),(1074,517972787932512298),(1076,4026990624),(1078,123155906691105),(1079,1589427),(1081,127008023109826),(1082,1693419988063158328),(1083,1396182408629731366),(1094,3449143),(1096,3383643),(1101,1835104),(1103,1058470171944542378),(1105,14765744323),(1108,3449175),(1110,11437373169657520111647),(1113,9150593984536427307062),(1114,3416445),(1118,14430003350),(1120,3758489632),(1122,127008023109774),(1123,66528171884636),(1127,1117016966630621298),(1139,1116979576859156510),(1142,136349642858551),(1144,13208332681418425950255),(1145,129207314800782),(1146,58830449360938),(1149,3481963),(1152,108816532174561988472799270),(1157,113810124955694),(1158,1058466323049865370),(1169,120410617782426),(1175,1441218405239021600),(1177,63140784256101981538360194239906152476),(1178,16617195862012337906097615151594356742),(1179,47834259308566),(1181,716156463123382358),(1185,517963990832963606),(1187,517973337956999210),(1193,116004315774998),(1199,614085967264501865862003212471),(1207,30224916589484681816432654),(1208,1085494518957662409),(1214,1085496717980950733),(1229,8634062632476034154611),(1235,12618090908207934595091),(1241,118211594469399),(1242,10604478497),(1244,13893156939),(1252,13208413748962376736809),(1253,10551929453568162258958),(1255,13893156879),(1259,932332544376094766),(1265,16108052674),(1266,123155906756641),(1269,136355549864130),(1276,14315123789751940145186),(1279,14905419600110645796898),(1282,132503365746742),(1296,113259361722383),(1309,927848736225615887),(1317,9150593986729276547159),(1318,123158389186577),(1324,8634112154473641828406),(1332,132501755133982),(1334,1040455772025569327),(1339,7600878300365559554063),(1341,1008919576832491553),(1342,13208386729564038815782),(1343,16644587634),(1349,13020627127),(1350,1053965465220816927),(1352,1008926173902356513),(1356,1085494518957351078),(1358,1053965468711075873),(1360,98967590600871),(1361,1116992770998689846),(1365,8486430115490425069607),(1366,8265123242997524987979),(1379,123709554950237),(1387,213862125977699),(1395,111829881547431942942285874),(1397,123323642009937538569273382),(1400,1117012562409168989),(1411,8043600154838469697559),(1412,119311374639219),(1417,1585320401255989280),(1422,1117005969499996217),(1425,108203104088588605979025455),(1433,123155906789409),(1452,123158389833761),(1454,1035914782559707169),(1458,203417369329699),(1465,12765664862997775466522),(1466,9150638968851158327395),(1469,12765664863547799822362),(1470,3506223),(1475,199018785882147),(1486,465522895143708307142464802077541291606022),(1488,127007955992742),(1491,12322780866295170981919),(1493,1666398390298886194),(1496,1117025209343213601),(1500,12987052816778924843040),(1507,1116992773749678110),(1510,1080977170870165519),(1514,66498484090639526938230929),(1528,1558295504352813130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27c025c86f0191 0xbe017801f136a 0xb3430f86731515 0x21bc017814b0182) (w 0x2a8c2a6402f9136 0x2194410410594b2 0x57e5ba881c82b7 0x1d3c01682911061)) (q (w 0x24610180910c3e 0x7c0c782cd0091 0x30643780c08093 0xd2024c01f0092) (w 0x78a01acb33013e 0xcf44a9417181aa 0x2340b88a7b0716 0x21b40bb809f0c3e))) (q (q (w 0x7fc3a780351666 0xd6017817d0092 0xd4017859301b1 0xd611080c4805f) (w 0x12607b802d0341 0x1e7c3cc82ff0f29 0x6be3bc8734835b 0x176407b802d02f5)) (q (w 0x126072804882f7 0x3e4056802d0279 0x123c02c40e581ea 0x22d441985870af6) (w 0x188c31282df05ba 0x1584148813900ae 0x1663cc87630ffa 0x2b421483b30279)))) (q (q (q (w 0xdc4233846b079a 0x176444880e500e6 0x10dc36386bf0ec2 0x120c3928587085e) (w 0x14b429780590ac2 0x24c3bf84d70a52 0x1cc0748b0680b3 0x18843b085cf01ca)) (q (w 0x1e6414881390006 0x5ba07ac0930706 0x12404d814f0352 0x126049804b015a) (w 0x1d845dc817b0d01 0x2b407a84830092 0xbc33a80590096 0x164c30f80930efe))) (q (q (w 0x121c13a40498cea 0x20cc2c3857b0912 0x189416f82dd116a 0x196c09c80570c46) (w 0x135c29485610a5e 0x1dfc3fc8767100e 0x3a4384404b8126 0x173c072807300f6)) (q (w 0x4e400186210ec2 0x24c1c1804b0cb6 0x12439f85930f36 0x21b2001c02f0cea) (w 0x24c33a80030256 0x12626b80fe8007 0xbc001814f01fd 0x52c14881968007))))) (q (q (q (q (w 0x1dfc025c5910c56 0x18ac28c876a80af 0x111422082f10c72 0x1e1424183c50b22) (w 0x1cd43d287990dc6 0x5c402b874d0f3a 0xbc001867502fa 0x89a02bc6750b26)) (q (w 0x19d402b8593034a 0x19d40be817110da 0x27243b540578006 0x1ffc49784cd00de) (w 0x200c3b187fb0ffa 0x164431587990fb2 0x1b4434785d30cee 0x17fc1ec81a680b3))) (q (q (w 0x20840af87d3007e 0x17640258af10fce 0x16436888fb0b22 0x71c2f980ce8097) (w 0x6b42ff806f0952 0x1e843d287951546 0x176402c804b0f3a 0x23ec2e986770b22)) (q (w 0x2724355404b8da2 0x1d2439d885500de 0x1cd439787410e86 0x1a3c2e986770096) (w 0xc02b802f0da2 0x14055404b94fe 0xbfc057808d05ba 0xfc2ff81cb01ce)))) (q (q (q (w 0x176430888fb0ef2 0x1644368865b01be 0x20244068227155a 0x20143b387f90fb6) (w 0x12c3cd873f100e 0x164c0018057005e 0xe440640058cea 0x3bc03b8593100a)) (q (w 0x294337868f098a 0xdd43e486d10d62 0x2a4453d861f067a 0x7fc3a7877502ee) (w 0x19d40018057000a 0x20340688003805e 0x6fa001c00301fa 0xedc0014005886e))) (q (q (w 0x28c049804c8007 0xe60ad881c805f 0x10dc5dc81b70cf5 0x11f4026819f0072) (w 0x26c3a7837108ee 0x242c4eb83b900e6 0x66401780a30ec2 0xbc051899b0006)) (q (w 0x219201cc0030332 0x5840758371033e 0x201c4048227059a 0xc0cc802f0072) (w 0x43c0e7899a8073 0x664051802f0072 0x242c0a6402f8006 0x6ec01cc0490752)))))) (q (q (q (q (q (w 0xfe0018199005e 0x8ea024c0951041 0x1641e9804906ea 0x174c33b8761023a) (w 0xe436786a906de 0xf4c17540498332 0x12e3ed833d15ce 0x1e6c40387f91012)) (q (w 0x1b3c45486a90092 0xbc01c8761007e 0x6ea01fc0030332 0x2ec09140498332) (w 0x1bf403981d1020e 0x1d843a7808100fa 0x66401c810f0092 0x13041e981d2809b))) (q (q (w 0x1d840268a4b086e 0xe401f80490eea 0xfe001802f0332 0xfc403804b0ff1) (w 0x12436788a90d52 0xbc01c87750e9e 0x29fc00181990ec2 0xe6087811e805f)) (q (w 0x5a2017c0d9005d 0xfe001886f0296 0x126437814b0191 0x2ec0498045031d) (w 0x2dea022c0030092 0x2ec05680e10f1a 0x12401f87610097 0xc0cc87c90cde)))) (q (q (q (w 0x66402284d50062 0xe2022c003007e 0x1d843e4866f0096 0xe4022404b8332) (w 0x135401840398006 0x66409180470342 0x2ec022803f0096 0xe44d80030072)) (q (w 0x4cc04380dd00e1 0xc03680448063 0x6bc3a44003805e 0x1b2c3a58710805f) (w 0x1fd400140398e92 0x3dc00688248007 0x24da006c7c90b62 0x292c45983d3011a))) (q (q (w 0x1f2433187610fd2 0x1e6a022c863007f 0x27ac00140478a6a 0x5640ab80908097) (w 0x124056877f0382 0x63a026c14b0096 0x134025818d01aa 0x66c05a404b8296)) (q (w 0xc025814f02ce 0x20f40ab8070809b 0x13404980d709b2 0x2a6202bc0030096) (w 0x59c02b815d029e 0x136001804b009a 0x13405a814f0229 0x302001c0030096))))) (q (q (q (q (w 0xedc001404b85d2 0x52c0ab804a8007 0x12602480bb02aa 0x30c07b40038006) (w 0xa24135404b8cd6 0x165454e404d844a 0x16c410a804a80af 0x12e36885af0f92)) (q (w 0x13dc26e81470161 0x20c071833909ea 0x5ac368868f00e6 0xa44137803d005a) (w 0x22340b585170096 0x9ba02cc0030d9e 0x1343bc89f90a6e 0x223458e87dd0eb6))) (q (q (w 0x1b601b80430d9e 0x1643b082911159 0x5ac367888d00da 0x1dfc00185170096) (w 0x1c61b2805280b3 0x15f202cc0590ca1 0x1acc497857b00e2 0x21da038c2910c42)) (q (w 0x1b3c166888d006a 0x1d24365816b10d2 0xd600180590e86 0x1e645d3890d1639) (w 0x13bc41c80250af6 0x1d340b6816509da 0x32a012c7a50f3a 0xf3401281f50046)))) (q (q (q (w 0x180406686190a9e 0x8144ff89f90bda 0x19ac07b802700be 0x16443ce874d0a2e) (w 0x1acc3e4864d0b62 0x1aa436885af0ba6 0xdc406f40258d9e 0x2c447987990772)) (q (w 0x94016803d14ee 0x2a8c2e986211086 0x1e743cf87350f4a 0x9600180350e9a) (w 0x9e112828b04d5 0x169c4e484dd02a1 0x6ac0d184cd1646 0xbe402580fb0112))) (q (q (w 0x1a3c2d7866b042a 0x5ac01386a90da2 0x2baa01ac6cf111a 0x2240c581ab0b52) (w 0x19ac37f82f901f6 0x5ac27986cf0d52 0x15ea02cc6d10d1e 0xa44058807789ba)) (q (w 0x1aa42e986b301f6 0xd401e85610d9e 0xa44137826b028a 0xd60b586cf111a) (w 0xce401680430131 0x57c41088f100b2 0x1b4434780350efa 0x1de41038070806b))))))) (q (q (q (q (q (q (w 0x1dbc407881d0ac2 0x16600185d3006a 0x3c29980210015 0x2e17c894711ea) (w 0x1a2c00a8bc704dd 0x153c013822d0016 0x21540b589c911e2 0x1d0c47387490e8a)) (q (w 0x1a3c02c872f0e82 0x1b3c354888d0da2 0xe7418c400b8006 0x54c12386c10b12) (w 0x54426400f80d2 0x3dc094800f02da 0x1afc3e485b10cd6 0x141436786a90a9e))) (q (q (w 0x174c35986d10d1e 0x91c42d86c0801f 0x165c0a985a90f36 0x1a4007803d006e) (w 0x2a8c3d0854f0a0a 0x1cd40828a590f4a 0x2c3a6879d0f3e 0x1b3c359868f0d52)) (q (w 0xc01285d30da2 0x68c085400b8cea 0x8637f82f90316 0xd740c585a90c29) (w 0x21340f881f3002a 0x19d42c9800a804b 0x9e18386fe8017 0x1542cb88f30089)))) (q (q (q (w 0x6c013802d0086 0x234367888d04de 0x1d3c001816b03fe 0x11633a800b0b26) (w 0x11402ccb5d0141 0x2402022c00b0cea 0x1a9c2668291030a 0x9c42f86930b26)) (q (w 0x9bc1388145045a 0x7fc3a7808d02d6 0x1b3c44686d10d1e 0x19d402280590006) (w 0x5fc53440278016 0x164c0ff87490d96 0x2e33a800b004e 0x1c2013c35d01e1))) (q (q (w 0x164c3f340458ac2 0x1a63ee875b0162 0x200c460859700fd 0x136c29b80b113f2) (w 0xce41b888f1028e 0x13447983bb0772 0xb4006816b0b26 0x19bc28b804b006e)) (q (w 0x2234368868f16fa 0xc41280830d9e 0x2094006808300d2 0xc28886510096) (w 0x12e28b800b015a 0xdc439e801908d5 0x2b4296889f0033 0xee2034c4d70016))))) (q (q (q (q (w 0xbe401688f30032 0x2b40018069033e 0xe200cc7430016 0x14b41c4809f0b26) (w 0x2c17c819f05e6 0x642e9862109ae 0xc3a18b7d0cde 0x8b42d340398096)) (q (w 0xbc5e389ff04d6 0xe401d80410b26 0x223402680190e76 0x5ac5be86cf0cde) (w 0x12c39787410e86 0x1a6450240198006 0x23cc1dc879906e2 0x16c433780f7005a))) (q (q (w 0x1cd42888b7d0f2a 0x2c05680030032 0x9c279401993c6 0x1a3c3bb805d11e2) (w 0xd2013c16b0da2 0xc00c86510b26 0x3dc01b8651004e 0x2c0568511104a)) (q (w 0xc00c87c90b62 0x153c116868a804f 0xbe401085611392 0xd7436786a90c82) (w 0x1a3c591816b109a 0x5413740358da2 0x223401080350d96 0x1aa432087410e5e)))) (q (q (q (w 0x5ac426835d0d9e 0x86368868f1646 0x148c0f48593005d 0xb41dd873b075e) (w 0x1b4442a88fb0042 0x5ac3a2884d0672 0x6401387470e86 0x164c3d140218006)) (q (w 0x1e743a680b10f4a 0x209400680f701f6 0x176435480210e6a 0x6405685910d9e) (w 0x20a200cc0030016 0x862c885d90d06 0x1f9c03681eb0ef1 0x175c0f940278086))) (q (q (w 0x1d84046866a806b 0x27fc26786408073 0x208a025c8390d0e 0x81c3bb8813008a) (w 0x1363f185d307c6 0xf340fa82690aa5 0xe1449184cb033e 0x1aa42c885fd12fa)) (q (w 0x1dc4387405d8d9e 0x274069842f11da 0x176039800300ba 0x12e40b804b1005) (w 0xa442b080770089 0x81c359804b00d3 0xd410a80ad00ba 0x16c42fe86a901ee)))))) (q (q (q (q (q (w 0x174c367807b0112 0xc33587c90b22 0x164c01c851709d6 0x11610380448073) (w 0xe633a80390031 0x1d043978045005d 0xedc017c7490ba6 0x6427580030072)) (q (w 0xc2c98bcc808b 0xc013804b808a 0x12c0174045808a 0x642758003008a) (w 0x27e4144874a808b 0xdd429b80c70097 0x10ac19c8ba706f2 0x204c40f870b08ae))) (q (q (w 0x20c0398215006a 0x18ac326808900f6 0x16c44e5876101ee 0x16442fe866b0f92) (w 0x2f343f18003008a 0x13ac026405d8006 0x13600c805d0006 0x1cb409d83ed17a9)) (q (w 0x18ac434874b059a 0x1a2c0fa405d8b22 0x1c6144826700db 0x20e4401805d01a5) (w 0x1c443482dd13fe 0x208440b870f0dee 0x1ec0418073042a 0x16c407b80ad0112)))) (q (q (q (w 0xd410382090f92 0xc2c885fd0cd6 0x13ac01a820700d2 0x85433585d30d66) (w 0x164c2c885fd0006 0x16c44e5876112e2 0x164c01384d90f92 0x1140018019009a)) (q (w 0xba01ac747004f 0x13ac01a802f8b26 0x9e01380030032 0xd60168019118a) (w 0x4841a38b65022d 0xfc525835b081a 0x1d8436786a90022 0x166c025866c8023))) (q (q (w 0x106c1e98763024a 0xce41b78761134e 0x3cc4e788f3006a 0x84331862b0d52) (w 0x9c3e485910d9e 0xf401b802d0032 0x2022010c0030072 0x2c201ac8210012)) (q (w 0x244028047045a 0xdc401a8b870efe 0x10f430886970772 0x19ac01e802d0b22) (w 0x13640c18761011a 0x262cb85930006 0x1d8404683a90021 0x242cb803d006e))))) (q (q (q (q (w 0x19d42c984eb0cd6 0x13640c18761011a 0xc00c80270042 0x2401787470013) (w 0x1d3c00c84eb0006 0x16441fd84ba8013 0x23c55040118086 0xa14064810d02f2)) (q (w 0x3c427401984fe 0x179c0b9806c801f 0x153a010c20713f2 0x210c2b089f915ae) (w 0x6411081890efe 0x1aa403980ad042a 0x1444008862b0bfa 0x13ac2c886cf0976))) (q (q (w 0x1e200cc5170086 0x27fc4fc85a70bce 0xa013c215040e 0x36c03a40198032) (w 0x20fc2bd83010d82 0x174c35f86b30782 0x15842c8862b1086 0x7d428d854e805f)) (q (w 0x5400980cd174e 0x564fc80210c02 0xd600180510975 0x2b43fb899b0369) (w 0x1fac0458020806f 0x210c01788051012 0x8540088035006e 0x144431585fd00be)))) (q (q (q (w 0x98400c85910976 0x10c00484eb076e 0x32c0fa40198006 0x17b400080130043) (w 0x81402f89f9004e 0x1f2432680148003 0x17f410a86cf0d52 0x62009c0430b22)) (q (w 0x563ae86750b2e 0x2c403380650b39 0x1aa4412866b007a 0x18c30c40198d9e) (w 0xf4058402f80c2 0x92c4218000806b 0x854315880f103a 0xcf405b40018bfa))) (q (q (w 0x3f4406403780be 0x177446340398b2e 0x16741ed832507e6 0x27e43228601019a) (w 0x92c102820713fe 0x18ac42185fd042a 0x15ec1808010807b 0xdc01e84dd01b6)) (q (w 0x1acc3e4864d04c2 0x1b3c35485d30d7e 0x16442fe8043042a 0x158425d851100be) (w 0x5942f680208023 0x854125820513f2 0xd040a940218bfa 0x137426d818909e2)))))))) (q (q (q (q (q (q (w 0x210c00885ff0042 0x85402f80010072 0x98402184bb0a22 0x17f431587c90b62) (w 0x1b3c354868d0b22 0x15e2000c5170006 0x16742a7840f09da 0x180401e81f5019a)) (q (w 0x844fc80bd0046 0x1f242d880f70496 0x1aa42e986b30bfa 0x164431588430d9e) (w 0xd4008c019005e 0x1f9c3f28019005e 0x43ef87dd0eb6 0x600182610a2e))) (q (q (w 0x18142a7810110d1 0x5942d3856905ba 0x4a4102802502da 0x208440e815f0496) (w 0x85436786a9102e 0x17c2c885fd0086 0x92a010c4bb0a22 0x85440788190026)) (q (w 0x17c2c885fd0086 0x3a009c4bb0a22 0x17f410a8011099a 0x54a007c5610b22) (w 0x62453e812902da 0x3c26e84db1022 0x842b088430026 0x12ec288821500be)))) (q (q (q (w 0x16442fe862b0086 0x4636786a90d1a 0x3c00c802f0069 0x1f743ad87e70fca) (w 0x5400080110fbe 0x241308003076e 0x1bc53440018cea 0x814103800f8b56)) (q (w 0x3a008c7410e5e 0x1b2446082df053a 0x19f431588430022 0x1cbc33a87c90b22) (w 0x1d24001873b0e82 0xa000c001076e 0x2c4c401400f825a 0x7c3f64011901a))) (q (q (w 0xd7c0a14013870e 0x441e9864b0862 0x19f4406880315e2 0x9c4b740118f92) (w 0x21404580b101ee 0x17f43e485b10032 0x562c8862b1086 0x540a281471755)) (q (w 0x1d84009836f0022 0xc36786a910e6 0x145c27583a904c2 0x13640a440118b2e) (w 0x21405840138022 0x3dc3bf813f09c6 0x1d840568825001a 0x1f242d88003001e))))) (q (q (q (q (w 0xedc00480110026 0xedc00e80010cea 0x630f86750012 0x14945364009809e) (w 0x21c19c823f0192 0xf340978175126e 0x27c2cc81810932 0x1d3c046810f0cfe)) (q (w 0x444004800303fe 0x2b1c233400d8002 0x24dc1ad833f0ace 0x43c40083d306f6) (w 0x1f2433786630b62 0x64c21788130eee 0x1f8c0ff808d0d9e 0x24006800f8b32))) (q (q (w 0x2627580010e9e 0x6c33f809f1335 0x3600081110012 0x165453d83151521) (w 0x3c00081ff00ae 0x43a78009001a 0x14c499400989d6 0x22b4219843b02c6)) (q (w 0x1a7432d805b10ea 0x46c27588050b26 0x1d3c046860d0222 0x165c02a804303fe) (w 0x1b3c30886b30d7e 0x423085910ba6 0x2fc2006c0030012 0x3e19f80a7126a)))) (q (q (q (w 0x164c00784331761 0x2e405e893706de 0xf4c4a1866f0d52 0x61c3e486cf05f6) (w 0x154021860d001a 0x23400d80030012 0x2600081ff0e9e 0x2aac45685951639)) (q (w 0xbec30880430a7e 0x1d3c046811b0b22 0x2b4001800103fe 0x1322004c0090016) (w 0x126400d810f1612 0x444139867f0302 0x2054000400b8002 0x159c1fa8466801b))) (q (q (w 0x24dc1ad833f001e 0xf4c3e4866f1286 0x159c19d8130801f 0x3c076808b08da) (w 0x20041e9837b06ee 0x19bc33185b109d6 0x1aa41b787770f92 0x9cc00d81ff0d9e)) (q (w 0x463f180010016 0x31408c808f1335 0x27c0ce80310266 0x6c2cb8b3313ca) (w 0x4dc5508ba08027 0x3c54680730052 0x2ccc4f2819d062a 0xdec1e9837709d6)))))) (q (q (q (q (q (w 0x19bc0c380550b62 0x1aa41b787c90cc6 0x63400981ff0d9e 0x17f410a85970036) (w 0x4402a80430b22 0x2600480010006 0x10c05283710959 0x5dc5998a7b013e)) (q (w 0x101a007c1ff0036 0x340c083eb07fe 0x400d810f001e 0x1a72006c0030012) (w 0x29ec548806b076e 0x1b3c354836f02ee 0x206a007c01b03fe 0x1654400810300d6))) (q (q (w 0x6c36786a906de 0x340ff8777001e 0x463f180010012 0x17f410a8131001d) (w 0x10c00681870b22 0x4402c8055067a 0x40ff80030012 0x2627e80008007)) (q (w 0x1322006c0970001 0x26e45b9400f8322 0x3c217894301da 0x19bc08781310672) (w 0x1d944f181ff0f92 0x2c0008003001a 0x42cb80088003 0x12400485970e8e)))) (q (q (q (w 0x3e2000c3b714fe 0xcac00040038e26 0x2e19080008013 0x2006c31d0001) (w 0xc7c000400f865e 0x4e19680008023 0x79200ac1950001 0x34000850d12be)) (q (w 0x26005800f0012 0x11ec451809f094d 0x440008013001e 0x6c400340138016) (w 0x1efc4d984ba8033 0x3400587bb03fe 0x44c288401b8002 0x1eec23d80ad013e))) (q (q (w 0x76000800b0022 0x1f5c5ac80050281 0x102c3e286750a1a 0x1ce400e87c30036) (w 0x1609f84e30002 0x143e180bf0f95 0x1eec51d801b003a 0x439c80150f9a)) (q (w 0x10bc0398002800b 0x1f1439c8755117a 0x4c3e187bf03fe 0xcc00c40038002) (w 0x433a87bb005a 0x44c07b4013802e 0x4423d80ad013e 0x94423c40198016))))) (q (q (q (q (w 0xdd405287cb16b2 0x1f242d880190f86 0x1f3400280130006 0x439c87bb002a) (w 0x19d42cb814f001a 0x11ac1f886468007 0x1f2c3c6862f0fa6 0x7fc3df80090056)) (q (w 0x1c1df83c10cde 0x1f0c1ba87c90786 0x543e68003026a 0x138c3e287bb0cea) (w 0x440058001027e 0x4d43c287c2800b 0x43e284370006 0x233a004c0110016))) (q (q (w 0x2426187d307a6 0x2943e5850d0fae 0x4d43e18375000a 0x543e687bb0006) (w 0x3c0a787c50cea 0x1600880010016 0x14ac05480b30b51 0x24ec01587030e36)) (q (w 0x1f0c3dd81ff0f7e 0xb43e28003026a 0x2c00084e3027e 0x12fc3e9400f8022) (w 0xcf41e083cf173a 0x243eb850d0f96 0xc09a87c3077e 0x543e687c90cc6)))) (q (q (w 0x138c3e287bb0cea 0x440058001027e 0x2ec3c684b28013 0x240878109015a) (w 0x288401d8041001e 0x4d43e18005005a 0x1f343e4866f0006 0x2c00087bb002a)) (q (w 0x1633a85970022 0x140938a4d000d 0x43dd86750006 0xed433a8597002e) (w 0xd0022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h40 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4129 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3553⟩,⟨Z522,(R Z1391 u123 123),Z2331,Z3764⟩,⟨Z755,(R u32 Z1617 32),(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z970,Z1880,(R u128 Z3109 128),Z4018⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2211,Z3614⟩,⟨Z588,Z1418,Z2370,Z3823⟩,⟨(R u32 Z791 32),(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z1025,(R u98 Z1937 98),Z3321,Z4045⟩⟩,⟨⟨Z319,(R Z1286 u73 73),Z2235,Z3661⟩,⟨Z637,Z1490,Z2448,Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R u128 Z2896 128),Z3973⟩,⟨(R Z1074 u69 69),(R u40 Z2016 40),Z3439,Z4083⟩⟩,⟨⟨(R u1 Z420 1),Z1341,Z2276,Z3721⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨Z917,(R u40 (R u34 Z1811 34) 40),(R u62 Z2966 62),Z3996⟩,⟨(R u82 Z1121 82),Z2091,Z3493,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4136,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1190 32),(R u98 Z2161 98),Z3572⟩,⟨Z529,(R u32 Z1395 32),(R u62 Z2337 62),Z3774⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u32 Z1628 32) u64 64),(R Z2670 u56 56),Z3931⟩,⟨(R u18 Z981 18),(R Z1900 u69 69),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4025⟩⟩,⟨⟨Z287,Z1247,(R Z2220 u123 123),Z3618⟩,⟨Z616,(R Z1446 u96 96),(R u63 Z2385 63),Z3837⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z1038,Z1958,Z3327,Z4053⟩⟩,⟨⟨Z335,(R u18 Z1297 18),Z2242,Z3683⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),(R (R Z2483 u104 104) u111 111),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2922,Z3979⟩,⟨(R u18 Z1083 18),(R (R u40 Z2034 40) u56 56),Z3447,Z4090⟩⟩,⟨⟨(R u1 Z426 1),Z1355,(R Z2299 u61 61),Z3735⟩,⟨Z723,(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3905⟩,⟨Z934,(R u98 Z1827 98),(R u62 Z2972 62),Z4000⟩,⟨Z1132,(R Z2112 u73 73),Z3500,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4143,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1211,Z2185,Z3579⟩,⟨Z544,(R u32 Z1401 32),(R u62 Z2345 62),Z3794⟩,⟨(R u32 Z780 32),(R (R u32 Z1632 32) u64 64),Z2680,Z3940⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4036⟩⟩,⟨⟨Z308,Z1256,Z2224,Z3633⟩,⟨Z622,Z1455,(R u63 Z2394 63),Z3854⟩,⟨Z805,(R u98 Z1735 98),(R u62 Z2761 62),Z3962⟩,⟨Z1046,(R Z1984 u55 55),Z3337,Z4057⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1306 18),Z2255,Z3692⟩,⟨(R (R Z665 u69 69) u73 73),(R u32 Z1502 32),Z2512,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u67 67),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u18 Z1094 18),Z2070,Z3462,(R Z4096 u56 56)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1367 u59 59),Z2320,Z3741⟩,⟨Z729,(R u63 (R u32 Z1563 32) 63),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨Z940,Z1852,Z2995,Z4006⟩,⟨(R Z1153 u55 55),(R u34 Z2119 34),Z3524,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4153,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1218,(R Z2195 u59 59),Z3594⟩,⟨(R (R Z559 u67 67) u73 73),(R u32 Z1407 32),Z2359,Z3806⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1668 1) 34),Z2706,Z3947⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1917 34) 40),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4040⟩⟩,⟨⟨Z315,Z1268,Z2230,Z3641⟩,⟨Z631,(R Z1471 u61 61),(R u63 Z2401 63),Z3863⟩,⟨Z812,Z1746,Z2783,Z3968⟩,⟨Z1058,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3412,Z4063⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1323 82),Z2262,Z3706⟩,⟨Z690,(R u62 Z1509 62),Z2539,Z3896⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2961 u123 123) u125 125),Z3992⟩,⟨(R u82 Z1109 82),Z2083,Z3467,Z4104⟩⟩,⟨⟨Z517,Z1381,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨Z749,(R u63 Z1571 63),Z2630,Z3918⟩,⟨Z952,Z1868,(R (R Z3092 u59 59) u64 64),(R Z4010 u56 56)⟩,⟨Z1167,(R u34 Z2132 34),Z3540,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u98 Z2151 98),Z3559⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),(R u62 Z2332 62),Z3765⟩,⟨Z761,(R u32 Z1618 32),Z2647,Z3927⟩,⟨(R u18 Z971 18),Z1881,(R u128 Z3114 128),Z4021⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4163 u56 56),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z590,Z1423,(R Z2376 u126 126),Z3830⟩,⟨Z792,(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z1027,(R u98 Z1948 98),Z3323,(R Z4046 u56 56)⟩⟩,⟨⟨Z320,Z1288,Z2236,Z3665⟩,⟨Z639,(R Z1494 u95 95),(R u40 Z2450 40),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R u128 Z2903 128),Z3975⟩,⟨(R Z1075 u69 69),(R u40 Z2020 40),Z3441,Z4084⟩⟩,⟨⟨(R u1 Z421 1),Z1343,Z2281,Z3722⟩,⟨Z719,Z1532,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨Z922,(R u40 (R u34 Z1812 34) 40),Z2968,Z3997⟩,⟨Z1126,Z2093,Z3495,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4137 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1196 32),Z2170,Z3574⟩,⟨Z530,Z1398,(R u62 Z2339 62),Z3786⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1629 32) u64 64),(R Z2673 u56 56),(R Z3936 u56 56)⟩,⟨(R u18 Z983 18),(R Z1901 u69 69),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4030 u56 56)⟩⟩,⟨⟨Z288,Z1248,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z617,Z1447,(R u63 Z2388 63),Z3840⟩,⟨(R u32 Z796 32),(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨Z1039,(R u40 Z1962 40),Z3328,Z4054⟩⟩,⟨⟨Z336,(R u18 Z1299 18),Z2250,Z3684⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),Z2488,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2932,Z3982⟩,⟨(R u18 Z1087 18),(R (R u40 Z2037 40) u56 56),Z3456,Z4092⟩⟩,⟨⟨Z460,(R Z1363 u59 59),(R Z2300 u61 61),Z3737⟩,⟨Z724,(R u63 (R u32 Z1557 32) 63),Z2594,Z3906⟩,⟨Z935,(R u98 Z1828 98),(R u62 Z2977 62),Z4003⟩,⟨Z1135,(R Z2114 u73 73),Z3505,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4145 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1212,(R Z2191 u59 59),Z3582⟩,⟨Z545,Z1403,Z2351,Z3799⟩,⟨Z781,Z1659,Z2682,Z3942⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R u128 (R u127 Z3295 127) 128),Z4037⟩⟩,⟨⟨Z309,Z1259,Z2226,Z3635⟩,⟨Z625,Z1464,(R u63 Z2396 63),Z3858⟩,⟨Z807,(R u98 Z1736 98),(R u62 Z2762 62),Z3963⟩,⟨Z1048,Z1997,Z3339,Z4059⟩⟩,⟨⟨(R Z403 u104 104),(R u82 Z1316 82),Z2256,Z3697⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1503 32),Z2525,Z3885⟩,⟨(R u82 Z901 82),(R Z1795 u67 67),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u82 Z1103 82),Z2076,Z3463,Z4097⟩⟩,⟨⟨Z512,Z1369,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z735,(R u63 Z1566 63),(R (R Z2616 u55 55) u59 59),(R Z3914 u56 56)⟩,⟨Z941,Z1854,(R Z3017 u126 126),Z4007⟩,⟨(R Z1154 u55 55),(R u34 Z2122 34),Z3525,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4154 u56 56),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1224,(R Z2196 u59 59),Z3595⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1411 32),Z2362,Z3808⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1669 1) 34),Z2719,Z3948⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1918 34) 40),Z3317,Z4041⟩⟩,⟨⟨Z316,Z1274,Z2231,Z3642⟩,⟨Z632,(R Z1473 u61 61),(R u63 Z2402 63),Z3866⟩,⟨Z814,Z1751,(R Z2801 u126 126),Z3969⟩,⟨Z1064,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3417,Z4080⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1325 82),Z2267,Z3716⟩,⟨Z694,(R u62 Z1510 62),(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R Z2963 u125 125),Z3993⟩,⟨(R u82 Z1113 82),Z2086,Z3488,Z4105⟩⟩,⟨⟨Z518,(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z750,(R u63 Z1572 63),(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨Z961,Z1872,(R (R Z3093 u59 59) u64 64),Z4012⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3542,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4133,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1184 32),(R u98 Z2154 98),Z3560⟩,⟨Z525,(R (R Z1393 u95 95) u123 123),Z2333,Z3769⟩,⟨(R Z772 u111 111),(R u32 Z1620 32),Z2655,Z3928⟩,⟨(R u18 Z972 18),Z1886,(R u62 Z3194 62),Z4022⟩⟩,⟨⟨(R u1 Z212 1),Z1239,(R Z2218 u111 111),Z3616⟩,⟨Z595,Z1428,(R Z2380 u126 126),Z3833⟩,⟨(R u32 Z793 32),(R u34 Z1723 34),Z2745,Z3953⟩,⟨Z1032,(R u98 Z1950 98),Z3324,Z4048⟩⟩,⟨⟨Z322,(R u18 Z1290 18),Z2240,Z3668⟩,⟨Z640,(R (R Z1495 u95 95) u125 125),(R u40 Z2453 40),Z3876⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2908 u104 104) u119 119),Z3976⟩,⟨(R u18 Z1077 18),(R u40 Z2026 40),Z3445,Z4086⟩⟩,⟨⟨(R u1 Z423 1),Z1344,Z2294,Z3724⟩,⟨Z720,Z1534,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z924,(R u34 Z1813 34),Z2969,Z3998⟩,⟨Z1129,Z2096,Z3496,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4139,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1199 32),Z2172,Z3575⟩,⟨Z531,(R u32 Z1399 32),(R u62 Z2341 62),Z3787⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u32 Z1630 32) u64 64),Z2678,Z3937⟩,⟨(R u18 Z985 18),(R Z1903 u69 69),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4032⟩⟩,⟨⟨Z300,Z1251,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z618,Z1452,(R u63 Z2390 63),Z3847⟩,⟨(R u32 Z797 32),(R u98 Z1731 98),(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨Z1043,(R u40 Z1965 40),Z3333,Z4055⟩⟩,⟨⟨Z346,(R u18 Z1302 18),Z2253,Z3686⟩,⟨Z654,Z1500,Z2499,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z1088 18),Z2064,Z3458,Z4094⟩⟩,⟨⟨(R Z484 u2 2),(R Z1364 u59 59),(R Z2302 u61 61),Z3738⟩,⟨Z725,(R u63 (R u32 Z1560 32) 63),Z2598,Z3907⟩,⟨Z936,(R u98 Z1829 98),(R u62 Z2978 62),Z4004⟩,⟨Z1141,(R Z2115 u73 73),Z3517,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,Z2192,Z3589⟩,⟨Z548,Z1404,Z2356,Z3800⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1663 1) 34),Z2699,Z3944⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R u128 (R u127 Z3296 127) 128),Z4038⟩⟩,⟨⟨Z310,Z1260,Z2228,Z3637⟩,⟨Z628,(R Z1469 u61 61),(R u63 Z2398 63),Z3860⟩,⟨Z808,(R u98 Z1739 98),(R Z2776 u56 56),Z3964⟩,⟨Z1051,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3341,Z4060⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1319 82),Z2258,Z3703⟩,⟨(R (R Z670 u69 69) u73 73),(R u62 (R u32 Z1504 32) 62),Z2537,Z3886⟩,⟨(R u82 Z902 82),(R Z1796 u67 67),(R (R Z2959 u123 123) u125 125),Z3990⟩,⟨(R u82 Z1107 82),Z2077,Z3464,Z4098⟩⟩,⟨⟨Z513,Z1370,(R Z2324 u111 111),Z3756⟩,⟨Z747,(R u63 Z1568 63),(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨Z948,Z1866,Z3071,Z4008⟩,⟨(R Z1155 u55 55),(R u34 Z2128 34),Z3538,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1227,Z2198,Z3596⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1412 32),Z2364,Z3813⟩,⟨(R u32 Z789 32),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z1021,(R u34 Z1922 34),Z3318,Z4042⟩⟩,⟨⟨Z317,(R Z1282 u73 73),Z2232,Z3644⟩,⟨Z633,Z1478,Z2435,Z3868⟩,⟨Z818,Z1763,(R Z2804 u126 126),Z3971⟩,⟨(R Z1070 u69 69),(R (R Z2010 u111 111) u119 119),Z3432,Z4081⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1329 82),Z2268,Z3718⟩,⟨Z695,(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨(R u82 Z1119 82),Z2088,Z3489,Z4106⟩⟩,⟨⟨Z519,(R (R Z1389 u95 95) u123 123),Z2329,Z3762⟩,⟨Z751,(R u63 Z1573 63),(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨(R Z964 u67 67),Z1875,(R (R Z3094 u59 59) u64 64),Z4013⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3543,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4135,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,(R u32 Z1187 32),(R u98 Z2157 98),Z3561⟩,⟨Z528,Z1394,(R u62 Z2335 62),Z3773⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1623 32),Z2656,Z3930⟩,⟨(R u18 Z974 18),Z1892,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4023⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z613,Z1430,(R Z2381 u126 126),Z3835⟩,⟨(R u32 Z794 32),(R u34 Z1726 34),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨Z1037,(R Z1955 u104 104),Z3325,Z4052⟩⟩,⟨⟨Z334,(R u18 Z1293 18),Z2241,Z3682⟩,⟨Z643,(R (R Z1496 u95 95) u125 125),(R Z2458 u64 64),Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,Z2912,(R Z3977 u56 56)⟩,⟨(R u18 Z1081 18),(R u40 Z2029 40),Z3446,Z4089⟩⟩,⟨⟨(R u1 Z424 1),Z1349,(R Z2297 u61 61),Z3733⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨Z926,(R u34 Z1815 34),(R u62 Z2971 62),Z3999⟩,⟨Z1130,Z2102,Z3498,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1205 u56 56),Z2174,Z3578⟩,⟨Z532,(R u32 Z1400 32),(R u62 Z2343 62),Z3789⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),Z2679,Z3938⟩,⟨(R u82 Z997 82),(R Z1904 u69 69),(R u63 Z3246 63),Z4034⟩⟩,⟨⟨Z305,Z1254,Z2223,Z3632⟩,⟨Z621,Z1453,(R u63 Z2392 63),Z3848⟩,⟨Z804,(R u98 Z1732 98),Z2753,Z3961⟩,⟨Z1044,Z1971,Z3335,Z4056⟩⟩,⟨⟨Z353,(R u18 Z1303 18),Z2254,Z3690⟩,⟨Z660,(R u32 Z1501 32),Z2511,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 Z1089 18),Z2065,Z3460,(R Z4095 u56 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1366 u59 59),Z2309,Z3739⟩,⟨Z726,(R u63 (R u32 Z1562 32) 63),Z2610,Z3908⟩,⟨Z937,(R u98 Z1839 98),Z2989,Z4005⟩,⟨(R Z1151 u55 55),(R Z2116 u73 73),Z3521,Z4118⟩⟩⟩,⟨⟨⟨⟨Z184,Z4149,Z184,Z184⟩,Z1215,(R Z2193 u59 59),Z3591⟩,⟨Z557,(R u32 Z1406 32),Z2357,Z3803⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2700,Z3945⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1916 34) 40),(R u128 (R u127 Z3298 127) 128),Z4039⟩⟩,⟨⟨Z314,Z1262,Z2229,Z3639⟩,⟨Z630,(R Z1470 u61 61),(R u63 Z2399 63),Z3861⟩,⟨Z810,(R u98 (R Z1745 u66 66) 98),Z2782,Z3965⟩,⟨Z1053,(R (R Z2006 u104 104) u111 111),Z3384,(R Z4061 u56 56)⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1322 82),Z2259,Z3704⟩,⟨Z671,(R u62 Z1507 62),Z2538,Z3895⟩,⟨(R u82 Z903 82),Z1799,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1108 82),Z2080,Z3465,Z4100⟩⟩,⟨⟨Z516,Z1375,(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z748,(R u63 Z1569 63),(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨Z950,Z1867,Z3087,(R Z4009 u56 56)⟩,⟨Z1161,(R u34 Z2131 34),Z3539,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z4158 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1230 u96 96),Z2200,Z3613⟩,⟨Z565,(R u32 Z1413 32),Z2368,Z3816⟩,⟨Z790,(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z1023,(R u98 Z1936 98),Z3319,Z4044⟩⟩,⟨⟨Z318,(R Z1285 u73 73),Z2233,Z3651⟩,⟨Z634,Z1481,(R u40 Z2446 40),Z3873⟩,⟨Z830,Z1764,(R Z2805 u126 126),Z3972⟩,⟨(R Z1072 u69 69),(R u40 Z2013 40),Z3437,Z4082⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1331 82),Z2275,Z3719⟩,⟨Z715,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1810 34) 40),Z2965,Z3995⟩,⟨(R u82 Z1120 82),Z2089,Z3491,Z4108⟩⟩,⟨⟨Z521,(R (R Z1390 u95 95) u123 123),Z2330,Z3763⟩,⟨Z752,(R u32 Z1607 32),(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨(R Z967 u67 67),Z1877,(R (R Z3096 u59 59) u64 64),Z4014⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3546,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
